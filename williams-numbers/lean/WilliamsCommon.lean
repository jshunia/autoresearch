/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsProgressions

/-!
# Section 2.2: Common class for the prime factors (Theorem 2.3 and Theorem 1.1)

This module proves:

* **Theorem 2.3** (`common_local_lift`): for any reduced class `a mod m`, `ν ∈ {1, 2}`,
  and `k ≥ 3` (with `ν = 2` and `gcd(a + 1, m) ∣ 2` when `k` is even), constructs a
  `LocalPrescription ν k` with `d = 1`, `B = H`, `U b ≡ b^k`, `c₀ = a₁ = a₂ = b`,
  every `b ∈ Ω` lifting `a mod m`, and explicit size bounds `B ≤ 720 * m * rad(m)` and
  `B * ∏_{ℓ ∣ m, ℓ odd} (ℓ - 1) ≤ 720 * m * |Ω| * ∏_{ℓ ∣ m, ℓ odd} ℓ`.
* **Theorem 1.1 deduction** (`theorem_1_1_of_common_count`): deriving the `T^c` lower bound
  up to `T` in every reduced progression from the fixed-length count of Theorem 2.3.
-/

namespace Williams.Progressions

open Finset Williams.Algebra

private lemma common_local_two {m a ν k : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m)
    (hν : ν = 1 ∨ ν = 2) (_hk3 : 3 ≤ k)
    (hpar : Even k → ν = 2 ∧ Nat.gcd (a + 1) m ∣ 2) :
    let v := m.factorization 2
    ∃ (e : ℕ) (L : Finset ℕ) (gLoc dLoc rLoc : ℕ) (exclLoc : Finset ℕ),
      1 ≤ e ∧ v ≤ e ∧ L.Nonempty ∧
      (∀ b ∈ L, b < 2 ^ e ∧ Nat.Coprime b 2 ∧ b ≡ a [MOD 2 ^ v]) ∧
      0 < gLoc ∧ gLoc ∣ 2 ^ e ∧ 2 ∣ 2 ^ e / gLoc ∧
      dLoc ∣ 2 ^ e / gLoc ∧ exclLoc.card ≤ 1 ∧
      (∀ b < 2 ^ e, b ∈ L ↔
        let q := 2 ^ e / gLoc
        Nat.gcd (b + 2 ^ e - 1) (2 ^ e) = gLoc ∧
        let u := ((b + 2 ^ e - 1) / gLoc) % q
        Nat.Coprime u 2 ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc) ∧
      (∀ b ∈ L, ∀ p : ℕ, p.Prime → p ≡ b [MOD 2 ^ e] →
        (mNu ν p).factorization 2 ≤ e ∧
        b ^ k ≡ p [MOD 2 ^ ((mNu ν p).factorization 2)]) ∧
      2 ^ e ≤ 16 * 2 ^ v ∧ L.card = 1 := by
  intro v
  set w := max 2 v
  have hw2 : 2 ≤ w := le_max_left 2 v
  have hvw : v ≤ w := le_max_right 2 v
  have ha_odd_of_v : 1 ≤ v → Odd a := fun hv => by
    have h2m : 2 ∣ m := (dvd_pow_self 2 (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr hv)
    exact Nat.odd_iff.mpr (by
      have h2a : ¬ 2 ∣ a := fun hd => Nat.prime_two.not_dvd_one
        ((Nat.dvd_gcd hd h2m).trans (by rw [hcop.gcd_eq_one]))
      omega)
  have h2w4 : 4 ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hw2
  have hex_a0 : ∃ a₀ < 2 ^ w, Odd a₀ ∧ a₀ ≡ a [MOD 2 ^ v] ∧ (Even k → a₀ % 4 = 1) := by
    by_cases hv0 : v = 0
    · refine ⟨1, by omega, ⟨0, rfl⟩, by rw [hv0, pow_zero]; exact Nat.modEq_one, fun _ => rfl⟩
    · by_cases hv1 : v = 1
      · have ha_odd := ha_odd_of_v (by omega)
        refine ⟨1, by omega, ⟨0, rfl⟩, ?_, fun _ => rfl⟩
        rw [hv1, pow_one]; change 1 % 2 = a % 2; rw [Nat.odd_iff.mp ha_odd]
      · have hv2 : 2 ≤ v := by omega
        have hwv : w = v := max_eq_right hv2
        refine ⟨a % 2 ^ w, Nat.mod_lt _ (pow_pos (by decide) w), ?_, ?_, ?_⟩
        · have ha_odd := ha_odd_of_v (by omega)
          have hm2 : (a % 2 ^ w) % 2 = a % 2 := (Nat.mod_modEq a _).of_dvd (dvd_pow_self 2 (by omega))
          rw [Nat.odd_iff, hm2]; exact Nat.odd_iff.mp ha_odd
        · rw [hwv]; exact Nat.mod_modEq a _
        · intro he
          have h4m : 4 ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr hv2
          have h4w : 4 ∣ 2 ^ w := pow_dvd_pow 2 hw2
          have hgcd2 := (hpar he).2
          have ha_odd := ha_odd_of_v (by omega)
          have hnot4 : ¬ 4 ∣ a + 1 := fun h4a => by
            have := Nat.le_of_dvd (by decide) ((Nat.dvd_gcd h4a h4m).trans hgcd2)
            omega
          have hm4 : (a % 2 ^ w) % 4 = a % 4 := (Nat.mod_modEq a _).of_dvd h4w
          have := Nat.odd_iff.mp ha_odd
          omega
  obtain ⟨a₀, ha0_lt, ha0_odd, ha0_mod, ha0_even⟩ := hex_a0
  have hex_b0 : ∃ b₀ < 2 ^ (w + 1), Odd b₀ ∧ b₀ ≡ a₀ [MOD 2 ^ w] ∧
      b₀ ≠ 1 ∧ b₀ ≠ 2 ^ (w + 1) - 1 := by
    by_cases h1 : a₀ = 1 ∨ a₀ = 2 ^ (w + 1) - 1
    · refine ⟨a₀ + 2 ^ w, by rw [pow_succ]; omega, ?_, ?_, by omega, by rw [pow_succ]; omega⟩
      · obtain ⟨t, ht⟩ := ha0_odd
        obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : w ≠ 0)
        exact ⟨t + s, by omega⟩
      · simp [Nat.ModEq, Nat.add_mod_right]
    · push Not at h1
      exact ⟨a₀, by rw [pow_succ]; omega, ha0_odd, Nat.ModEq.refl _, h1.1, h1.2⟩
  obtain ⟨b₀, hb0_lt, hb0_odd, hb0_mod, hb0_ne1, hb0_nem1⟩ := hex_b0
  have hb0_gt1 : 1 < b₀ := by obtain ⟨t, ht⟩ := hb0_odd; omega
  have hb0_cop : Nat.Coprime b₀ 2 := Nat.coprime_two_right.mpr hb0_odd
  have hb0_v2 : (b₀ ^ 2 - 1).factorization 2 ≤ w + 1 := by
    have hb2_gt : 1 < b₀ ^ 2 := by nlinarith
    have hb2_pos : 0 < b₀ ^ 2 - 1 := Nat.sub_pos_of_lt hb2_gt
    by_contra! hgt
    have hd : 2 ^ (w + 2) ∣ b₀ ^ 2 - 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hb2_pos.ne').mpr hgt
    rw [← Williams.Local.prod_neighbors hb0_gt1.le] at hd
    have hcases : (2 ∣ b₀ - 1 ∧ ¬ 4 ∣ b₀ - 1) ∨ (2 ∣ b₀ + 1 ∧ ¬ 4 ∣ b₀ + 1) := by
      obtain ⟨t, ht⟩ := hb0_odd; omega
    rcases hcases with ⟨_, hn4⟩ | ⟨_, hn4⟩
    · have hcop' : Nat.Coprime (2 ^ (w + 1)) ((b₀ - 1) / 2) :=
        (Nat.coprime_two_left.mpr (by obtain ⟨t, ht⟩ := hb0_odd; rw [Nat.odd_iff]; omega)).pow_left _
      have hmul : (b₀ - 1) * (b₀ + 1) = 2 * (((b₀ - 1) / 2) * (b₀ + 1)) := by
        obtain ⟨t, rfl⟩ := hb0_odd
        have h1 : (2 * t + 1 - 1) / 2 = t := by omega
        have h2 : 2 * t + 1 - 1 = 2 * t := by omega
        rw [h1, h2]; ring
      rw [hmul, pow_succ' 2 (w + 1)] at hd
      have hd_pp1 : 2 ^ (w + 1) ∣ b₀ + 1 :=
        hcop'.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd)
      have := Nat.le_of_dvd (by omega) hd_pp1
      omega
    · have hcop' : Nat.Coprime (2 ^ (w + 1)) ((b₀ + 1) / 2) :=
        (Nat.coprime_two_left.mpr (by obtain ⟨t, ht⟩ := hb0_odd; rw [Nat.odd_iff]; omega)).pow_left _
      have hmul : (b₀ - 1) * (b₀ + 1) = 2 * ((b₀ - 1) * ((b₀ + 1) / 2)) := by
        obtain ⟨t, rfl⟩ := hb0_odd
        have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
        have h2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
        rw [h1, h2]; ring
      rw [hmul, pow_succ' 2 (w + 1)] at hd
      have hd_pm1 : 2 ^ (w + 1) ∣ b₀ - 1 :=
        hcop'.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd)
      have := Nat.le_of_dvd (by omega) hd_pm1
      omega
  set e := w + 2
  have hb0_lt_e : b₀ < 2 ^ e := by dsimp [e]; rw [pow_succ]; omega
  obtain ⟨hg_pos, hg_dvd, h2q, rLoc, hcart⟩ :=
    singleton_local_cart Nat.prime_two (by omega : 1 ≤ e) hb0_lt_e hb0_cop hb0_ne1
  refine ⟨e, {b₀}, Nat.gcd (b₀ + 2 ^ e - 1) (2 ^ e), 2 ^ e / Nat.gcd (b₀ + 2 ^ e - 1) (2 ^ e),
    rLoc, ∅, by omega, by omega, singleton_nonempty b₀, ?_, hg_pos, hg_dvd, h2q, dvd_rfl,
    by simp, hcart, ?_, ?_, by simp⟩
  · intro b hb
    have hb_eq := mem_singleton.mp hb
    subst b
    exact ⟨hb0_lt_e, hb0_cop, (hb0_mod.of_dvd (pow_dvd_pow 2 hvw)).trans ha0_mod⟩
  · intro b hb p hp hpb
    have hb_eq := mem_singleton.mp hb
    subst b
    have hval_p : (p ^ 2 - 1).factorization 2 = (b₀ ^ 2 - 1).factorization 2 :=
      two_val_sq_sub_one_eq hb0_odd hb0_gt1 (hpb.of_dvd (pow_dvd_pow 2 (by omega)))
    have hp_odd : Odd p := by
      have hm2 : p % 2 = b₀ % 2 := hpb.of_dvd (dvd_pow_self 2 (by omega))
      rw [Nat.odd_iff, hm2]; exact Nat.odd_iff.mp hb0_odd
    have hm_val : (mNu ν p).factorization 2 = (b₀ ^ 2 - 1).factorization 2 - (ν - 1) := by
      rw [mNu_factorization_two hν hp_odd hp.one_lt, hval_p]
    refine ⟨by omega, ?_⟩
    rcases Nat.even_or_odd k with he | ho
    · have hν2 := (hpar he).1
      have hb0_4 : b₀ % 4 = 1 := by
        have hm4 : b₀ % 4 = a₀ % 4 := hb0_mod.of_dvd (pow_dvd_pow 2 hw2)
        rw [hm4, ha0_even he]
      have h2_pp1 : ¬ 4 ∣ b₀ + 1 := by omega
      have hv_eq : (b₀ ^ 2 - 1).factorization 2 - 1 = (b₀ - 1).factorization 2 := by
        have hnb := Williams.Local.prod_neighbors hb0_gt1.le
        have hfac := congrArg (fun x => x.factorization 2) hnb
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at hfac
        have hpp1_1 : (b₀ + 1).factorization 2 = 1 := by
          have hge : 1 ≤ (b₀ + 1).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (show 2 ^ 1 ∣ b₀ + 1 by omega)
          have hlt : ¬ 2 ≤ (b₀ + 1).factorization 2 := fun hc =>
            h2_pp1 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hc)
          omega
        omega
      have hm_val' : (mNu ν p).factorization 2 = (b₀ - 1).factorization 2 := by
        rw [hm_val, hν2]; simpa using hv_eq
      rw [hm_val']
      have hb1 : b₀ ≡ 1 [MOD 2 ^ (b₀ - 1).factorization 2] :=
        ((Nat.modEq_iff_dvd' hb0_gt1.le).mpr (Nat.ordProj_dvd (b₀ - 1) 2)).symm
      exact (pow_modEq_self_of_one hb1).trans (hpb.symm.of_dvd (pow_dvd_pow 2 (by omega)))
    · have hsq : b₀ ^ 2 ≡ 1 [MOD 2 ^ (mNu ν p).factorization 2] := by
        have hdvd : 2 ^ (mNu ν p).factorization 2 ∣ b₀ ^ 2 - 1 :=
          (pow_dvd_pow 2 (by omega : (mNu ν p).factorization 2 ≤ (b₀ ^ 2 - 1).factorization 2)).trans
            (Nat.ordProj_dvd (b₀ ^ 2 - 1) 2)
        exact ((Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ b₀ ^ 2)).mpr hdvd).symm
      exact (pow_odd_modEq_self ho hsq).trans (hpb.symm.of_dvd (pow_dvd_pow 2 (by omega)))
  · calc 2 ^ e ≤ 2 ^ (v + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 16 * 2 ^ v := by rw [pow_add]; ring

private lemma common_local_odd_unprescribed {ν k ℓ : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) :
    ∃ (e : ℕ) (L : Finset ℕ) (gLoc dLoc rLoc : ℕ) (exclLoc : Finset ℕ),
      1 ≤ e ∧ L.Nonempty ∧
      (∀ b ∈ L, b < ℓ ^ e ∧ Nat.Coprime b ℓ) ∧
      0 < gLoc ∧ gLoc ∣ ℓ ^ e ∧ ℓ ∣ ℓ ^ e / gLoc ∧
      dLoc ∣ ℓ ^ e / gLoc ∧ exclLoc.card ≤ 1 ∧
      (∀ b < ℓ ^ e, b ∈ L ↔
        let q := ℓ ^ e / gLoc
        Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = gLoc ∧
        let u := ((b + ℓ ^ e - 1) / gLoc) % q
        Nat.Coprime u ℓ ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc) ∧
      (∀ b ∈ L, ∀ p : ℕ, p.Prime → p ≡ b [MOD ℓ ^ e] →
        (mNu ν p).factorization ℓ ≤ e ∧
        b ^ k ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]) ∧
      ℓ ^ e ≤ (if ℓ = 3 then 9 else ℓ) ∧ L.card = 1 := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  let b₀ : ℕ := if ℓ = 3 then 4 else 2
  let e : ℕ := if ℓ = 3 then 2 else 1
  have he1 : 1 ≤ e := by by_cases h3 : ℓ = 3 <;> simp [e, h3]
  have hb0_lt : b₀ < ℓ ^ e := by
    by_cases h3 : ℓ = 3
    · subst h3; decide
    · simp [b₀, e, h3]; omega
  have hb0_gt1 : 1 < b₀ := by by_cases h3 : ℓ = 3 <;> simp [b₀, h3]
  have hb0_cop : Nat.Coprime b₀ ℓ := by
    by_cases h3 : ℓ = 3
    · subst h3; decide
    · simp only [b₀, h3, ↓reduceIte]
      exact (hℓ.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by decide) hd; omega).symm
  have hb0_val : (b₀ ^ 2 - 1).factorization ℓ = if ℓ = 3 then 1 else 0 := by
    by_cases h3 : ℓ = 3
    · subst h3
      change (15 : ℕ).factorization 3 = 1
      have hge : 1 ≤ (15 : ℕ).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      have hlt : ¬ 2 ≤ (15 : ℕ).factorization 3 := fun hc =>
        (by decide : ¬ 3 ^ 2 ∣ 15) ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mpr hc)
      omega
    · simp only [b₀, h3, ↓reduceIte]
      exact Nat.factorization_eq_zero_of_not_dvd fun hd => by
        have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  obtain ⟨hg_pos, hg_dvd, hℓq, rLoc, hcart⟩ :=
    singleton_local_cart hℓ he1 hb0_lt hb0_cop (by omega)
  refine ⟨e, {b₀}, Nat.gcd (b₀ + ℓ ^ e - 1) (ℓ ^ e), ℓ ^ e / Nat.gcd (b₀ + ℓ ^ e - 1) (ℓ ^ e),
    rLoc, ∅, he1, singleton_nonempty b₀,
    fun b hb => by obtain rfl := mem_singleton.mp hb; exact ⟨hb0_lt, hb0_cop⟩,
    hg_pos, hg_dvd, hℓq, dvd_rfl, by simp, hcart, ?_, ?_, by simp⟩
  · intro b hb p hp hpb
    obtain rfl := mem_singleton.mp hb
    have hle_m : (mNu ν p).factorization ℓ ≤ (p ^ 2 - 1).factorization ℓ :=
      mNu_factorization_le_sq_sub_one hν hp h2
    have hval_p : (p ^ 2 - 1).factorization ℓ = (b₀ ^ 2 - 1).factorization ℓ :=
      odd_prime_val_sq_sub_one_eq hℓ hb0_gt1 (hpb.of_dvd (pow_dvd_pow ℓ (by
        rw [hb0_val]; by_cases h3 : ℓ = 3 <;> simp [e, h3])))
    rw [hval_p, hb0_val] at hle_m
    by_cases h3 : ℓ = 3
    · subst h3
      simp only [↓reduceIte, e, b₀] at hpb hle_m ⊢
      refine ⟨by omega, ?_⟩
      have hb1 : 4 ≡ 1 [MOD 3 ^ (mNu ν p).factorization 3] := by
        have hd : 3 ^ (mNu ν p).factorization 3 ∣ 3 := by
          have : (mNu ν p).factorization 3 = 0 ∨ (mNu ν p).factorization 3 = 1 := by omega
          rcases this with h | h <;> simp [h]
        exact (show 4 ≡ 1 [MOD 3] by decide).of_dvd hd
      exact (pow_modEq_self_of_one hb1).trans (hpb.symm.of_dvd (pow_dvd_pow 3 (by omega)))
    · simp only [h3, ↓reduceIte] at hle_m
      have h0 : (mNu ν p).factorization ℓ = 0 := by omega
      rw [h0, pow_zero]
      exact ⟨Nat.zero_le _, Nat.modEq_one⟩
  · by_cases h3 : ℓ = 3
    · subst h3; simp [e]
    · simp [e, h3]

private lemma common_local_odd_plus1 {a ν k ℓ v : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hv1 : 1 ≤ v) (ha_cop : Nat.Coprime a ℓ)
    (hplus1 : a % ℓ ^ v = 1) :
    ∃ (e : ℕ) (L : Finset ℕ) (gLoc dLoc rLoc : ℕ) (exclLoc : Finset ℕ),
      1 ≤ e ∧ v ≤ e ∧ L.Nonempty ∧
      (∀ b ∈ L, b < ℓ ^ e ∧ Nat.Coprime b ℓ ∧ b ≡ a [MOD ℓ ^ v]) ∧
      0 < gLoc ∧ gLoc ∣ ℓ ^ e ∧ ℓ ∣ ℓ ^ e / gLoc ∧
      dLoc ∣ ℓ ^ e / gLoc ∧ exclLoc.card ≤ 1 ∧
      (∀ b < ℓ ^ e, b ∈ L ↔
        let q := ℓ ^ e / gLoc
        Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = gLoc ∧
        let u := ((b + ℓ ^ e - 1) / gLoc) % q
        Nat.Coprime u ℓ ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc) ∧
      (∀ b ∈ L, ∀ p : ℕ, p.Prime → p ≡ b [MOD ℓ ^ e] →
        (mNu ν p).factorization ℓ ≤ e ∧
        b ^ k ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]) ∧
      ℓ ^ e ∣ ℓ ^ (v + 1) ∧ ℓ ^ e * (ℓ - 1) ≤ ℓ ^ (v + 1) * L.card := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓv_pos : 0 < ℓ ^ v := pow_pos hℓ.pos v
  have hℓv3 : 3 ≤ ℓ ^ v := by
    calc 3 ≤ ℓ := hℓ3
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ v := Nat.pow_le_pow_right hℓ.pos hv1
  set e := v + 1
  let L : Finset ℕ := (Ico 1 ℓ).image (fun t => 1 + t * ℓ ^ v)
  have hL_mem : ∀ b, b ∈ L ↔ ∃ t, 1 ≤ t ∧ t < ℓ ∧ b = 1 + t * ℓ ^ v := by
    intro b; simp [L, eq_comm, and_assoc]
  have hL_card : L.card = ℓ - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro t₁ _ t₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hℓv_pos (by omega)
  have hL_spec : ∀ b ∈ L, b < ℓ ^ e ∧ 1 < b ∧ Nat.Coprime b ℓ ∧ b ≡ a [MOD ℓ ^ v] ∧
      (b ^ 2 - 1).factorization ℓ = v := by
    intro b hb
    obtain ⟨t, ht1, htℓ, rfl⟩ := (hL_mem b).mp hb
    have hlt : 1 + t * ℓ ^ v < ℓ ^ e := by
      have h1 : (t + 1) * ℓ ^ v ≤ ℓ * ℓ ^ v := Nat.mul_le_mul_right _ htℓ
      rw [show ℓ ^ e = ℓ * ℓ ^ v from pow_succ' ℓ v]; nlinarith
    have hmod : 1 + t * ℓ ^ v ≡ a [MOD ℓ ^ v] := by
      change (1 + t * ℓ ^ v) % ℓ ^ v = a % ℓ ^ v
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hplus1]
    have hcop_b : Nat.Coprime (1 + t * ℓ ^ v) ℓ :=
      (coprime_of_modEq hℓ (hmod.of_dvd (dvd_pow_self ℓ (by omega)))).mpr ha_cop
    have hvm : (1 + t * ℓ ^ v - 1).factorization ℓ = v := by
      rw [Nat.add_sub_cancel_left, Nat.factorization_mul (by omega) hℓv_pos.ne',
        Finsupp.add_apply, hℓ.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega),
        zero_add]
    have hvp : (1 + t * ℓ ^ v + 1).factorization ℓ = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hdiv_t : ℓ ∣ t * ℓ ^ v := dvd_mul_of_dvd_right (dvd_pow_self ℓ (by omega)) t
      have heq : 1 + t * ℓ ^ v + 1 = 2 + t * ℓ ^ v := by omega
      have h2d : ℓ ∣ 2 := (Nat.dvd_add_left hdiv_t).mp (heq ▸ hd)
      have := Nat.le_of_dvd (by decide) h2d
      omega
    have hv2 : ((1 + t * ℓ ^ v) ^ 2 - 1).factorization ℓ = v := by
      have ht_mul_pos : 1 ≤ t * ℓ ^ v := Nat.mul_pos ht1 hℓv_pos
      rw [← Williams.Local.prod_neighbors (by omega),
        Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hvm, hvp, add_zero]
    exact ⟨hlt, by nlinarith, hcop_b, hmod, hv2⟩
  have hq_eq : ℓ ^ e / ℓ ^ v = ℓ := by
    rw [show ℓ ^ e = ℓ ^ v * ℓ from pow_succ ℓ v, Nat.mul_div_cancel_left _ hℓv_pos]
  have hcart : ∀ b < ℓ ^ e, b ∈ L ↔
      Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = ℓ ^ v ∧
      let u := ((b + ℓ ^ e - 1) / ℓ ^ v) % (ℓ ^ e / ℓ ^ v)
      Nat.Coprime u ℓ ∧ u ≡ 0 [MOD 1] ∧ u ∉ (∅ : Finset ℕ) := by
    intro b hb
    rw [hq_eq, hL_mem]
    constructor
    · rintro ⟨t, ht1, htℓ, rfl⟩
      have hadd : 1 + t * ℓ ^ v + ℓ ^ e - 1 = (t + ℓ) * ℓ ^ v := by
        rw [show ℓ ^ e = ℓ * ℓ ^ v from pow_succ' ℓ v, add_mul]; omega
      have hcop_t : Nat.Coprime t ℓ :=
        (hℓ.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by omega) hd; omega).symm
      have hgcd : Nat.gcd (1 + t * ℓ ^ v + ℓ ^ e - 1) (ℓ ^ e) = ℓ ^ v := by
        rw [hadd, show ℓ ^ e = ℓ * ℓ ^ v from pow_succ' ℓ v, Nat.gcd_mul_right,
          Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm, hcop_t.gcd_eq_one, one_mul]
      refine ⟨hgcd, ?_, Nat.modEq_one, notMem_empty _⟩
      rw [hadd, Nat.mul_div_cancel _ hℓv_pos, Nat.add_mod_right, Nat.mod_eq_of_lt htℓ]
      exact hcop_t
    · rintro ⟨hgcd, _, _, _⟩
      have hdvd : ℓ ^ v ∣ b + ℓ ^ e - 1 := by
        have := Nat.gcd_dvd_left (b + ℓ ^ e - 1) (ℓ ^ e)
        rwa [hgcd] at this
      have hnot : ¬ ℓ ^ e ∣ b + ℓ ^ e - 1 := fun hd => by
        have hge : ℓ ^ e ≤ ℓ ^ v := Nat.le_of_dvd hℓv_pos (hgcd ▸ Nat.dvd_gcd hd dvd_rfl)
        have : ℓ ^ v * ℓ = ℓ ^ e := (pow_succ ℓ v).symm
        nlinarith
      have hb_pos : 1 ≤ b := by
        by_contra! h0
        have hz : b = 0 := by omega
        subst hz
        have h1 : ℓ ^ v ∣ 1 := by
          have := Nat.dvd_sub (pow_dvd_pow ℓ (Nat.le_succ v)) hdvd
          rw [show ℓ ^ e - (0 + ℓ ^ e - 1) = 1 by have := pow_pos hℓ.pos e; omega] at this
          exact this
        have := Nat.le_of_dvd (by decide) h1
        omega
      have hd_b1 : ℓ ^ v ∣ b - 1 := by
        have h1 : b + ℓ ^ e - 1 = (b - 1) + ℓ ^ e := by omega
        exact (Nat.dvd_add_left (pow_dvd_pow ℓ (Nat.le_succ v))).mp (h1 ▸ hdvd)
      obtain ⟨t, ht⟩ := hd_b1
      have ht0 : 1 ≤ t := by
        by_contra! hz
        have ht0' : t = 0 := by omega
        rw [ht0', mul_zero] at ht
        have hb1 : b = 1 := by omega
        subst hb1
        exact hnot (by rw [show 1 + ℓ ^ e - 1 = ℓ ^ e by omega])
      have htℓ : t < ℓ := by
        rw [show ℓ ^ e = ℓ ^ v * ℓ from pow_succ ℓ v] at hb
        have : ℓ ^ v * t < ℓ ^ v * ℓ := by omega
        exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
      exact ⟨t, ht0, htℓ, by rw [mul_comm] at ht; omega⟩
  refine ⟨e, L, ℓ ^ v, 1, 0, ∅, by omega, by omega, card_pos.mp (by rw [hL_card]; omega),
    fun b hb => let s := hL_spec b hb; ⟨s.1, s.2.2.1, s.2.2.2.1⟩,
    hℓv_pos, pow_dvd_pow ℓ (Nat.le_succ v), by rw [hq_eq], one_dvd _, by simp,
    hcart, ?_, dvd_rfl, by rw [hL_card]⟩
  intro b hb p hp hpb
  have s := hL_spec b hb
  have hv_b : (b ^ 2 - 1).factorization ℓ = v := s.2.2.2.2
  have hle_m := mNu_factorization_le_sq_sub_one hν hp h2
  have hval := odd_prime_val_sq_sub_one_eq (p := p) hℓ s.2.1 (by rw [hv_b]; exact hpb)
  have hle_v : (mNu ν p).factorization ℓ ≤ v := by omega
  refine ⟨by omega, ?_⟩
  have hb1 : b ≡ 1 [MOD ℓ ^ v] := by
    have := s.2.2.2.1
    change b % ℓ ^ v = a % ℓ ^ v at this
    rw [hplus1] at this
    exact this.trans (Nat.mod_eq_of_lt (by omega)).symm
  exact (pow_modEq_self_of_one (hb1.of_dvd (pow_dvd_pow ℓ hle_v))).trans
    (hpb.symm.of_dvd (pow_dvd_pow ℓ (by omega)))

private lemma common_local_odd_minus1 {a ν k ℓ v : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hv1 : 1 ≤ v) (ha_cop : Nat.Coprime a ℓ)
    (hk_odd : Odd k) (hminus1 : a % ℓ ^ v = ℓ ^ v - 1) :
    ∃ (e : ℕ) (L : Finset ℕ) (gLoc dLoc rLoc : ℕ) (exclLoc : Finset ℕ),
      1 ≤ e ∧ v ≤ e ∧ L.Nonempty ∧
      (∀ b ∈ L, b < ℓ ^ e ∧ Nat.Coprime b ℓ ∧ b ≡ a [MOD ℓ ^ v]) ∧
      0 < gLoc ∧ gLoc ∣ ℓ ^ e ∧ ℓ ∣ ℓ ^ e / gLoc ∧
      dLoc ∣ ℓ ^ e / gLoc ∧ exclLoc.card ≤ 1 ∧
      (∀ b < ℓ ^ e, b ∈ L ↔
        let q := ℓ ^ e / gLoc
        Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = gLoc ∧
        let u := ((b + ℓ ^ e - 1) / gLoc) % q
        Nat.Coprime u ℓ ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc) ∧
      (∀ b ∈ L, ∀ p : ℕ, p.Prime → p ≡ b [MOD ℓ ^ e] →
        (mNu ν p).factorization ℓ ≤ e ∧
        b ^ k ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]) ∧
      ℓ ^ e ∣ ℓ ^ (v + 1) ∧ ℓ ^ e * (ℓ - 1) ≤ ℓ ^ (v + 1) * L.card := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓv_pos : 0 < ℓ ^ v := pow_pos hℓ.pos v
  have hℓv3 : 3 ≤ ℓ ^ v := by
    calc 3 ≤ ℓ := hℓ3
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ v := Nat.pow_le_pow_right hℓ.pos hv1
  set e := v + 1
  let L : Finset ℕ := (range (ℓ - 1)).image (fun t => (ℓ ^ v - 1) + t * ℓ ^ v)
  have hL_mem : ∀ b, b ∈ L ↔ ∃ t < ℓ - 1, b = (ℓ ^ v - 1) + t * ℓ ^ v := by
    intro b; simp [L, eq_comm]
  have hL_card : L.card = ℓ - 1 := by
    rw [Finset.card_image_of_injOn, card_range]
    intro t₁ _ t₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hℓv_pos (by omega)
  have hL_spec : ∀ b ∈ L, b < ℓ ^ e ∧ 1 < b ∧ Nat.Coprime b ℓ ∧ b ≡ a [MOD ℓ ^ v] ∧
      (b ^ 2 - 1).factorization ℓ = v := by
    intro b hb
    obtain ⟨t, htℓ, rfl⟩ := (hL_mem b).mp hb
    have hlt : (ℓ ^ v - 1) + t * ℓ ^ v < ℓ ^ e := by
      have h1 : (t + 1) * ℓ ^ v ≤ ℓ * ℓ ^ v := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at h1
      rw [show ℓ ^ e = ℓ * ℓ ^ v from pow_succ' ℓ v]; omega
    have hmod : (ℓ ^ v - 1) + t * ℓ ^ v ≡ a [MOD ℓ ^ v] := by
      change ((ℓ ^ v - 1) + t * ℓ ^ v) % ℓ ^ v = a % ℓ ^ v
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hminus1]
    have hcop_b : Nat.Coprime ((ℓ ^ v - 1) + t * ℓ ^ v) ℓ :=
      (coprime_of_modEq hℓ (hmod.of_dvd (dvd_pow_self ℓ (by omega)))).mpr ha_cop
    have hvp : ((ℓ ^ v - 1) + t * ℓ ^ v + 1).factorization ℓ = v := by
      have heq : (ℓ ^ v - 1) + t * ℓ ^ v + 1 = (t + 1) * ℓ ^ v := by rw [add_mul, one_mul]; omega
      rw [heq, Nat.factorization_mul (by omega) hℓv_pos.ne', Finsupp.add_apply,
        hℓ.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega),
        zero_add]
    have hvm : ((ℓ ^ v - 1) + t * ℓ ^ v - 1).factorization ℓ = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hdiv : ℓ ∣ (t + 1) * ℓ ^ v := dvd_mul_of_dvd_right (dvd_pow_self ℓ (by omega)) _
      have heq : ((ℓ ^ v - 1) + t * ℓ ^ v - 1) + 2 = (t + 1) * ℓ ^ v := by rw [add_mul, one_mul]; omega
      have h2d : ℓ ∣ 2 := (Nat.dvd_add_right hd).mp (heq.symm ▸ hdiv)
      have := Nat.le_of_dvd (by decide) h2d
      omega
    have hv2 : (((ℓ ^ v - 1) + t * ℓ ^ v) ^ 2 - 1).factorization ℓ = v := by
      rw [← Williams.Local.prod_neighbors (by omega),
        Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hvm, hvp, zero_add]
    exact ⟨hlt, by omega, hcop_b, hmod, hv2⟩
  have hcart : ∀ b < ℓ ^ e, b ∈ L ↔
      Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = 1 ∧
      let u := ((b + ℓ ^ e - 1) / 1) % (ℓ ^ e / 1)
      Nat.Coprime u ℓ ∧ u ≡ ℓ ^ v - 2 [MOD ℓ ^ v] ∧ u ∉ ({ℓ ^ e - 2} : Finset ℕ) := by
    intro b hb
    simp only [Nat.div_one, mem_singleton]
    rw [hL_mem]
    constructor
    · rintro ⟨t, htℓ, rfl⟩
      have hlt := (hL_spec _ ((hL_mem _).mpr ⟨t, htℓ, rfl⟩)).1
      have hu_eq : ((ℓ ^ v - 1) + t * ℓ ^ v + ℓ ^ e - 1) % ℓ ^ e = (ℓ ^ v - 2) + t * ℓ ^ v := by
        have heq : (ℓ ^ v - 1) + t * ℓ ^ v + ℓ ^ e - 1 = ((ℓ ^ v - 2) + t * ℓ ^ v) + ℓ ^ e := by omega
        have hlt' : (ℓ ^ v - 2) + t * ℓ ^ v < ℓ ^ e := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
      have hnot_ℓ : ¬ ℓ ∣ (ℓ ^ v - 2) + t * ℓ ^ v := fun hd => by
        have hdiv : ℓ ∣ (t + 1) * ℓ ^ v := dvd_mul_of_dvd_right (dvd_pow_self ℓ (by omega)) _
        have heq : ((ℓ ^ v - 2) + t * ℓ ^ v) + 2 = (t + 1) * ℓ ^ v := by rw [add_mul, one_mul]; omega
        have h2d : ℓ ∣ 2 := (Nat.dvd_add_right hd).mp (heq.symm ▸ hdiv)
        have := Nat.le_of_dvd (by decide) h2d
        omega
      have hcop_u : Nat.Coprime ((ℓ ^ v - 2) + t * ℓ ^ v) ℓ :=
        (hℓ.coprime_iff_not_dvd.mpr hnot_ℓ).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Nat.coprime_iff_gcd_eq_one]
        have hmod : (ℓ ^ v - 1) + t * ℓ ^ v + ℓ ^ e - 1 ≡ (ℓ ^ v - 2) + t * ℓ ^ v [MOD ℓ] := by
          rw [← hu_eq]; exact (Nat.mod_modEq _ _).symm.of_dvd (dvd_pow_self ℓ (Nat.succ_ne_zero v))
        exact ((coprime_of_modEq hℓ hmod).mpr hcop_u).pow_right e
      · rwa [hu_eq]
      · rw [hu_eq]; simp [Nat.ModEq, Nat.add_mul_mod_self_right]
      · rw [hu_eq, show ℓ ^ e = ℓ * ℓ ^ v from pow_succ' ℓ v]
        have h1 : (t + 1) * ℓ ^ v ≤ (ℓ - 1) * ℓ ^ v := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at h1
        have h2' : (ℓ - 1) * ℓ ^ v + ℓ ^ v = ℓ * ℓ ^ v := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
    · rintro ⟨_, _, hmod, hne⟩
      have hb_pos : 1 ≤ b := by
        by_contra! h0
        have hz : b = 0 := by omega
        subst hz
        have hu : (0 + ℓ ^ e - 1) % ℓ ^ e = ℓ ^ e - 1 := by
          rw [zero_add]
          exact Nat.mod_eq_of_lt (by have := pow_pos hℓ.pos e; omega)
        rw [hu] at hmod
        have hm2 := (hmod.of_dvd (dvd_pow_self ℓ (by omega))).add_right 1
        rw [Nat.sub_add_cancel (pow_pos hℓ.pos e)] at hm2
        have hdiv2 : ℓ ∣ ℓ ^ v - 2 + 1 := Nat.modEq_zero_iff_dvd.mp
          (hm2.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self ℓ (by omega))))
        have heq : (ℓ ^ v - 2 + 1) + 1 = ℓ ^ v := by omega
        exact hℓ.not_dvd_one ((Nat.dvd_add_right hdiv2).mp (heq.symm ▸ dvd_pow_self ℓ (by omega)))
      have hu_eq : (b + ℓ ^ e - 1) % ℓ ^ e = b - 1 := by
        have heq : b + ℓ ^ e - 1 = (b - 1) + ℓ ^ e := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hu_eq] at hmod hne
      change (b - 1) % ℓ ^ v = (ℓ ^ v - 2) % ℓ ^ v at hmod
      rw [Nat.mod_eq_of_lt (by omega : ℓ ^ v - 2 < ℓ ^ v)] at hmod
      set t := (b - 1) / ℓ ^ v
      have hb_eq : b = (ℓ ^ v - 1) + t * ℓ ^ v := by
        have hdiv := Nat.mod_add_div (b - 1) (ℓ ^ v)
        rw [hmod, mul_comm] at hdiv
        dsimp only [t]
        omega
      have htℓ : t < ℓ - 1 := by
        rw [show ℓ ^ e = ℓ * ℓ ^ v from pow_succ' ℓ v] at hb hne
        by_contra! hge
        have ht_lt : t < ℓ := by
          have : t * ℓ ^ v < ℓ * ℓ ^ v := by rw [hb_eq] at hb; omega
          exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
        have ht_eq : t = ℓ - 1 := by omega
        apply hne
        rw [hb_eq, ht_eq]
        have h2' : (ℓ - 1) * ℓ ^ v + ℓ ^ v = ℓ * ℓ ^ v := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      exact ⟨t, htℓ, hb_eq⟩
  refine ⟨e, L, 1, ℓ ^ v, ℓ ^ v - 2, {ℓ ^ e - 2}, by omega, by omega,
    card_pos.mp (by rw [hL_card]; omega),
    fun b hb => let s := hL_spec b hb; ⟨s.1, s.2.2.1, s.2.2.2.1⟩,
    by decide, one_dvd _, by rw [Nat.div_one]; exact dvd_pow_self ℓ (by omega),
    by rw [Nat.div_one]; exact pow_dvd_pow ℓ (Nat.le_succ v), by simp, hcart, ?_,
    dvd_rfl, by rw [hL_card]⟩
  intro b hb p hp hpb
  have s := hL_spec b hb
  have hv_b : (b ^ 2 - 1).factorization ℓ = v := s.2.2.2.2
  have hle_m := mNu_factorization_le_sq_sub_one hν hp h2
  have hval := odd_prime_val_sq_sub_one_eq (p := p) hℓ s.2.1 (by rw [hv_b]; exact hpb)
  have hle_v : (mNu ν p).factorization ℓ ≤ v := by omega
  refine ⟨by omega, ?_⟩
  have hsq : b ^ 2 ≡ 1 [MOD ℓ ^ (mNu ν p).factorization ℓ] := by
    have hd : ℓ ^ (mNu ν p).factorization ℓ ∣ b ^ 2 - 1 :=
      (pow_dvd_pow ℓ (by omega : (mNu ν p).factorization ℓ ≤ (b ^ 2 - 1).factorization ℓ)).trans
        (Nat.ordProj_dvd (b ^ 2 - 1) ℓ)
    exact ((Nat.modEq_iff_dvd' (by nlinarith [s.2.1] : 1 ≤ b ^ 2)).mpr hd).symm
  exact (pow_odd_modEq_self hk_odd hsq).trans (hpb.symm.of_dvd (pow_dvd_pow ℓ (by omega)))

private lemma common_local_odd_generic {m a ν k ℓ v : ℕ} (hm : 0 < m)
    (hν : ν = 1 ∨ ν = 2) (hpar : Even k → ν = 2 ∧ Nat.gcd (a + 1) m ∣ 2)
    (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hv1 : 1 ≤ v) (hv_eq : v = m.factorization ℓ)
    (ha_cop : Nat.Coprime a ℓ) (hne1 : a % ℓ ^ v ≠ 1) (hnem1 : a % ℓ ^ v ≠ ℓ ^ v - 1) :
    ∃ (e : ℕ) (L : Finset ℕ) (gLoc dLoc rLoc : ℕ) (exclLoc : Finset ℕ),
      1 ≤ e ∧ v ≤ e ∧ L.Nonempty ∧
      (∀ b ∈ L, b < ℓ ^ e ∧ Nat.Coprime b ℓ ∧ b ≡ a [MOD ℓ ^ v]) ∧
      0 < gLoc ∧ gLoc ∣ ℓ ^ e ∧ ℓ ∣ ℓ ^ e / gLoc ∧
      dLoc ∣ ℓ ^ e / gLoc ∧ exclLoc.card ≤ 1 ∧
      (∀ b < ℓ ^ e, b ∈ L ↔
        let q := ℓ ^ e / gLoc
        Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = gLoc ∧
        let u := ((b + ℓ ^ e - 1) / gLoc) % q
        Nat.Coprime u ℓ ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc) ∧
      (∀ b ∈ L, ∀ p : ℕ, p.Prime → p ≡ b [MOD ℓ ^ e] →
        (mNu ν p).factorization ℓ ≤ e ∧
        b ^ k ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]) ∧
      ℓ ^ e ∣ ℓ ^ (v + 1) ∧ ℓ ^ e * (ℓ - 1) ≤ ℓ ^ (v + 1) * L.card := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓv_pos : 0 < ℓ ^ v := pow_pos hℓ.pos v
  have hℓv3 : 3 ≤ ℓ ^ v := by
    calc 3 ≤ ℓ := hℓ3
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ v := Nat.pow_le_pow_right hℓ.pos hv1
  have hℓm : ℓ ∣ m := (dvd_pow_self ℓ (by omega : v ≠ 0)).trans
    ((hℓ.pow_dvd_iff_le_factorization hm.ne').mpr (by omega))
  set b₀ := a % ℓ ^ v
  have hb0_lt : b₀ < ℓ ^ v := Nat.mod_lt a hℓv_pos
  have hb0_cop : Nat.Coprime b₀ ℓ :=
    (coprime_of_modEq hℓ ((Nat.mod_modEq a _).of_dvd (dvd_pow_self ℓ (by omega : v ≠ 0)))).mpr ha_cop
  have hb0_pos : 1 ≤ b₀ := by
    by_contra! h0
    have hz : b₀ = 0 := Nat.lt_one_iff.mp h0
    rw [hz] at hb0_cop
    exact hℓ.ne_one (by simpa using hb0_cop)
  have hb0_ne1 : b₀ ≠ 1 := hne1
  have hb0_nem1 : b₀ ≠ ℓ ^ v - 1 := hnem1
  have hb0_gt1 : 1 < b₀ := by omega
  have hb0_val_lt : (b₀ ^ 2 - 1).factorization ℓ < v := by
    by_contra! hge
    have hb2_gt : 1 < b₀ ^ 2 := by nlinarith
    have hd : ℓ ^ v ∣ b₀ ^ 2 - 1 :=
      (hℓ.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hb2_gt).ne').mpr hge
    rw [← Williams.Local.prod_neighbors hb0_gt1.le] at hd
    have hnot_both : ¬ (ℓ ∣ b₀ - 1 ∧ ℓ ∣ b₀ + 1) := by
      rintro ⟨h1, h2'⟩
      have hd2 : ℓ ∣ 2 := by
        have := Nat.dvd_sub h2' h1
        rw [show (b₀ + 1) - (b₀ - 1) = 2 by omega] at this
        exact this
      have := Nat.le_of_dvd (by decide) hd2
      omega
    by_cases hm' : ℓ ∣ b₀ - 1
    · have hd1 : ℓ ^ v ∣ b₀ - 1 :=
        ((hℓ.coprime_iff_not_dvd.mpr fun h => hnot_both ⟨hm', h⟩).pow_left v).dvd_of_dvd_mul_right hd
      have := Nat.le_of_dvd (by omega) hd1
      omega
    · have hd1 : ℓ ^ v ∣ b₀ + 1 :=
        ((hℓ.coprime_iff_not_dvd.mpr hm').pow_left v).dvd_of_dvd_mul_left hd
      have := Nat.le_of_dvd (by omega) hd1
      omega
  obtain ⟨hg_pos, hg_dvd, hℓq, rLoc, hcart⟩ :=
    singleton_local_cart hℓ hv1 hb0_lt hb0_cop (by omega)
  refine ⟨v, {b₀}, Nat.gcd (b₀ + ℓ ^ v - 1) (ℓ ^ v),
    ℓ ^ v / Nat.gcd (b₀ + ℓ ^ v - 1) (ℓ ^ v), rLoc, ∅, hv1, le_rfl,
    singleton_nonempty b₀,
    fun b hb => by have hb_eq := mem_singleton.mp hb; subst b; exact ⟨hb0_lt, hb0_cop, Nat.mod_modEq a _⟩,
    hg_pos, hg_dvd, hℓq, dvd_rfl, by simp, hcart, ?_,
    pow_dvd_pow ℓ (Nat.le_succ v), ?_⟩
  · intro b hb p hp hpb
    have hb_eq := mem_singleton.mp hb
    subst b
    have hm_le := mNu_factorization_le_sq_sub_one hν hp h2
    have hval_p : (p ^ 2 - 1).factorization ℓ = (b₀ ^ 2 - 1).factorization ℓ :=
      odd_prime_val_sq_sub_one_eq hℓ hb0_gt1 (hpb.of_dvd (pow_dvd_pow ℓ (by omega)))
    refine ⟨by omega, ?_⟩
    rcases Nat.even_or_odd k with he | ho
    · have hgcd2 := (hpar he).2
      have hnot_pp1 : ¬ ℓ ∣ b₀ + 1 := fun hd => by
        have hℓ_a1 : ℓ ∣ a + 1 := by
          have hm' := ((Nat.mod_modEq a (ℓ ^ v)).of_dvd (dvd_pow_self ℓ (by omega))).add_right 1
          exact Nat.modEq_zero_iff_dvd.mp (hm'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
        have := Nat.le_of_dvd (by decide) ((Nat.dvd_gcd hℓ_a1 hℓm).trans hgcd2)
        omega
      have hval_pm1 : (b₀ ^ 2 - 1).factorization ℓ = (b₀ - 1).factorization ℓ := by
        rw [← Williams.Local.prod_neighbors hb0_gt1.le,
          Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot_pp1, add_zero]
      have hb1 : b₀ ≡ 1 [MOD ℓ ^ (mNu ν p).factorization ℓ] := by
        have hd : ℓ ^ (mNu ν p).factorization ℓ ∣ b₀ - 1 :=
          (pow_dvd_pow ℓ (by omega : (mNu ν p).factorization ℓ ≤ (b₀ - 1).factorization ℓ)).trans
            (Nat.ordProj_dvd (b₀ - 1) ℓ)
        exact ((Nat.modEq_iff_dvd' hb0_gt1.le).mpr hd).symm
      exact (pow_modEq_self_of_one hb1).trans (hpb.symm.of_dvd (pow_dvd_pow ℓ (by omega)))
    · have hsq : b₀ ^ 2 ≡ 1 [MOD ℓ ^ (mNu ν p).factorization ℓ] := by
        have hd : ℓ ^ (mNu ν p).factorization ℓ ∣ b₀ ^ 2 - 1 :=
          (pow_dvd_pow ℓ (by omega : (mNu ν p).factorization ℓ ≤ (b₀ ^ 2 - 1).factorization ℓ)).trans
            (Nat.ordProj_dvd (b₀ ^ 2 - 1) ℓ)
        exact ((Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ b₀ ^ 2)).mpr hd).symm
      exact (pow_odd_modEq_self ho hsq).trans (hpb.symm.of_dvd (pow_dvd_pow ℓ (by omega)))
  · rw [card_singleton, mul_one, pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ℓ 1)

private structure CommonLocalOut (m a ν k ℓ : ℕ) where
  e : ℕ
  L : Finset ℕ
  gLoc : ℕ
  dLoc : ℕ
  rLoc : ℕ
  exclLoc : Finset ℕ
  e_pos : 1 ≤ e
  v_le_e : m.factorization ℓ ≤ e
  L_nonempty : L.Nonempty
  L_spec : ∀ b ∈ L, b < ℓ ^ e ∧ Nat.Coprime b ℓ ∧ b ≡ a [MOD ℓ ^ (m.factorization ℓ)]
  gLoc_pos : 0 < gLoc
  gLoc_dvd : gLoc ∣ ℓ ^ e
  qLoc_dvd : ℓ ∣ ℓ ^ e / gLoc
  dLoc_dvd : dLoc ∣ ℓ ^ e / gLoc
  excl_card : exclLoc.card ≤ 1
  cart_iff : ∀ b < ℓ ^ e, b ∈ L ↔
    let q := ℓ ^ e / gLoc
    Nat.gcd (b + ℓ ^ e - 1) (ℓ ^ e) = gLoc ∧
    let u := ((b + ℓ ^ e - 1) / gLoc) % q
    Nat.Coprime u ℓ ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc
  permit : ∀ b ∈ L, ∀ p : ℕ, p.Prime → p ≡ b [MOD ℓ ^ e] →
    (mNu ν p).factorization ℓ ≤ e ∧
    b ^ k ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]
  bound_two : ℓ = 2 → ℓ ^ e ≤ 16 * 2 ^ (m.factorization ℓ) ∧ L.card = 1
  bound_unpresc : ℓ ≠ 2 → m.factorization ℓ = 0 →
    ℓ ^ e ≤ (if ℓ = 3 then 9 else ℓ) ∧ L.card = 1
  bound_presc : ℓ ≠ 2 → 1 ≤ m.factorization ℓ →
    ℓ ^ e ∣ ℓ ^ (m.factorization ℓ + 1) ∧
    ℓ ^ e * (ℓ - 1) ≤ ℓ ^ (m.factorization ℓ + 1) * L.card

private lemma common_local_prime {m a ν k ℓ : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m)
    (hν : ν = 1 ∨ ν = 2) (hk3 : 3 ≤ k)
    (hpar : Even k → ν = 2 ∧ Nat.gcd (a + 1) m ∣ 2)
    (hℓ : ℓ.Prime) :
    Nonempty (CommonLocalOut m a ν k ℓ) := by
  set v := m.factorization ℓ
  by_cases h2 : ℓ = 2
  · subst h2
    obtain ⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      common_local_two hm hcop hν hk3 hpar
    exact ⟨⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11,
      fun _ => ⟨h12, h13⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩⟩
  · by_cases hv0 : v = 0
    · obtain ⟨e, L, gL, dL, rL, exL, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        common_local_odd_unprescribed (k := k) hν hℓ h2
      exact ⟨⟨e, L, gL, dL, rL, exL, h1, by omega, h3,
        fun b hb => ⟨(h4 b hb).1, (h4 b hb).2, by
          rw [show m.factorization ℓ = 0 from hv0, pow_zero]; exact Nat.modEq_one⟩,
        h5, h6, h7, h8, h9, h10, h11,
        fun h => absurd h h2, fun _ _ => ⟨h12, h13⟩, fun _ h => by omega⟩⟩
    · have hv1 : 1 ≤ v := by omega
      have hℓm : ℓ ∣ m := (dvd_pow_self ℓ (by omega)).trans
        ((hℓ.pow_dvd_iff_le_factorization hm.ne').mpr hv1)
      have ha_cop : Nat.Coprime a ℓ := hcop.coprime_dvd_right hℓm
      by_cases hplus1 : a % ℓ ^ v = 1
      · obtain ⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
          common_local_odd_plus1 (k := k) hν hℓ h2 hv1 ha_cop hplus1
        exact ⟨⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11,
          fun h => absurd h h2, fun _ h => absurd h hv0, fun _ _ => ⟨h12, h13⟩⟩⟩
      · by_cases hminus1 : a % ℓ ^ v = ℓ ^ v - 1
        · have hk_odd : Odd k := by
            rw [← Nat.not_even_iff_odd]
            intro he
            have hgcd2 := (hpar he).2
            have hℓv_pos : 0 < ℓ ^ v := pow_pos hℓ.pos v
            have hℓ_dvd_a1 : ℓ ∣ a + 1 := by
              have hm' : a ≡ ℓ ^ v - 1 [MOD ℓ ^ v] := by
                change a % ℓ ^ v = (ℓ ^ v - 1) % ℓ ^ v
                rw [hminus1, Nat.mod_eq_of_lt (by omega)]
              have hm1 := (hm'.add_right 1).of_dvd (dvd_pow_self ℓ (by omega))
              rw [Nat.sub_add_cancel hℓv_pos] at hm1
              exact Nat.modEq_zero_iff_dvd.mp
                (hm1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self ℓ (by omega))))
            have hle := Nat.le_of_dvd (by decide) ((Nat.dvd_gcd hℓ_dvd_a1 hℓm).trans hgcd2)
            have := hℓ.two_le; omega
          obtain ⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
            common_local_odd_minus1 hν hℓ h2 hv1 ha_cop hk_odd hminus1
          exact ⟨⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11,
            fun h => absurd h h2, fun _ h => absurd h hv0, fun _ _ => ⟨h12, h13⟩⟩⟩
        · obtain ⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
            common_local_odd_generic hm hν hpar hℓ h2 hv1 rfl ha_cop hplus1 hminus1
          exact ⟨⟨e, L, gL, dL, rL, exL, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11,
            fun h => absurd h h2, fun _ h => absurd h hv0, fun _ _ => ⟨h12, h13⟩⟩⟩

/-- **Theorem 2.3 (local lift construction)**: given any reduced class `a mod m`,
`ν ∈ {1, 2}`, and `k ≥ 3` (with `ν = 2` and `gcd(a + 1, m) ∣ 2` when `k` is even),
constructs a `LocalPrescription ν k` with `d = 1`, `B = H`, `U b = b^k`, `c₀ = a₁ = a₂ = b`,
every `b ∈ Ω` lifting `a mod m`, and explicit size bounds
`B ≤ 720 * m * rad(m)` and `B * ∏_{ℓ ∣ m, ℓ odd} (ℓ - 1) ≤ 720 * m * |Ω| * ∏_{ℓ ∣ m, ℓ odd} ℓ`. -/
theorem common_local_lift {m a ν k : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m)
    (hν : ν = 1 ∨ ν = 2) (hk3 : 3 ≤ k)
    (hpar : Even k → ν = 2 ∧ Nat.gcd (a + 1) m ∣ 2) :
    ∃ lp : LocalPrescription ν k,
      lp.d = 1 ∧ lp.B = lp.H ∧ m ∣ lp.B ∧
      (∀ b ∈ lp.Ω, b ≡ a [MOD m]) ∧
      (∀ b ∈ lp.Ω, lp.U b ≡ b ^ k [MOD lp.B] ∧
        lp.c₀ b ≡ b [MOD lp.H] ∧ lp.a₁ b ≡ b [MOD lp.B] ∧ lp.a₂ b ≡ b [MOD lp.B]) ∧
      lp.B ≤ 720 * m * (∏ ℓ ∈ m.primeFactors, ℓ) ∧
      lp.B * (∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), (ℓ - 1)) ≤
        720 * m * lp.Ω.card * (∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), ℓ) := by
  classical
  set S := (30 * m).primeFactors with hS_def
  have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have h2S : 2 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (by decide) m, by omega⟩
  have h3S : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_mul_of_dvd_left (by decide) m, by omega⟩
  have h5S : 5 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left (by decide) m, by omega⟩
  have hmS : m.primeFactors ⊆ S := fun ℓ hℓ => by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hℓ
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hd 30, by omega⟩
  let loc (ℓ : ℕ) (hℓ : ℓ ∈ S) : CommonLocalOut m a ν k ℓ :=
    Classical.choice (common_local_prime hm hcop hν hk3 hpar (hS_prime ℓ hℓ))
  let e (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).e else 1
  let L (ℓ : ℕ) : Finset ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).L else {1}
  let gLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).gLoc else 1
  let dLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).dLoc else 1
  let rLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).rLoc else 0
  let exclLoc (ℓ : ℕ) : Finset ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).exclLoc else ∅
  have he_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : e ℓ = (loc ℓ hℓ).e := dif_pos hℓ
  have hL_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : L ℓ = (loc ℓ hℓ).L := dif_pos hℓ
  have hg_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : gLoc ℓ = (loc ℓ hℓ).gLoc := dif_pos hℓ
  have hd_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : dLoc ℓ = (loc ℓ hℓ).dLoc := dif_pos hℓ
  have hr_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : rLoc ℓ = (loc ℓ hℓ).rLoc := dif_pos hℓ
  have hex_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : exclLoc ℓ = (loc ℓ hℓ).exclLoc := dif_pos hℓ
  let P : PrimeByPrimeData ν k := {
    d := 1
    S := S
    eB := e
    eH := e
    L := L
    gLoc := gLoc
    dLoc := dLoc
    rLoc := rLoc
    exclLoc := exclLoc
    ULoc := fun _ b => b ^ k
    c₀Loc := fun _ b => b
    a₁Loc := fun _ b => b
    a₂Loc := fun _ b => b
    d_sf := squarefree_one
    d_cop6 := Nat.coprime_one_left 6
    S_prime := hS_prime
    two_mem := h2S
    three_mem := h3S
    five_mem := h5S
    d_sub_S := by simp
    d_mNu_dvd := by simp
    eB_pos := fun ℓ hℓ => by rw [he_eq ℓ hℓ]; exact (loc ℓ hℓ).e_pos
    eB_le_eH := fun _ _ => le_rfl
    L_nonempty := fun ℓ hℓ => by rw [hL_eq ℓ hℓ]; exact (loc ℓ hℓ).L_nonempty
    L_lt := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; rw [he_eq ℓ hℓ]; exact ((loc ℓ hℓ).L_spec b hb).1
    L_coprime := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; exact ((loc ℓ hℓ).L_spec b hb).2.1
    gLoc_pos := fun ℓ hℓ => by rw [hg_eq ℓ hℓ]; exact (loc ℓ hℓ).gLoc_pos
    gLoc_dvd := fun ℓ hℓ => by rw [hg_eq ℓ hℓ, he_eq ℓ hℓ]; exact (loc ℓ hℓ).gLoc_dvd
    qLoc_dvd := fun ℓ hℓ => by rw [hg_eq ℓ hℓ, he_eq ℓ hℓ]; exact (loc ℓ hℓ).qLoc_dvd
    local_cart_spec := fun ℓ hℓ => by
      rw [hd_eq ℓ hℓ, hg_eq ℓ hℓ, he_eq ℓ hℓ, hex_eq ℓ hℓ]
      exact ⟨(loc ℓ hℓ).dLoc_dvd, (loc ℓ hℓ).excl_card.trans (by decide)⟩
    local_cart_iff := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ, he_eq ℓ hℓ, hg_eq ℓ hℓ, hd_eq ℓ hℓ, hr_eq ℓ hℓ, hex_eq ℓ hℓ]
      rw [he_eq ℓ hℓ] at hb
      exact (loc ℓ hℓ).cart_iff b hb
    ULoc_coprime := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; exact ((loc ℓ hℓ).L_spec b hb).2.1.pow_left k
    c₀Loc_coprime := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; exact ((loc ℓ hℓ).L_spec b hb).2.1
    a₁Loc_coprime := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; exact ((loc ℓ hℓ).L_spec b hb).2.1
    a₂Loc_coprime := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; exact ((loc ℓ hℓ).L_spec b hb).2.1
    k_large := by simpa using hk3
    seed_loc := by simp
    smallproduct_loc := fun ℓ _ b _ => by
      have heq : b ^ k = b * b * b * b ^ (k - 0 - 3) := by
        rw [show b * b * b = b ^ 3 by ring, ← pow_add, show 3 + (k - 0 - 3) = k by omega]
      simp only [Nat.primeFactors_one, card_empty]
      rw [← heq]
    permit_loc := fun ℓ hℓ b hb p hp hcl => by
      have hpb : p ≡ b [MOD ℓ ^ (e ℓ)] := by
        rcases hcl with h | h | h | h <;> exact h
      rw [hL_eq ℓ hℓ] at hb
      rw [he_eq ℓ hℓ] at hpb ⊢
      have hp' := (loc ℓ hℓ).permit b hb p hp hpb
      simpa using hp'
  }
  obtain ⟨lp, hd1, hS_eq, hB_eq, hH_eq, hΩ_card, hΩ_loc, hU_loc, hc₀_loc, ha₁_loc, ha₂_loc⟩ :=
    crt_assemble P
  have hm_eq : m = ∏ ℓ ∈ S, ℓ ^ (m.factorization ℓ) := by
    rw [← Finset.prod_subset hmS (fun ℓ hℓ hnot => by
      rw [Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hS_prime ℓ hℓ, hd, hm.ne'⟩)), pow_zero])]
    exact (Nat.prod_factorization_pow_eq_self hm.ne').symm
  let CB : ℕ → ℕ := fun ℓ => if ℓ = 2 then 16 else if ℓ = 3 then 9 else if ℓ = 5 then 5 else 1
  have hCB_prod : (∏ ℓ ∈ S, CB ℓ) = 720 := by
    have hsub : ({2, 3, 5} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [← Finset.prod_subset hsub (fun ℓ _ hnot => by
      simp only [mem_insert, mem_singleton, not_or] at hnot
      simp [CB, hnot.1, hnot.2.1, hnot.2.2])]
    decide
  have hℓ35 : ∀ ℓ ∈ S, ℓ ≠ 2 → m.factorization ℓ = 0 → ℓ = 3 ∨ ℓ = 5 := by
    intro ℓ hℓ h2' hv0
    have h30m : ℓ ∣ 30 * m := Nat.dvd_of_mem_primeFactors hℓ
    rcases (hS_prime ℓ hℓ).dvd_mul.mp h30m with h30 | hm'
    · have hle := Nat.le_of_dvd (by decide : 0 < 30) h30
      have hpr := hS_prime ℓ hℓ
      interval_cases ℓ <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl h2'
              | exact absurd hpr (by decide) | exact absurd h30 (by decide)
    · have := (hS_prime ℓ hℓ).factorization_pos_of_dvd hm.ne' hm'
      omega
  refine ⟨lp, hd1, hB_eq.trans hH_eq.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm_eq, hB_eq]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun ℓ hℓ =>
      pow_dvd_pow ℓ (by change m.factorization ℓ ≤ e ℓ; rw [he_eq ℓ hℓ]; exact (loc ℓ hℓ).v_le_e)
  · intro b hb
    have hm_prod : m = ∏ ℓ ∈ m.primeFactors, ℓ ^ (m.factorization ℓ) :=
      (Nat.prod_factorization_pow_eq_self hm.ne').symm
    rw [hm_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓS : ℓ ∈ S := hmS hℓ
    have hv_le : m.factorization ℓ ≤ e ℓ := by rw [he_eq ℓ hℓS]; exact (loc ℓ hℓS).v_le_e
    have hmem : b % ℓ ^ (e ℓ) ∈ (loc ℓ hℓS).L := by rw [← hL_eq ℓ hℓS]; exact hΩ_loc b hb ℓ hℓS
    have hmod_a := ((loc ℓ hℓS).L_spec _ hmem).2.2
    exact ((Nat.mod_modEq b (ℓ ^ (e ℓ))).symm.of_dvd (pow_dvd_pow ℓ hv_le)).trans hmod_a
  · intro b hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hB_eq, modEq_prod_prime_pow_iff hS_prime]
      intro ℓ hℓ
      exact (hU_loc b hb ℓ hℓ).trans ((Nat.mod_modEq b (ℓ ^ (e ℓ))).pow k)
    · rw [hH_eq, modEq_prod_prime_pow_iff hS_prime]
      intro ℓ hℓ
      exact (hc₀_loc b hb ℓ hℓ).trans (Nat.mod_modEq b (ℓ ^ (e ℓ)))
    · rw [hB_eq, modEq_prod_prime_pow_iff hS_prime]
      intro ℓ hℓ
      exact (ha₁_loc b hb ℓ hℓ).trans (Nat.mod_modEq b (ℓ ^ (e ℓ)))
    · rw [hB_eq, modEq_prod_prime_pow_iff hS_prime]
      intro ℓ hℓ
      exact (ha₂_loc b hb ℓ hℓ).trans (Nat.mod_modEq b (ℓ ^ (e ℓ)))
  · let RB : ℕ → ℕ := fun ℓ => if ℓ ∈ m.primeFactors then ℓ else 1
    have hRB_prod : (∏ ℓ ∈ S, RB ℓ) = ∏ ℓ ∈ m.primeFactors, ℓ := by
      rw [← Finset.prod_subset hmS (fun ℓ _ hnot => if_neg hnot)]
      exact Finset.prod_congr rfl fun ℓ hℓ => if_pos hℓ
    have hfac : ∀ ℓ ∈ S, ℓ ^ (e ℓ) ≤ CB ℓ * ℓ ^ (m.factorization ℓ) * RB ℓ := by
      intro ℓ hℓ
      rw [he_eq ℓ hℓ]
      by_cases h2' : ℓ = 2
      · subst h2'
        have hle := ((loc 2 hℓ).bound_two rfl).1
        have hRB1 : 1 ≤ RB 2 := by
          dsimp [RB]; split
          · exact by decide
          · exact le_rfl
        calc 2 ^ (loc 2 hℓ).e ≤ 16 * 2 ^ (m.factorization 2) * 1 := by omega
          _ ≤ CB 2 * 2 ^ (m.factorization 2) * RB 2 := by
              simp only [CB, ↓reduceIte]; exact Nat.mul_le_mul_left _ hRB1
      · by_cases hv0 : m.factorization ℓ = 0
        · have hle := ((loc ℓ hℓ).bound_unpresc h2' hv0).1
          have hRB1 : 1 ≤ RB ℓ := by
            dsimp [RB]; split
            · exact (hS_prime ℓ hℓ).one_le
            · exact le_rfl
          rcases hℓ35 ℓ hℓ h2' hv0 with rfl | rfl
          · simp only [CB, hv0, pow_zero, mul_one] at hle ⊢
            exact hle.trans (Nat.le_mul_of_pos_right 9 hRB1)
          · simp only [CB, hv0, pow_zero, mul_one] at hle ⊢
            exact hle.trans (Nat.le_mul_of_pos_right 5 hRB1)
        · have hv1 : 1 ≤ m.factorization ℓ := by omega
          have hmemm : ℓ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hS_prime ℓ hℓ,
            (dvd_pow_self ℓ (by omega)).trans
              ((hS_prime ℓ hℓ).pow_dvd_iff_le_factorization hm.ne' |>.mpr hv1), hm.ne'⟩
          have hle := Nat.le_of_dvd (pow_pos (hS_prime ℓ hℓ).pos _)
            ((loc ℓ hℓ).bound_presc h2' hv1).1
          have hCB1 : 1 ≤ CB ℓ := by dsimp [CB]; split_ifs <;> decide
          rw [pow_succ] at hle
          calc ℓ ^ (loc ℓ hℓ).e ≤ 1 * ℓ ^ (m.factorization ℓ) * ℓ := by simpa using hle
            _ ≤ CB ℓ * ℓ ^ (m.factorization ℓ) * RB ℓ := by
                simp only [RB, hmemm, ↓reduceIte]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCB1)
    calc lp.B = ∏ ℓ ∈ S, ℓ ^ (e ℓ) := hB_eq
      _ ≤ ∏ ℓ ∈ S, (CB ℓ * ℓ ^ (m.factorization ℓ) * RB ℓ) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hfac
      _ = (∏ ℓ ∈ S, CB ℓ) * (∏ ℓ ∈ S, ℓ ^ (m.factorization ℓ)) * (∏ ℓ ∈ S, RB ℓ) := by
          simp only [Finset.prod_mul_distrib]
      _ = 720 * m * ∏ ℓ ∈ m.primeFactors, ℓ := by rw [hCB_prod, ← hm_eq, hRB_prod]
  · let Fℓ : ℕ → ℕ := fun ℓ => if ℓ ∈ m.primeFactors.filter (· ≠ 2) then ℓ - 1 else 1
    let Gℓ : ℕ → ℕ := fun ℓ => if ℓ ∈ m.primeFactors.filter (· ≠ 2) then ℓ else 1
    have hsubF : m.primeFactors.filter (· ≠ 2) ⊆ S := (filter_subset _ _).trans hmS
    have hF_prod : (∏ ℓ ∈ S, Fℓ ℓ) = ∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), (ℓ - 1) := by
      rw [← Finset.prod_subset hsubF (fun ℓ _ hnot => if_neg hnot)]
      exact Finset.prod_congr rfl fun ℓ hℓ => if_pos hℓ
    have hG_prod : (∏ ℓ ∈ S, Gℓ ℓ) = ∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), ℓ := by
      rw [← Finset.prod_subset hsubF (fun ℓ _ hnot => if_neg hnot)]
      exact Finset.prod_congr rfl fun ℓ hℓ => if_pos hℓ
    have hfac : ∀ ℓ ∈ S, ℓ ^ (e ℓ) * Fℓ ℓ ≤ CB ℓ * ℓ ^ (m.factorization ℓ) * (L ℓ).card * Gℓ ℓ := by
      intro ℓ hℓ
      rw [he_eq ℓ hℓ, hL_eq ℓ hℓ]
      by_cases h2' : ℓ = 2
      · subst h2'
        have h2b := (loc 2 hℓ).bound_two rfl
        simp [Fℓ, Gℓ, CB, h2b.2, h2b.1]
      · by_cases hv0 : m.factorization ℓ = 0
        · have hb0 := (loc ℓ hℓ).bound_unpresc h2' hv0
          have hnotm : ℓ ∉ m.primeFactors.filter (· ≠ 2) := fun hm' => by
            have := (hS_prime ℓ hℓ).factorization_pos_of_dvd hm.ne'
              (Nat.dvd_of_mem_primeFactors (mem_filter.mp hm').1)
            omega
          rw [show Fℓ ℓ = 1 from if_neg hnotm, show Gℓ ℓ = 1 from if_neg hnotm, hb0.2, hv0,
            pow_zero, mul_one, mul_one, mul_one]
          rcases hℓ35 ℓ hℓ h2' hv0 with rfl | rfl
          · simpa [CB] using hb0.1
          · simpa [CB] using hb0.1
        · have hv1 : 1 ≤ m.factorization ℓ := by omega
          have hmemm : ℓ ∈ m.primeFactors.filter (· ≠ 2) := mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hS_prime ℓ hℓ,
              (dvd_pow_self ℓ (by omega)).trans
                ((hS_prime ℓ hℓ).pow_dvd_iff_le_factorization hm.ne' |>.mpr hv1), hm.ne'⟩, h2'⟩
          have hle := ((loc ℓ hℓ).bound_presc h2' hv1).2
          have hCB1 : 1 ≤ CB ℓ := by dsimp [CB]; split_ifs <;> decide
          simp only [Fℓ, Gℓ, hmemm, ↓reduceIte]
          calc ℓ ^ (loc ℓ hℓ).e * (ℓ - 1) ≤ ℓ ^ (m.factorization ℓ + 1) * (loc ℓ hℓ).L.card := hle
            _ = 1 * ℓ ^ (m.factorization ℓ) * (loc ℓ hℓ).L.card * ℓ := by rw [pow_succ]; ring
            _ ≤ CB ℓ * ℓ ^ (m.factorization ℓ) * (loc ℓ hℓ).L.card * ℓ := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCB1))
    calc lp.B * (∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), (ℓ - 1))
        = ∏ ℓ ∈ S, (ℓ ^ (e ℓ) * Fℓ ℓ) := by rw [hB_eq, ← hF_prod, Finset.prod_mul_distrib]
      _ ≤ ∏ ℓ ∈ S, (CB ℓ * ℓ ^ (m.factorization ℓ) * (L ℓ).card * Gℓ ℓ) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hfac
      _ = (∏ ℓ ∈ S, CB ℓ) * (∏ ℓ ∈ S, ℓ ^ (m.factorization ℓ)) *
            (∏ ℓ ∈ S, (L ℓ).card) * (∏ ℓ ∈ S, Gℓ ℓ) := by
          simp only [Finset.prod_mul_distrib]
      _ = 720 * m * lp.Ω.card * (∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), ℓ) := by
          rw [hCB_prod, ← hm_eq, ← hΩ_card, hG_prod]

/-! ### Deduction of Theorem 1.1 from Theorem 2.3 -/

open Classical in
/-- **Theorem 1.1 deduced from Theorem 2.3**: if for a fixed constant `C ≥ 1` and reduced class
`a mod m` there are at least `k^(3k)` integers `n ≤ k^(Ck)` in `W*` of length `k` with all prime
factors `≡ a mod m` for every sufficiently large odd `k`, then for `c = 1 / C` and all
sufficiently large `T : ℝ`, there are at least `T^c` integers `n ≤ T` in `W*` satisfying
`n ≡ p ≡ a (mod m)` for all `p ∣ n`. -/
theorem theorem_1_1_of_common_count {C m a : ℕ} (hC : 1 ≤ C) (hm : 0 < m)
    (hcop : Nat.Coprime a m)
    (hcount : ∃ k₀ : ℕ, ∀ k ≥ k₀, Odd k →
      (k ^ (3 * k) : ℝ) ≤
        ((Finset.range (k ^ (C * k) + 1)).filter (fun n =>
          IsFullWilliams n ∧ n.primeFactors.card = k ∧
            ∀ p ∈ n.primeFactors, p ≡ a [MOD m])).card) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ ((C : ℝ)⁻¹) ≤
        ((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧ n ≡ a [MOD m] ∧
            ∀ p ∈ n.primeFactors, p ≡ a [MOD m])).card := by
  classical
  obtain ⟨k₀, hk₀⟩ := hcount
  let M : ℕ := 2 * Nat.totient m
  have hM_pos : 0 < M := Nat.mul_pos (by decide) (Nat.totient_pos.mpr hm)
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hM_pos' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let L₁ : ℝ := max 1000 (100 * (C : ℝ) * ((k₀ : ℝ) + (M : ℝ) + 2))
  refine ⟨Real.exp (Real.exp L₁), fun T hT => ?_⟩
  have hL₁_ge : (1000 : ℝ) ≤ L₁ := le_max_left _ _
  have hL₁_big : 100 * (C : ℝ) * ((k₀ : ℝ) + (M : ℝ) + 2) ≤ L₁ := le_max_right _ _
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  set y : ℝ := Real.log T
  have hy_ge : Real.exp L₁ ≤ y := by
    rw [← Real.log_exp (Real.exp L₁)]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy_ge
  set L : ℝ := Real.log y
  have hL_ge : L₁ ≤ L := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos _) hy_ge
  have hL1000 : (1000 : ℝ) ≤ L := hL₁_ge.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have h2CL_ge1 : (1 : ℝ) ≤ 2 * (C : ℝ) * L := by
    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    nlinarith
  have hy_lb : L ^ 2 / 4 ≤ y := by
    have hexp_half : L / 2 ≤ Real.exp (L / 2) := by
      linarith [Real.add_one_le_exp (L / 2)]
    have hsq : (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hexp_half 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (L / 2) = L by ring, Real.exp_log hy_pos] at hsq
    linarith
  set u : ℝ := y / (2 * (C : ℝ) * L)
  have hu_ge : 12 * ((k₀ : ℝ) + (M : ℝ) + 2) ≤ u := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 100 * (C : ℝ) * ((k₀ : ℝ) + (M : ℝ) + 2) ≤ L := hL₁_big.trans hL_ge
    nlinarith
  have huM_ge : (12 : ℝ) ≤ u / M := by
    rw [le_div_iff₀ hM_pos']
    have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
    nlinarith
  set q : ℕ := ⌊u / M⌋₊ - 1
  have hfl_ge : 12 ≤ ⌊u / M⌋₊ := Nat.le_floor huM_ge
  have hq_pos : 1 ≤ q := by omega
  set k : ℕ := 1 + M * q
  have hk_le_u : (k : ℝ) ≤ u := by
    have hfl_le : (⌊u / M⌋₊ : ℝ) ≤ u / M := Nat.floor_le (by linarith)
    have hq_cast : (q : ℝ) = (⌊u / M⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌊u / M⌋₊), Nat.cast_one]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have hk_cast : (k : ℝ) = 1 + (M : ℝ) * (q : ℝ) := by push_cast [k]; ring
    rw [hk_cast, hq_cast]
    have hmul : (M : ℝ) * (⌊u / M⌋₊ : ℝ) ≤ u := (le_div_iff₀' hM_pos').mp hfl_le
    linarith
  have hk_ge_u : u - 2 * (M : ℝ) ≤ (k : ℝ) := by
    have hlt : u / M < (⌊u / M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u / M)
    have hq_cast : (q : ℝ) = (⌊u / M⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌊u / M⌋₊), Nat.cast_one]
    have hk_cast : (k : ℝ) = 1 + (M : ℝ) * (q : ℝ) := by push_cast [k]; ring
    rw [hk_cast, hq_cast]
    have hmul : u < (M : ℝ) * ((⌊u / M⌋₊ : ℝ) + 1) := (div_lt_iff₀' hM_pos').mp hlt
    linarith
  have hk_ge_56u : (5 / 6 : ℝ) * u ≤ (k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
    nlinarith
  have hk_ge_k0 : k₀ ≤ k := by
    have : (k₀ : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hk_ge2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by
      have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
      nlinarith
    exact_mod_cast this
  have hk_mod : k ≡ 1 [MOD 2 * Nat.totient m] := by
    change (1 + M * q) % M = 1 % M
    rw [Nat.add_mul_mod_self_left]
  obtain ⟨hk_odd, hak_mod⟩ :=
    odd_power_exponent (b := a) hcop (⟨0, rfl⟩ : Odd 1) (by rw [pow_one]) hk_mod
  have hpow_le_T : k ^ (C * k) ≤ ⌊T⌋₊ := by
    apply Nat.le_floor
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk_le_y : (k : ℝ) ≤ y := hk_le_u.trans (div_le_self hy_pos.le h2CL_ge1)
    have hlog_k_le : Real.log (k : ℝ) ≤ L := Real.log_le_log hk_pos hk_le_y
    have hlog_pow : Real.log ((k ^ (C * k) : ℕ) : ℝ) < Real.log T := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      have h1 : (C : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ (C : ℝ) * u * L := by
        have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        calc (C : ℝ) * (k : ℝ) * Real.log (k : ℝ)
            ≤ (C : ℝ) * u * Real.log (k : ℝ) := by gcongr
          _ ≤ (C : ℝ) * u * L := by gcongr
      have h2 : (C : ℝ) * u * L = y / 2 := by
        dsimp [u]; field_simp
      linarith
    exact (Real.log_lt_log_iff (by positivity) hT_pos).mp hlog_pow |>.le
  have hT_le_cnt : T ^ ((C : ℝ)⁻¹) ≤ (k ^ (3 * k) : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlog_L : Real.log L ≤ L / 12 := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le] at hs
      have hsq24 : (24 : ℝ) * Real.sqrt L ≤ L := by
        have h1 : (24 : ℝ) ^ 2 * L ≤ L ^ 2 := by nlinarith
        have h2 : ((24 : ℝ) * Real.sqrt L) ^ 2 ≤ L ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hL_pos.le]; exact h1
        nlinarith [Real.sqrt_nonneg L]
      linarith
    have hlog_C : Real.log ((12 / 5 : ℝ) * C) ≤ L / 12 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (12 / 5 : ℝ) * C)
      have h2 : 100 * (C : ℝ) ≤ L := by
        have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
        have : 100 * (C : ℝ) * 2 ≤ 100 * (C : ℝ) * ((k₀ : ℝ) + (M : ℝ) + 2) := by nlinarith
        linarith [hL₁_big, hL_ge]
      linarith
    have hlog_k_ge : (5 / 6 : ℝ) * L ≤ Real.log (k : ℝ) := by
      have h56 : Real.log ((5 / 6 : ℝ) * u) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by positivity) hk_ge_56u
      have heq : (5 / 6 : ℝ) * u = y / ((12 / 5 : ℝ) * (C : ℝ) * L) := by
        dsimp [u]; field_simp; ring
      rw [heq, Real.log_div hy_pos.ne' (by positivity),
        Real.log_mul (by positivity) hL_pos.ne'] at h56
      linarith
    have hlog_le : Real.log (T ^ ((C : ℝ)⁻¹)) ≤ Real.log ((k : ℝ) ^ (3 * k)) := by
      rw [Real.log_rpow hT_pos, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      have hprod : (5 / 6 : ℝ) * u * ((5 / 6 : ℝ) * L) ≤ (k : ℝ) * Real.log (k : ℝ) :=
        mul_le_mul hk_ge_56u hlog_k_ge (by positivity) (by positivity)
      have hval : 3 * ((5 / 6 : ℝ) * u * ((5 / 6 : ℝ) * L)) = (25 / 24 : ℝ) * (y * (C : ℝ)⁻¹) := by
        dsimp [u]; field_simp; ring
      have hnn : 0 ≤ y * (C : ℝ)⁻¹ := by positivity
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hT_pos _) (by positivity)).mp hlog_le
  refine hT_le_cnt.trans ((hk₀ k hk_ge_k0 hk_odd).trans ?_)
  exact_mod_cast Finset.card_le_card (fun n hn => by
    obtain ⟨hrng, hfull, hlen, hpmod⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hrng; omega), hfull, ?_, hpmod⟩
    have hprod := Nat.ModEq.prod hpmod
    rw [Nat.prod_primeFactors_of_squarefree hfull.1.2.1, prod_const, hlen] at hprod
    exact hprod.trans hak_mod)

end Williams.Progressions
