/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsAlgebra
import AstraWilliams

/-!
# Section 2 (Parts 1 and 4): Local prescriptions, CRT assembly, and `v_2(φ(n))`

This module formalizes:

* `sPart`: the `𝒮`-part `v_𝒮` of a positive integer and valuation invariance lemmas.
* `LocalPrescription`: the algebraic data of Proposition 2.2, together with a general CRT
  prime-power assembly engine (`crt_assemble`) used by Theorem 2.3 (`WilliamsCommon`)
  and Lemma 2.4 / Theorem 2.5 (`WilliamsLifts`).
* **Theorem 2.3 (necessity & odd-power remarks)** (`even_common_obstruction`,
  `odd_power_necessity`, `odd_power_exponent`).
* **Section 2.4 & Corollary 2.6** (`full_iff_two_val`, `v2_totient_lower`,
  `v2_totient_lower_odd`, `three_le_card`, `totient_dvd_sq_bounds`): the valuation criterion
  `(2.11)`, sharp lower bounds on `v_2(φ(n))`, and all threshold bounds under
  `φ(n) ∣ (n - 1)^2`.
-/

namespace Williams.Progressions

open Finset Williams.Algebra

/-! ### The `𝒮`-part of a positive integer -/

/-- The largest divisor of `v` supported on the primes in `S`. -/
def sPart (S : Finset ℕ) (v : ℕ) : ℕ :=
  ∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ (v.factorization ℓ)

theorem sPart_pos (S : Finset ℕ) (v : ℕ) : 0 < sPart S v :=
  prod_pos fun _ h => pow_pos (mem_filter.mp h).2.pos _

theorem sPart_factorization_eq {S : Finset ℕ} {v ℓ : ℕ} (hℓ : ℓ ∈ S) (hp : ℓ.Prime) :
    (sPart S v).factorization ℓ = v.factorization ℓ := by
  classical
  have hmem : ℓ ∈ S.filter Nat.Prime := mem_filter.mpr ⟨hℓ, hp⟩
  unfold sPart
  rw [Nat.factorization_prod (fun p hp' => (pow_pos (mem_filter.mp hp').2.pos _).ne'),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ℓ]
  · simp [hp.factorization_pow]
  · intro q hq hne
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (mem_filter.mp hq).2.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · intro h; exact absurd hmem h

theorem sPart_factorization_eq_zero {S : Finset ℕ} {v ℓ : ℕ} (hℓ : ℓ ∉ S) :
    (sPart S v).factorization ℓ = 0 := by
  classical
  unfold sPart
  rw [Nat.factorization_prod (fun p hp' => (pow_pos (mem_filter.mp hp').2.pos _).ne'),
    Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  have hne : q ≠ ℓ := fun he => hℓ (he ▸ (mem_filter.mp hq).1)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    (mem_filter.mp hq).2.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]

theorem sPart_dvd (S : Finset ℕ) {v : ℕ} (hv : v ≠ 0) : sPart S v ∣ v := by
  rw [← Nat.factorization_le_iff_dvd (sPart_pos S v).ne' hv]
  intro ℓ
  by_cases hmem : ℓ ∈ S
  · by_cases hp : ℓ.Prime
    · rw [sPart_factorization_eq hmem hp]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  · rw [sPart_factorization_eq_zero hmem]; exact Nat.zero_le _

theorem sPart_dvd_iff {S : Finset ℕ} {v H : ℕ} (hH : H ≠ 0) :
    sPart S v ∣ H ↔ ∀ ℓ ∈ S, ℓ.Prime → v.factorization ℓ ≤ H.factorization ℓ := by
  rw [← Nat.factorization_le_iff_dvd (sPart_pos S v).ne' hH]
  constructor
  · intro h ℓ hℓ hp
    simpa [sPart_factorization_eq hℓ hp] using h ℓ
  · intro h ℓ
    by_cases hmem : ℓ ∈ S
    · by_cases hp : ℓ.Prime
      · rw [sPart_factorization_eq hmem hp]; exact h ℓ hmem hp
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
    · rw [sPart_factorization_eq_zero hmem]; exact Nat.zero_le _

theorem modEq_prod_prime_pow_iff {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {e : ℕ → ℕ} {a b : ℕ} :
    a ≡ b [MOD ∏ ℓ ∈ S, ℓ ^ (e ℓ)] ↔ ∀ ℓ ∈ S, a ≡ b [MOD ℓ ^ (e ℓ)] := by
  constructor
  · intro h ℓ hℓ
    exact h.of_dvd (dvd_prod_of_mem (fun q => q ^ e q) hℓ)
  · intro h
    induction S using Finset.induction_on with
    | empty => simp [Nat.modEq_one]
    | @insert q t hqt ih =>
      rw [prod_insert hqt]
      have hq := hS q (mem_insert_self q t)
      have ht : ∀ p ∈ t, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
      have hcopq : Nat.Coprime (q ^ e q) (∏ p ∈ t, p ^ e p) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p hp
        exact ((Nat.coprime_primes hq (ht p hp)).mpr (fun he => hqt (he ▸ hp))).pow _ _
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcopq).mp
        ⟨h q (mem_insert_self q t), ih ht (fun p hp => h p (mem_insert_of_mem hp))⟩

theorem modEq_sPart_iff {S : Finset ℕ} {v a b : ℕ} :
    a ≡ b [MOD sPart S v] ↔ ∀ ℓ ∈ S, ℓ.Prime → a ≡ b [MOD ℓ ^ (v.factorization ℓ)] := by
  unfold sPart
  rw [modEq_prod_prime_pow_iff (fun p hp => (mem_filter.mp hp).2)]
  simp only [mem_filter, and_imp]

/-! ### Valuation invariance helpers -/

/-- For an odd integer `z > 1` with `e = v_2(z^2 - 1)`, any `p ≡ z (mod 2^e)` has
`v_2(p^2 - 1) = e`. -/
theorem two_val_sq_sub_one_eq {z p : ℕ} (hz_odd : Odd z) (hz1 : 1 < z)
    (hmod : p ≡ z [MOD 2 ^ ((z ^ 2 - 1).factorization 2)]) :
    (p ^ 2 - 1).factorization 2 = (z ^ 2 - 1).factorization 2 := by
  set e := (z ^ 2 - 1).factorization 2
  have hz2_gt : 1 < z ^ 2 := by nlinarith
  have hz2_pos : 0 < z ^ 2 - 1 := Nat.sub_pos_of_lt hz2_gt
  have h8 : 8 ∣ z ^ 2 - 1 := by
    obtain ⟨m, rfl⟩ := hz_odd
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    refine ⟨t, ?_⟩
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have he3 : 3 ≤ e :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hz2_pos.ne').mp (by simpa using h8)
  have hp_odd : Odd p := by
    have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have hm2 : p % 2 = z % 2 := hmod.of_dvd h2
    rw [Nat.odd_iff, hm2]
    exact Nat.odd_iff.mp hz_odd
  have hsq_mod : p ^ 2 ≡ z ^ 2 [MOD 2 ^ (e + 1)] := by
    rw [Nat.modEq_iff_dvd] at hmod ⊢
    obtain ⟨k, hk⟩ := hmod
    have hdiff : ((z ^ 2 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ) = ((z : ℤ) - p) * ((z : ℤ) + p) := by
      push_cast; ring
    rw [hdiff, hk]
    have hev_sum : (2 : ℤ) ∣ (z : ℤ) + p := by
      obtain ⟨a, ha⟩ := hz_odd
      obtain ⟨b, hb⟩ := hp_odd
      refine ⟨a + b + 1, ?_⟩
      omega
    obtain ⟨c, hc⟩ := hev_sum
    refine ⟨k * c, ?_⟩
    rw [hc, pow_succ]
    push_cast
    ring
  have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by obtain ⟨m, rfl⟩ := hp_odd; omega)
  have hz2_ge : 1 ≤ z ^ 2 := by omega
  have hsub_mod : p ^ 2 - 1 ≡ z ^ 2 - 1 [MOD 2 ^ (e + 1)] := by
    rw [Nat.modEq_iff_dvd] at hsq_mod ⊢
    rw [Int.ofNat_sub hp2_ge, Int.ofNat_sub hz2_ge]
    simpa [sub_sub_sub_cancel_right] using hsq_mod
  have hnot_z : ¬ 2 ^ (e + 1) ∣ z ^ 2 - 1 := by
    intro hd
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hz2_pos.ne').mp hd
    omega
  have hd_z : 2 ^ e ∣ z ^ 2 - 1 := Nat.ordProj_dvd (z ^ 2 - 1) 2
  have hd_p : 2 ^ e ∣ p ^ 2 - 1 :=
    Nat.modEq_zero_iff_dvd.mp ((hsub_mod.of_dvd (pow_dvd_pow 2 (Nat.le_succ e))).trans
      (Nat.modEq_zero_iff_dvd.mpr hd_z))
  have hnot_p : ¬ 2 ^ (e + 1) ∣ p ^ 2 - 1 := fun hd =>
    hnot_z (Nat.modEq_zero_iff_dvd.mp (hsub_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have hp2_ne : p ^ 2 - 1 ≠ 0 := fun h0 => hnot_p (h0 ▸ dvd_zero _)
  have hge : e ≤ (p ^ 2 - 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp2_ne).mp hd_p
  have hlt : ¬ e + 1 ≤ (p ^ 2 - 1).factorization 2 := fun h =>
    hnot_p ((Nat.prime_two.pow_dvd_iff_le_factorization hp2_ne).mpr h)
  omega

/-- For a prime `ℓ` and integer `b > 1` with `v = v_ℓ(b^2 - 1)`,
any `p ≡ b (mod ℓ^(v + 1))` has `v_ℓ(p^2 - 1) = v`. -/
theorem odd_prime_val_sq_sub_one_eq {ℓ b p : ℕ} (hℓ : ℓ.Prime)
    (hb1 : 1 < b) (hmod : p ≡ b [MOD ℓ ^ ((b ^ 2 - 1).factorization ℓ + 1)]) :
    (p ^ 2 - 1).factorization ℓ = (b ^ 2 - 1).factorization ℓ := by
  set v := (b ^ 2 - 1).factorization ℓ
  have hb2_gt : 1 < b ^ 2 := by nlinarith
  have hb2_pos : 0 < b ^ 2 - 1 := Nat.sub_pos_of_lt hb2_gt
  have hd_b : ℓ ^ v ∣ b ^ 2 - 1 := Nat.ordProj_dvd (b ^ 2 - 1) ℓ
  have hnot_b : ¬ ℓ ^ (v + 1) ∣ b ^ 2 - 1 := by
    intro hd
    have := (hℓ.pow_dvd_iff_le_factorization hb2_pos.ne').mp hd
    omega
  have hsq : p ^ 2 ≡ b ^ 2 [MOD ℓ ^ (v + 1)] := hmod.pow 2
  by_cases hp0 : p = 0
  · subst hp0
    have hℓ_dvd_b : ℓ ∣ b :=
      Nat.modEq_zero_iff_dvd.mp (hmod.of_dvd (dvd_pow_self ℓ (Nat.succ_ne_zero v))).symm
    have hℓ_not_b2 : ¬ ℓ ∣ b ^ 2 - 1 := by
      intro hd
      have h1 : ℓ ∣ b ^ 2 - (b ^ 2 - 1) := Nat.dvd_sub (dvd_pow hℓ_dvd_b (by decide)) hd
      rw [show b ^ 2 - (b ^ 2 - 1) = 1 by omega] at h1
      exact hℓ.not_dvd_one h1
    have hv0 : v = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_not_b2
    simp [hv0]
  have hp_pos : 1 ≤ p := by omega
  have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
  have hb2_ge : 1 ≤ b ^ 2 := by omega
  have hsub : p ^ 2 - 1 ≡ b ^ 2 - 1 [MOD ℓ ^ (v + 1)] := by
    rw [Nat.modEq_iff_dvd] at hsq ⊢
    rw [Int.ofNat_sub hp2_ge, Int.ofNat_sub hb2_ge]
    simpa [sub_sub_sub_cancel_right] using hsq
  have hd_p : ℓ ^ v ∣ p ^ 2 - 1 :=
    Nat.modEq_zero_iff_dvd.mp ((hsub.of_dvd (pow_dvd_pow ℓ (Nat.le_succ v))).trans
      (Nat.modEq_zero_iff_dvd.mpr hd_b))
  have hnot_p : ¬ ℓ ^ (v + 1) ∣ p ^ 2 - 1 := fun hd =>
    hnot_b (Nat.modEq_zero_iff_dvd.mp (hsub.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have hp2_ne : p ^ 2 - 1 ≠ 0 := fun h0 => hnot_p (h0 ▸ dvd_zero _)
  have hge : v ≤ (p ^ 2 - 1).factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization hp2_ne).mp hd_p
  have hlt : ¬ v + 1 ≤ (p ^ 2 - 1).factorization ℓ := fun h =>
    hnot_p ((hℓ.pow_dvd_iff_le_factorization hp2_ne).mpr h)
  omega

theorem mNu_factorization_odd {ν p ℓ : ℕ} (hν : ν = 1 ∨ ν = 2) (hℓ : ℓ ≠ 2) (hp : Odd p) :
    (mNu ν p).factorization ℓ = (p ^ 2 - 1).factorization ℓ := by
  rcases hν with rfl | rfl
  · simp [mNu]
  · unfold mNu
    by_cases hp1 : p = 1
    · subst hp1; simp
    · have h2 : 2 ∣ p ^ 2 - 1 := by
        obtain ⟨k, rfl⟩ := hp; refine ⟨2 * k ^ 2 + 2 * k, ?_⟩; ring_nf; omega
      have hne : p ^ 2 - 1 ≠ 0 := by
        have hgt : 1 < p ^ 2 := by
          obtain ⟨k, rfl⟩ := hp
          have hk : 1 ≤ k := by omega
          nlinarith
        omega
      have hq : (p ^ 2 - 1) / 2 ≠ 0 := fun h0 => by
        have := Nat.mul_div_cancel' h2; rw [h0, mul_zero] at this; exact hne this.symm
      have hfac := congrArg (fun x => x.factorization ℓ) (Nat.mul_div_cancel' h2)
      rw [Nat.factorization_mul (by decide) hq, Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hℓ, zero_add] at hfac
      exact hfac

theorem mNu_factorization_le_sq_sub_one {ν p ℓ : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hp : p.Prime) (hℓ : ℓ ≠ 2) :
    (mNu ν p).factorization ℓ ≤ (p ^ 2 - 1).factorization ℓ := by
  rcases hν with rfl | rfl
  · simp [mNu]
  · by_cases hp2 : p = 2
    · subst hp2; simp [mNu]
    · rw [mNu_factorization_odd (Or.inr rfl) hℓ (hp.odd_of_ne_two hp2)]

theorem mNu_factorization_two {ν p : ℕ} (hν : ν = 1 ∨ ν = 2) (hp : Odd p) (hp1 : 1 < p) :
    (mNu ν p).factorization 2 = (p ^ 2 - 1).factorization 2 - (ν - 1) := by
  rcases hν with rfl | rfl
  · simp [mNu]
  · unfold mNu
    have h2 : 2 ∣ p ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ := hp; refine ⟨2 * k ^ 2 + 2 * k, ?_⟩; ring_nf; omega
    have hgt : 1 < p ^ 2 := by nlinarith
    have hne : p ^ 2 - 1 ≠ 0 := by omega
    have hq : (p ^ 2 - 1) / 2 ≠ 0 := fun h0 => by
      have := Nat.mul_div_cancel' h2; rw [h0, mul_zero] at this; exact hne this.symm
    have hfac := congrArg (fun x => x.factorization 2) (Nat.mul_div_cancel' h2)
    rw [Nat.factorization_mul (by decide) hq, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same] at hfac
    omega

/-! ### Algebraic data of Proposition 2.2 and CRT assembly -/

/-- The algebraic local prescription of Proposition 2.2. -/
structure LocalPrescription (ν k : ℕ) where
  d : ℕ
  B : ℕ
  H : ℕ
  S : Finset ℕ
  Ω : Finset ℕ
  g : ℕ
  U : ℕ → ℕ
  c₀ : ℕ → ℕ
  a₁ : ℕ → ℕ
  a₂ : ℕ → ℕ
  d_sf : Squarefree d
  d_cop6 : Nat.Coprime d 6
  B_pos : 0 < B
  H_pos : 0 < H
  B_dvd_H : B ∣ H
  S_eq_B : S = B.primeFactors
  S_eq_H : S = H.primeFactors
  two_mem : 2 ∈ S
  three_mem : 3 ∈ S
  five_mem : 5 ∈ S
  d_sub_S : d.primeFactors ⊆ S
  d_mNu_dvd_H : ∀ p ∈ d.primeFactors, mNu ν p ∣ H
  Ω_nonempty : Ω.Nonempty
  Ω_lt_B : ∀ b ∈ Ω, b < B
  Ω_coprime : ∀ b ∈ Ω, Nat.Coprime b B
  g_pos : 0 < g
  g_dvd_B : g ∣ B
  g_const : ∀ b ∈ Ω, Nat.gcd (b + B - 1) B = g
  rad_D_eq : (B / g).primeFactors = B.primeFactors
  cartesian_local :
    let D := B / g
    ∃ (d_loc r_loc : ℕ → ℕ) (excl : ℕ → Finset ℕ),
      (∀ ℓ ∈ D.primeFactors, d_loc ℓ ∣ ℓ ^ (D.factorization ℓ) ∧ (excl ℓ).card ≤ 2) ∧
      ∀ b < B, b ∈ Ω ↔
        Nat.gcd (b + B - 1) B = g ∧
        ∀ ℓ ∈ D.primeFactors,
          let q := ℓ ^ (D.factorization ℓ)
          let u := ((b + B - 1) / g) % q
          Nat.Coprime u ℓ ∧ u ≡ r_loc ℓ [MOD d_loc ℓ] ∧ u ∉ excl ℓ
  U_coprime : ∀ b ∈ Ω, Nat.Coprime (U b) H
  c₀_coprime : ∀ b ∈ Ω, Nat.Coprime (c₀ b) H
  a₁_coprime : ∀ b ∈ Ω, Nat.Coprime (a₁ b) B
  a₂_coprime : ∀ b ∈ Ω, Nat.Coprime (a₂ b) B
  k_large : d.primeFactors.card + 3 ≤ k
  /-- Equation (2.4). -/
  seed : ∀ b ∈ Ω, ∀ p ∈ d.primeFactors, d * U b ≡ p [MOD mNu ν p]
  /-- Equation (2.5). -/
  smallproduct : ∀ b ∈ Ω,
    U b ≡ c₀ b * a₁ b * a₂ b * b ^ (k - d.primeFactors.card - 3) [MOD B]
  /-- Equation (2.6). -/
  permit : ∀ b ∈ Ω, ∀ p : ℕ, p.Prime →
    (p ≡ b [MOD B] ∨ p ≡ a₁ b [MOD B] ∨ p ≡ a₂ b [MOD B] ∨ p ≡ c₀ b [MOD H]) →
    sPart S (mNu ν p) ∣ H ∧ d * U b ≡ p [MOD sPart S (mNu ν p)]

/-- Prime-by-prime local data at every prime `ℓ ∈ S`, ready for CRT assembly into
`LocalPrescription`. -/
structure PrimeByPrimeData (ν k : ℕ) where
  d : ℕ
  S : Finset ℕ
  eB : ℕ → ℕ
  eH : ℕ → ℕ
  L : ℕ → Finset ℕ
  gLoc : ℕ → ℕ
  dLoc : ℕ → ℕ
  rLoc : ℕ → ℕ
  exclLoc : ℕ → Finset ℕ
  ULoc : ℕ → ℕ → ℕ
  c₀Loc : ℕ → ℕ → ℕ
  a₁Loc : ℕ → ℕ → ℕ
  a₂Loc : ℕ → ℕ → ℕ
  d_sf : Squarefree d
  d_cop6 : Nat.Coprime d 6
  S_prime : ∀ ℓ ∈ S, ℓ.Prime
  two_mem : 2 ∈ S
  three_mem : 3 ∈ S
  five_mem : 5 ∈ S
  d_sub_S : d.primeFactors ⊆ S
  d_mNu_dvd : ∀ p ∈ d.primeFactors, mNu ν p ∣ ∏ ℓ ∈ S, ℓ ^ (eH ℓ)
  eB_pos : ∀ ℓ ∈ S, 1 ≤ eB ℓ
  eB_le_eH : ∀ ℓ ∈ S, eB ℓ ≤ eH ℓ
  L_nonempty : ∀ ℓ ∈ S, (L ℓ).Nonempty
  L_lt : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, b < ℓ ^ (eB ℓ)
  L_coprime : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, Nat.Coprime b ℓ
  gLoc_pos : ∀ ℓ ∈ S, 0 < gLoc ℓ
  gLoc_dvd : ∀ ℓ ∈ S, gLoc ℓ ∣ ℓ ^ (eB ℓ)
  qLoc_dvd : ∀ ℓ ∈ S, ℓ ∣ ℓ ^ (eB ℓ) / gLoc ℓ
  local_cart_spec : ∀ ℓ ∈ S,
    dLoc ℓ ∣ ℓ ^ (eB ℓ) / gLoc ℓ ∧ (exclLoc ℓ).card ≤ 2
  local_cart_iff : ∀ ℓ ∈ S, ∀ b < ℓ ^ (eB ℓ), b ∈ L ℓ ↔
    let q := ℓ ^ (eB ℓ) / gLoc ℓ
    Nat.gcd (b + ℓ ^ (eB ℓ) - 1) (ℓ ^ (eB ℓ)) = gLoc ℓ ∧
    let u := ((b + ℓ ^ (eB ℓ) - 1) / gLoc ℓ) % q
    Nat.Coprime u ℓ ∧ u ≡ rLoc ℓ [MOD dLoc ℓ] ∧ u ∉ exclLoc ℓ
  ULoc_coprime : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, Nat.Coprime (ULoc ℓ b) ℓ
  c₀Loc_coprime : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, Nat.Coprime (c₀Loc ℓ b) ℓ
  a₁Loc_coprime : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, Nat.Coprime (a₁Loc ℓ b) ℓ
  a₂Loc_coprime : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, Nat.Coprime (a₂Loc ℓ b) ℓ
  k_large : d.primeFactors.card + 3 ≤ k
  seed_loc : ∀ p ∈ d.primeFactors, ∀ ℓ ∈ S, ∀ b ∈ L ℓ,
    d * ULoc ℓ b ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]
  smallproduct_loc : ∀ ℓ ∈ S, ∀ b ∈ L ℓ,
    ULoc ℓ b ≡ c₀Loc ℓ b * a₁Loc ℓ b * a₂Loc ℓ b * b ^ (k - d.primeFactors.card - 3)
      [MOD ℓ ^ (eB ℓ)]
  permit_loc : ∀ ℓ ∈ S, ∀ b ∈ L ℓ, ∀ p : ℕ, p.Prime →
    (p ≡ b [MOD ℓ ^ (eB ℓ)] ∨ p ≡ a₁Loc ℓ b [MOD ℓ ^ (eB ℓ)] ∨
      p ≡ a₂Loc ℓ b [MOD ℓ ^ (eB ℓ)] ∨ p ≡ c₀Loc ℓ b [MOD ℓ ^ (eH ℓ)]) →
    (mNu ν p).factorization ℓ ≤ eH ℓ ∧
    d * ULoc ℓ b ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]

lemma primeFactors_prod_prime_pow {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {e : ℕ → ℕ} (he : ∀ ℓ ∈ S, 1 ≤ e ℓ) :
    (∏ ℓ ∈ S, ℓ ^ (e ℓ)).primeFactors = S := by
  ext ℓ
  rw [Nat.mem_primeFactors]
  have hpos : 0 < ∏ q ∈ S, q ^ (e q) := prod_pos fun q hq => pow_pos (hS q hq).pos _
  constructor
  · rintro ⟨hℓ, hdvd, _⟩
    obtain ⟨q, hq, hq_dvd⟩ := hℓ.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have hq_dvd' := hℓ.dvd_of_dvd_pow hq_dvd
    have heq := (Nat.prime_dvd_prime_iff_eq hℓ (hS q hq)).mp hq_dvd'
    exact heq ▸ hq
  · intro hℓ
    refine ⟨hS ℓ hℓ, ?_, hpos.ne'⟩
    exact (dvd_pow_self ℓ (by have := he ℓ hℓ; omega)).trans
      (dvd_prod_of_mem (fun q => q ^ e q) hℓ)

lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {e : ℕ → ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ S) :
    (∏ q ∈ S, q ^ (e q)).factorization ℓ = e ℓ := by
  classical
  rw [Nat.factorization_prod (fun q hq => (pow_pos (hS q hq).pos _).ne'),
    Finsupp.finsetSum_apply, Finset.sum_eq_single ℓ]
  · simp [(hS ℓ hℓ).factorization_pow]
  · intro q hq hne
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (hS q hq).factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · intro h; exact absurd hℓ h

lemma crt_exists_unique {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (e : ℕ → ℕ)
    (f : ℕ → ℕ) :
    ∃ x < ∏ ℓ ∈ S, ℓ ^ (e ℓ), ∀ ℓ ∈ S, x ≡ f ℓ [MOD ℓ ^ (e ℓ)] := by
  classical
  set M := ∏ ℓ ∈ S, ℓ ^ (e ℓ)
  have hMpos : 0 < M := prod_pos fun ℓ hℓ => pow_pos (hS ℓ hℓ).pos _
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hprod : M = ∏ ℓ : S, (ℓ : ℕ) ^ (e ℓ) :=
    (Finset.prod_coe_sort S (fun ℓ => ℓ ^ (e ℓ))).symm
  have hcop : Pairwise (fun p q : S => Nat.Coprime ((p : ℕ) ^ (e p)) ((q : ℕ) ^ (e q))) := by
    intro p q hpq
    exact ((Nat.coprime_primes (hS p p.2) (hS q q.2)).mpr (fun h => hpq (Subtype.ext h))).pow _ _
  let Φ : ZMod M ≃+* (Π ℓ : S, ZMod ((ℓ : ℕ) ^ (e ℓ))) :=
    (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi (fun ℓ : S => (ℓ : ℕ) ^ (e ℓ)) hcop)
  let xZ : ZMod M := Φ.symm (fun ℓ => (f ℓ : ZMod ((ℓ : ℕ) ^ (e ℓ))))
  refine ⟨xZ.val, ZMod.val_lt xZ, fun ℓ hℓ => ?_⟩
  have hcast : ((xZ.val : ℕ) : ZMod ((ℓ : ℕ) ^ (e ℓ))) = (f ℓ : ZMod ((ℓ : ℕ) ^ (e ℓ))) := by
    have h1 : Φ xZ ⟨ℓ, hℓ⟩ = (f ℓ : ZMod ((ℓ : ℕ) ^ (e ℓ))) := by simp [xZ]
    have h2 : Φ xZ ⟨ℓ, hℓ⟩ = ((xZ.val : ℕ) : ZMod ((ℓ : ℕ) ^ (e ℓ))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val xZ]
      exact congrFun (map_natCast Φ xZ.val) ⟨ℓ, hℓ⟩
    exact h2.symm.trans h1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

lemma coprime_of_modEq {x y ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : x ≡ y [MOD ℓ]) :
    Nat.Coprime x ℓ ↔ Nat.Coprime y ℓ := by
  rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd, Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
  exact not_congr (hmod.dvd_iff (dvd_refl ℓ))

private lemma gcd_prod_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b))) (x : ℕ) :
    Nat.gcd x (∏ ℓ ∈ S, f ℓ) = ∏ ℓ ∈ S, Nat.gcd x (f ℓ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has]
    have hcs : (s : Set ℕ).Pairwise (fun u v => Nat.Coprime (f u) (f v)) :=
      hcop.mono (subset_insert a s)
    have hca : Nat.Coprime (f a) (∏ ℓ ∈ s, f ℓ) :=
      Nat.coprime_prod_right_iff.mpr fun ℓ hℓ =>
        hcop (mem_insert_self a s) (mem_insert_of_mem hℓ) (fun h => has (h ▸ hℓ))
    rw [Nat.Coprime.gcd_mul x hca, ih hcs]

private lemma prod_div_prod {S : Finset ℕ} {a b : ℕ → ℕ}
    (hb : ∀ ℓ ∈ S, 0 < b ℓ) (hd : ∀ ℓ ∈ S, b ℓ ∣ a ℓ) :
    (∏ ℓ ∈ S, a ℓ) / (∏ ℓ ∈ S, b ℓ) = ∏ ℓ ∈ S, (a ℓ / b ℓ) := by
  have hb_pos : 0 < ∏ ℓ ∈ S, b ℓ := prod_pos hb
  apply Nat.eq_of_mul_eq_mul_right hb_pos
  rw [Nat.div_mul_cancel (Finset.prod_dvd_prod_of_dvd b a hd), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ℓ hℓ => (Nat.div_mul_cancel (hd ℓ hℓ)).symm

private lemma modEq_add_sub_one {b B Q : ℕ} (hQ : 0 < Q) (hQB : Q ∣ B) (hB : 0 < B) :
    b + B - 1 ≡ b % Q + Q - 1 [MOD Q] := by
  obtain ⟨k, rfl⟩ := hQB
  apply Nat.ModEq.add_right_cancel' 1
  have h1 : b + Q * k - 1 + 1 = Q * (b / Q + k) + b % Q := by
    have := Nat.div_add_mod b Q; rw [mul_add]; omega
  have h2 : b % Q + Q - 1 + 1 = Q * 1 + b % Q := by omega
  change (b + Q * k - 1 + 1) % Q = (b % Q + Q - 1 + 1) % Q
  rw [h1, h2, Nat.mul_add_mod, Nat.mul_add_mod]

/-- Assemble prime-by-prime local data into a global `LocalPrescription`,
preserving exact cardinality `|Ω| = ∏_{ℓ ∈ S} |L ℓ|` and `B = ∏ ℓ^(eB ℓ)`, `H = ∏ ℓ^(eH ℓ)`. -/
noncomputable def crt_assemble {ν k : ℕ} (P : PrimeByPrimeData ν k) :
    { lp : LocalPrescription ν k //
      lp.d = P.d ∧
      lp.S = P.S ∧
      lp.B = ∏ ℓ ∈ P.S, ℓ ^ (P.eB ℓ) ∧
      lp.H = ∏ ℓ ∈ P.S, ℓ ^ (P.eH ℓ) ∧
      lp.Ω.card = ∏ ℓ ∈ P.S, (P.L ℓ).card ∧
      (∀ b ∈ lp.Ω, ∀ ℓ ∈ P.S, b % ℓ ^ (P.eB ℓ) ∈ P.L ℓ) ∧
      (∀ b ∈ lp.Ω, ∀ ℓ ∈ P.S, lp.U b ≡ P.ULoc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eH ℓ)]) ∧
      (∀ b ∈ lp.Ω, ∀ ℓ ∈ P.S, lp.c₀ b ≡ P.c₀Loc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eH ℓ)]) ∧
      (∀ b ∈ lp.Ω, ∀ ℓ ∈ P.S, lp.a₁ b ≡ P.a₁Loc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eB ℓ)]) ∧
      (∀ b ∈ lp.Ω, ∀ ℓ ∈ P.S, lp.a₂ b ≡ P.a₂Loc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eB ℓ)]) } := by
  classical
  set B := ∏ ℓ ∈ P.S, ℓ ^ (P.eB ℓ) with hB_def
  set H := ∏ ℓ ∈ P.S, ℓ ^ (P.eH ℓ) with hH_def
  set g := ∏ ℓ ∈ P.S, P.gLoc ℓ with hg_def
  have hB_pos : 0 < B := prod_pos fun ℓ hℓ => pow_pos (P.S_prime ℓ hℓ).pos _
  have hH_pos : 0 < H := prod_pos fun ℓ hℓ => pow_pos (P.S_prime ℓ hℓ).pos _
  have hg_pos : 0 < g := prod_pos fun ℓ hℓ => P.gLoc_pos ℓ hℓ
  have hB_dvd_H : B ∣ H :=
    Finset.prod_dvd_prod_of_dvd _ _ fun ℓ hℓ => pow_dvd_pow ℓ (P.eB_le_eH ℓ hℓ)
  have hg_dvd_B : g ∣ B :=
    Finset.prod_dvd_prod_of_dvd _ _ fun ℓ hℓ => P.gLoc_dvd ℓ hℓ
  have hS_B : P.S = B.primeFactors := (primeFactors_prod_prime_pow P.S_prime P.eB_pos).symm
  have hS_H : P.S = H.primeFactors :=
    (primeFactors_prod_prime_pow P.S_prime (fun ℓ hℓ => (P.eB_pos ℓ hℓ).trans (P.eB_le_eH ℓ hℓ))).symm
  have hcopS : (P.S : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ (P.eB p)) (q ^ (P.eB q))) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (P.S_prime p hp) (P.S_prime q hq)).mpr hne).pow _ _
  haveI : NeZero B := ⟨hB_pos.ne'⟩
  have hprodB : B = ∏ ℓ : P.S, (ℓ : ℕ) ^ (P.eB ℓ) :=
    (Finset.prod_coe_sort P.S (fun ℓ => ℓ ^ (P.eB ℓ))).symm
  have hcopB : Pairwise (fun p q : P.S => Nat.Coprime ((p : ℕ) ^ (P.eB p)) ((q : ℕ) ^ (P.eB q))) := by
    intro p q hpq
    exact hcopS p.2 q.2 (fun h => hpq (Subtype.ext h))
  let Φ : ZMod B ≃+* (Π ℓ : P.S, ZMod ((ℓ : ℕ) ^ (P.eB ℓ))) :=
    (ZMod.ringEquivCongr hprodB).trans
      (ZMod.prodEquivPi (fun ℓ : P.S => (ℓ : ℕ) ^ (P.eB ℓ)) hcopB)
  let tupleSet : Finset (Π ℓ : P.S, ℕ) := Fintype.piFinset (fun ℓ : P.S => P.L ℓ)
  let liftTuple : (Π ℓ : P.S, ℕ) → ℕ :=
    fun f => (Φ.symm (fun ℓ => (f ℓ : ZMod ((ℓ : ℕ) ^ (P.eB ℓ))))).val
  let Ω : Finset ℕ := tupleSet.image liftTuple
  have hlift_mod : ∀ (f : Π ℓ : P.S, ℕ) (ℓ : P.S),
      liftTuple f % (ℓ : ℕ) ^ (P.eB ℓ) = f ℓ % (ℓ : ℕ) ^ (P.eB ℓ) := by
    intro f ℓ
    have h1 : Φ (Φ.symm (fun q => (f q : ZMod ((q : ℕ) ^ (P.eB q))))) ℓ =
        (f ℓ : ZMod ((ℓ : ℕ) ^ (P.eB ℓ))) := by simp
    have h2 : Φ (Φ.symm (fun q => (f q : ZMod ((q : ℕ) ^ (P.eB q))))) ℓ =
        ((liftTuple f : ℕ) : ZMod ((ℓ : ℕ) ^ (P.eB ℓ))) := by
      dsimp only [liftTuple]
      conv_lhs => rw [← ZMod.natCast_zmod_val (Φ.symm _)]
      exact congrFun (map_natCast Φ _) ℓ
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (h2.symm.trans h1)
  have hlift_inj : Set.InjOn liftTuple (tupleSet : Set (Π ℓ : P.S, ℕ)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    ext ℓ
    have h1 := P.L_lt ℓ ℓ.2 (f₁ ℓ) (Fintype.mem_piFinset.mp hf₁ ℓ)
    have h2 := P.L_lt ℓ ℓ.2 (f₂ ℓ) (Fintype.mem_piFinset.mp hf₂ ℓ)
    have hm1 := hlift_mod f₁ ℓ
    have hm2 := hlift_mod f₂ ℓ
    rw [heq, Nat.mod_eq_of_lt h1] at hm1
    rw [Nat.mod_eq_of_lt h2] at hm2
    exact hm1.symm.trans hm2
  have hΩ_card : Ω.card = ∏ ℓ ∈ P.S, (P.L ℓ).card := by
    rw [Finset.card_image_of_injOn hlift_inj, Fintype.card_piFinset,
      Finset.prod_coe_sort P.S (fun ℓ => (P.L ℓ).card)]
  have hΩ_mem : ∀ b < B, b ∈ Ω ↔ ∀ ℓ ∈ P.S, b % ℓ ^ (P.eB ℓ) ∈ P.L ℓ := by
    intro b hb
    constructor
    · intro hbΩ ℓ hℓ
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hbΩ
      have hfℓ := Fintype.mem_piFinset.mp hf ⟨ℓ, hℓ⟩
      rw [hlift_mod f ⟨ℓ, hℓ⟩, Nat.mod_eq_of_lt (P.L_lt ℓ hℓ _ hfℓ)]
      exact hfℓ
    · intro hall
      refine mem_image.mpr ⟨fun ℓ => b % (ℓ : ℕ) ^ (P.eB ℓ),
        Fintype.mem_piFinset.mpr (fun ℓ => hall ℓ ℓ.2), ?_⟩
      have hmodB : liftTuple (fun ℓ => b % (ℓ : ℕ) ^ (P.eB ℓ)) ≡ b [MOD B] := by
        rw [hB_def, modEq_prod_prime_pow_iff P.S_prime]
        intro ℓ hℓ
        change liftTuple (fun q => b % (q : ℕ) ^ (P.eB q)) % ℓ ^ (P.eB ℓ) = b % ℓ ^ (P.eB ℓ)
        rw [hlift_mod _ ⟨ℓ, hℓ⟩, Nat.mod_mod]
      have hlt1 : liftTuple (fun ℓ => b % (ℓ : ℕ) ^ (P.eB ℓ)) < B := ZMod.val_lt _
      change liftTuple _ % B = b % B at hmodB
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hb] at hmodB
      exact hmodB
  have hΩ_lt : ∀ b ∈ Ω, b < B := by
    intro b hb
    obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    exact ZMod.val_lt _
  have hΩ_nonempty : Ω.Nonempty := card_pos.mp (by
    rw [hΩ_card]; exact prod_pos fun ℓ hℓ => card_pos.mpr (P.L_nonempty ℓ hℓ))
  have hΩ_cop : ∀ b ∈ Ω, Nat.Coprime b B := by
    intro b hb
    rw [hB_def]
    apply Nat.coprime_prod_right_iff.mpr
    intro ℓ hℓ
    have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
    have hmod : b % ℓ ^ (P.eB ℓ) ≡ b [MOD ℓ] :=
      (Nat.mod_modEq b _).of_dvd (dvd_pow_self ℓ (by have := P.eB_pos ℓ hℓ; omega))
    exact ((coprime_of_modEq (P.S_prime ℓ hℓ) hmod).mp (P.L_coprime ℓ hℓ _ hmem)).pow_right _
  -- Structure of D = B / g
  have hD_eq : B / g = ∏ ℓ ∈ P.S, (ℓ ^ (P.eB ℓ) / P.gLoc ℓ) :=
    prod_div_prod P.gLoc_pos P.gLoc_dvd
  have hq_pow : ∀ ℓ ∈ P.S, ℓ ^ (P.eB ℓ) / P.gLoc ℓ = ℓ ^ ((B / g).factorization ℓ) ∧
      1 ≤ (B / g).factorization ℓ := by
    intro ℓ hℓ
    obtain ⟨t, ht⟩ := (Nat.dvd_prime_pow (P.S_prime ℓ hℓ)).mp (P.gLoc_dvd ℓ hℓ)
    have hq_eq : ℓ ^ (P.eB ℓ) / P.gLoc ℓ = ℓ ^ (P.eB ℓ - t) := by
      rw [ht.2, Nat.pow_div ht.1 (P.S_prime ℓ hℓ).pos]
    have hpos_exp : 1 ≤ P.eB ℓ - t := by
      by_contra! h0
      have h0' : P.eB ℓ - t = 0 := by omega
      have hd := P.qLoc_dvd ℓ hℓ
      rw [hq_eq, h0', pow_zero] at hd
      exact (P.S_prime ℓ hℓ).not_dvd_one hd
    have hD_prod : B / g = ∏ r ∈ P.S, r ^ (P.eB r - (P.gLoc r).factorization r) := by
      rw [hD_eq]
      apply Finset.prod_congr rfl
      intro r hr
      obtain ⟨s, hs, hgs⟩ := (Nat.dvd_prime_pow (P.S_prime r hr)).mp (P.gLoc_dvd r hr)
      rw [hgs, (P.S_prime r hr).factorization_pow, Finsupp.single_eq_same,
        Nat.pow_div hs (P.S_prime r hr).pos]
    have hfac : (B / g).factorization ℓ = P.eB ℓ - t := by
      rw [hD_prod, factorization_prod_prime_pow P.S_prime hℓ, ht.2,
        (P.S_prime ℓ hℓ).factorization_pow, Finsupp.single_eq_same]
    exact ⟨hq_eq.trans (by rw [hfac]), hfac ▸ hpos_exp⟩
  have hrad_D : (B / g).primeFactors = B.primeFactors := by
    have hD_prod : B / g = ∏ ℓ ∈ P.S, ℓ ^ ((B / g).factorization ℓ) := by
      conv_lhs => rw [hD_eq]
      exact Finset.prod_congr rfl fun ℓ hℓ => (hq_pow ℓ hℓ).1
    rw [← hS_B, hD_prod, primeFactors_prod_prime_pow P.S_prime (fun ℓ hℓ => (hq_pow ℓ hℓ).2)]
  -- Global gcd helper for any b
  have hgcd_b : ∀ b : ℕ, Nat.gcd (b + B - 1) B =
      ∏ ℓ ∈ P.S, Nat.gcd (b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) (ℓ ^ (P.eB ℓ)) := by
    intro b
    rw [hB_def, gcd_prod_of_pairwise_coprime hcopS]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    have hQpos : 0 < ℓ ^ (P.eB ℓ) := pow_pos (P.S_prime ℓ hℓ).pos _
    have hQB : ℓ ^ (P.eB ℓ) ∣ B := by rw [hB_def]; exact dvd_prod_of_mem _ hℓ
    exact (modEq_add_sub_one hQpos hQB hB_pos).gcd_eq
  have hg_const : ∀ b ∈ Ω, Nat.gcd (b + B - 1) B = g := by
    intro b hb
    rw [hgcd_b b, hg_def]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
    exact ((P.local_cart_iff ℓ hℓ _ (Nat.mod_lt _ (pow_pos (P.S_prime ℓ hℓ).pos _))).mp hmem).1
  -- Cartesian local condition via cofactor inverse g'_ℓ = g / gLoc ℓ
  have hcop_cof : ∀ ℓ ∈ P.S, Nat.Coprime (g / P.gLoc ℓ) (ℓ ^ (P.eB ℓ) / P.gLoc ℓ) := by
    intro ℓ hℓ
    have hcof_eq : g / P.gLoc ℓ = ∏ r ∈ P.S.erase ℓ, P.gLoc r := by
      have hmul : P.gLoc ℓ * ∏ r ∈ P.S.erase ℓ, P.gLoc r = g := by
        rw [hg_def, mul_prod_erase _ _ hℓ]
      rw [← hmul, Nat.mul_div_cancel_left _ (P.gLoc_pos ℓ hℓ)]
    rw [hcof_eq, (hq_pow ℓ hℓ).1]
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have hrS := (mem_erase.mp hr).2
    have hrne := (mem_erase.mp hr).1
    have hcop_r : Nat.Coprime (r ^ (P.eB r)) (ℓ ^ ((B / g).factorization ℓ)) :=
      ((Nat.coprime_primes (P.S_prime r hrS) (P.S_prime ℓ hℓ)).mpr hrne).pow _ _
    exact hcop_r.coprime_dvd_left (P.gLoc_dvd r hrS)
  let invCof (ℓ : ℕ) : ℕ :=
    if hℓ : ℓ ∈ P.S then
      let q := ℓ ^ (P.eB ℓ) / P.gLoc ℓ
      haveI : NeZero q := ⟨by
        dsimp only [q]; rw [(hq_pow ℓ hℓ).1]; exact (pow_pos (P.S_prime ℓ hℓ).pos _).ne'⟩
      (((ZMod.unitOfCoprime (g / P.gLoc ℓ) (hcop_cof ℓ hℓ))⁻¹ : (ZMod q)ˣ) : ZMod q).val
    else 1
  have hinv_mul : ∀ ℓ ∈ P.S,
      (g / P.gLoc ℓ) * invCof ℓ ≡ 1 [MOD ℓ ^ (P.eB ℓ) / P.gLoc ℓ] := by
    intro ℓ hℓ
    set q := ℓ ^ (P.eB ℓ) / P.gLoc ℓ with hq_def
    haveI : NeZero q := ⟨by rw [hq_def, (hq_pow ℓ hℓ).1]; exact (pow_pos (P.S_prime ℓ hℓ).pos _).ne'⟩
    have h1 : invCof ℓ =
        (((ZMod.unitOfCoprime (g / P.gLoc ℓ) (hcop_cof ℓ hℓ))⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
      simp [invCof, hℓ, q]
    rw [h1, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    have h2 : ((g / P.gLoc ℓ : ℕ) : ZMod q) = (ZMod.unitOfCoprime (g / P.gLoc ℓ) (hcop_cof ℓ hℓ) : ZMod q) := by
      rw [ZMod.coe_unitOfCoprime]
    rw [h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let d_loc : ℕ → ℕ := P.dLoc
  let r_loc : ℕ → ℕ := fun ℓ => P.rLoc ℓ * invCof ℓ
  let excl : ℕ → Finset ℕ := fun ℓ =>
    ((P.exclLoc ℓ).filter (· < ℓ ^ (P.eB ℓ) / P.gLoc ℓ)).image
      (fun x => (x * invCof ℓ) % (ℓ ^ (P.eB ℓ) / P.gLoc ℓ))
  have hcart :
      let D := B / g
      ∃ (d_loc r_loc : ℕ → ℕ) (excl : ℕ → Finset ℕ),
        (∀ ℓ ∈ D.primeFactors, d_loc ℓ ∣ ℓ ^ (D.factorization ℓ) ∧ (excl ℓ).card ≤ 2) ∧
        ∀ b < B, b ∈ Ω ↔
          Nat.gcd (b + B - 1) B = g ∧
          ∀ ℓ ∈ D.primeFactors,
            let q := ℓ ^ (D.factorization ℓ)
            let u := ((b + B - 1) / g) % q
            Nat.Coprime u ℓ ∧ u ≡ r_loc ℓ [MOD d_loc ℓ] ∧ u ∉ excl ℓ := by
    refine ⟨d_loc, r_loc, excl, ?_, ?_⟩
    · intro ℓ hℓ
      have hℓS : ℓ ∈ P.S := by rwa [hrad_D, ← hS_B] at hℓ
      rw [← (hq_pow ℓ hℓS).1]
      refine ⟨(P.local_cart_spec ℓ hℓS).1, ?_⟩
      exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
        (P.local_cart_spec ℓ hℓS).2
    · intro b hb
      have hrelate : Nat.gcd (b + B - 1) B = g → ∀ ℓ ∈ P.S,
          let q := ℓ ^ (P.eB ℓ) / P.gLoc ℓ
          let u := ((b + B - 1) / g) % q
          let u_loc := ((b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) / P.gLoc ℓ) % q
          Nat.gcd (b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) (ℓ ^ (P.eB ℓ)) = P.gLoc ℓ ∧
          u ≡ u_loc * invCof ℓ [MOD q] ∧ u_loc ≡ u * (g / P.gLoc ℓ) [MOD q] := by
        intro hg_eq ℓ hℓ
        have hloc_eq : Nat.gcd (b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) (ℓ ^ (P.eB ℓ)) = P.gLoc ℓ := by
          have hdvd_eq : ∀ r ∈ P.S,
              Nat.gcd (b % r ^ (P.eB r) + r ^ (P.eB r) - 1) (r ^ (P.eB r)) ∣ r ^ (P.eB r) :=
            fun r _ => Nat.gcd_dvd_right _ _
          have hfac := congrArg (fun x => x.factorization ℓ) (hg_eq.symm.trans (hgcd_b b))
          have hgl_fac : g.factorization ℓ = (P.gLoc ℓ).factorization ℓ := by
            rw [hg_def, Nat.factorization_prod (fun r hr => (P.gLoc_pos r hr).ne'),
              Finsupp.finsetSum_apply, Finset.sum_eq_single ℓ]
            · intro r hr hne
              obtain ⟨s, _, hgs⟩ := (Nat.dvd_prime_pow (P.S_prime r hr)).mp (P.gLoc_dvd r hr)
              rw [hgs, (P.S_prime r hr).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
            · intro h; exact absurd hℓ h
          have hgcd_pos : ∀ r ∈ P.S,
              0 < Nat.gcd (b % r ^ (P.eB r) + r ^ (P.eB r) - 1) (r ^ (P.eB r)) := fun r hr =>
            Nat.gcd_pos_of_pos_right _ (pow_pos (P.S_prime r hr).pos _)
          have hprod_fac : (∏ r ∈ P.S, Nat.gcd (b % r ^ (P.eB r) + r ^ (P.eB r) - 1) (r ^ (P.eB r))).factorization ℓ =
              (Nat.gcd (b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) (ℓ ^ (P.eB ℓ))).factorization ℓ := by
            rw [Nat.factorization_prod (fun r hr => (hgcd_pos r hr).ne'),
              Finsupp.finsetSum_apply, Finset.sum_eq_single ℓ]
            · intro r hr hne
              obtain ⟨s, _, hgs⟩ := (Nat.dvd_prime_pow (P.S_prime r hr)).mp (hdvd_eq r hr)
              rw [hgs, (P.S_prime r hr).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
            · intro h; exact absurd hℓ h
          rw [hgl_fac, hprod_fac] at hfac
          obtain ⟨s₁, _, hs₁⟩ := (Nat.dvd_prime_pow (P.S_prime ℓ hℓ)).mp (P.gLoc_dvd ℓ hℓ)
          obtain ⟨s₂, _, hs₂⟩ := (Nat.dvd_prime_pow (P.S_prime ℓ hℓ)).mp (hdvd_eq ℓ hℓ)
          rw [hs₁, hs₂, (P.S_prime ℓ hℓ).factorization_pow, (P.S_prime ℓ hℓ).factorization_pow,
            Finsupp.single_eq_same, Finsupp.single_eq_same] at hfac
          rw [hs₁, hs₂, hfac]
        refine ⟨hloc_eq, ?_⟩
        set Q := ℓ ^ (P.eB ℓ)
        set q := Q / P.gLoc ℓ
        have hQpos : 0 < Q := pow_pos (P.S_prime ℓ hℓ).pos _
        have hQB : Q ∣ B := by rw [hB_def]; exact dvd_prod_of_mem _ hℓ
        have hmodQ := modEq_add_sub_one hQpos hQB hB_pos (b := b)
        have hg_dvd_x : g ∣ b + B - 1 := hg_eq ▸ Nat.gcd_dvd_left _ _
        have hgl_dvd_y : P.gLoc ℓ ∣ b % Q + Q - 1 := hloc_eq ▸ Nat.gcd_dvd_left _ _
        have hgl_dvd_g : P.gLoc ℓ ∣ g := by rw [hg_def]; exact dvd_prod_of_mem _ hℓ
        have hmul_mod : P.gLoc ℓ * ((g / P.gLoc ℓ) * ((b + B - 1) / g)) ≡
            P.gLoc ℓ * ((b % Q + Q - 1) / P.gLoc ℓ) [MOD P.gLoc ℓ * q] := by
          rw [← mul_assoc, Nat.mul_div_cancel' hgl_dvd_g, Nat.mul_div_cancel' hg_dvd_x,
            Nat.mul_div_cancel' hgl_dvd_y, Nat.mul_div_cancel' (P.gLoc_dvd ℓ hℓ)]
          exact hmodQ
        have hcancel : (g / P.gLoc ℓ) * ((b + B - 1) / g) ≡ (b % Q + Q - 1) / P.gLoc ℓ [MOD q] :=
          Nat.ModEq.mul_left_cancel' (P.gLoc_pos ℓ hℓ).ne' hmul_mod
        have hcancel' : ((b + B - 1) / g) % q * (g / P.gLoc ℓ) ≡
            ((b % Q + Q - 1) / P.gLoc ℓ) % q [MOD q] := by
          calc ((b + B - 1) / g) % q * (g / P.gLoc ℓ)
              ≡ ((b + B - 1) / g) * (g / P.gLoc ℓ) [MOD q] := (Nat.mod_modEq _ _).mul_right _
            _ = (g / P.gLoc ℓ) * ((b + B - 1) / g) := mul_comm _ _
            _ ≡ (b % Q + Q - 1) / P.gLoc ℓ [MOD q] := hcancel
            _ ≡ ((b % Q + Q - 1) / P.gLoc ℓ) % q [MOD q] := (Nat.mod_modEq _ _).symm
        have hmul_inv : ((b + B - 1) / g) % q ≡
            ((b % Q + Q - 1) / P.gLoc ℓ) % q * invCof ℓ [MOD q] := by
          have h1 := hcancel'.mul_right (invCof ℓ)
          rw [mul_assoc] at h1
          have h2 := ((Nat.ModEq.refl (((b + B - 1) / g) % q)).mul (hinv_mul ℓ hℓ)).symm
          rw [mul_one] at h2
          exact h2.trans h1
        exact ⟨hmul_inv, hcancel'.symm⟩
      constructor
      · intro hbΩ
        refine ⟨hg_const b hbΩ, fun ℓ hℓ => ?_⟩
        have hℓS : ℓ ∈ P.S := by rwa [hrad_D, ← hS_B] at hℓ
        obtain ⟨_, hu_eq, hu_loc_eq⟩ := hrelate (hg_const b hbΩ) ℓ hℓS
        have hmem := (hΩ_mem b hb).mp hbΩ ℓ hℓS
        have hcart_ℓ := (P.local_cart_iff ℓ hℓS _
          (Nat.mod_lt _ (pow_pos (P.S_prime ℓ hℓS).pos _))).mp hmem
        rw [← (hq_pow ℓ hℓS).1]
        set q := ℓ ^ (P.eB ℓ) / P.gLoc ℓ
        set u := ((b + B - 1) / g) % q
        set u_loc := ((b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) / P.gLoc ℓ) % q
        have hinv_cop : Nat.Coprime (invCof ℓ) ℓ := by
          have hm : (g / P.gLoc ℓ) * invCof ℓ ≡ 1 [MOD ℓ] :=
            (hinv_mul ℓ hℓS).of_dvd (P.qLoc_dvd ℓ hℓS)
          have hnd : ¬ ℓ ∣ invCof ℓ := fun hd => by
            have h0 : (g / P.gLoc ℓ) * invCof ℓ ≡ 0 [MOD ℓ] :=
              Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
            exact (P.S_prime ℓ hℓS).not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans h0))
          exact ((P.S_prime ℓ hℓS).coprime_iff_not_dvd.mpr hnd).symm
        refine ⟨?_, ?_, ?_⟩
        · exact (coprime_of_modEq (P.S_prime ℓ hℓS) (hu_eq.of_dvd (P.qLoc_dvd ℓ hℓS))).mpr
            (hcart_ℓ.2.1.mul_left hinv_cop)
        · exact (hu_eq.of_dvd (P.local_cart_spec ℓ hℓS).1).trans (hcart_ℓ.2.2.1.mul_right _)
        · intro hex
          obtain ⟨x, hx, hxeq⟩ := mem_image.mp hex
          obtain ⟨hxE, hxlt⟩ := mem_filter.mp hx
          have hx_mod : u_loc ≡ x [MOD q] := by
            have h1 : x * invCof ℓ ≡ u [MOD q] := by
              dsimp only [u]; rw [← hxeq]; exact (Nat.mod_modEq _ _).symm
            have h2 := (h1.mul_right (g / P.gLoc ℓ)).trans hu_loc_eq.symm
            have h3 : x * invCof ℓ * (g / P.gLoc ℓ) ≡ x * 1 [MOD q] := by
              rw [mul_assoc, mul_comm (invCof ℓ)]
              exact (Nat.ModEq.refl x).mul (hinv_mul ℓ hℓS)
            rw [mul_one] at h3
            exact h2.symm.trans h3
          have hq_pos : 0 < q := by dsimp only [q]; rw [(hq_pow ℓ hℓS).1]; exact pow_pos (P.S_prime ℓ hℓS).pos _
          have hu_lt : u_loc < q := Nat.mod_lt _ hq_pos
          change u_loc % q = x % q at hx_mod
          rw [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hxlt] at hx_mod
          rw [← hx_mod] at hxE
          exact hcart_ℓ.2.2.2 hxE
      · rintro ⟨hg_eq, hall⟩
        rw [hΩ_mem b hb]
        intro ℓ hℓS
        have hℓD : ℓ ∈ (B / g).primeFactors := by rwa [hrad_D, ← hS_B]
        have hℓ_spec := hall ℓ hℓD
        rw [← (hq_pow ℓ hℓS).1] at hℓ_spec
        obtain ⟨hloc_gcd, hu_eq, hu_loc_eq⟩ := hrelate hg_eq ℓ hℓS
        rw [P.local_cart_iff ℓ hℓS _ (Nat.mod_lt _ (pow_pos (P.S_prime ℓ hℓS).pos _))]
        set q := ℓ ^ (P.eB ℓ) / P.gLoc ℓ
        set u := ((b + B - 1) / g) % q
        set u_loc := ((b % ℓ ^ (P.eB ℓ) + ℓ ^ (P.eB ℓ) - 1) / P.gLoc ℓ) % q
        have hcof_cop : Nat.Coprime (g / P.gLoc ℓ) ℓ :=
          (hcop_cof ℓ hℓS).coprime_dvd_right (P.qLoc_dvd ℓ hℓS)
        refine ⟨hloc_gcd, ?_, ?_, ?_⟩
        · exact (coprime_of_modEq (P.S_prime ℓ hℓS) (hu_loc_eq.of_dvd (P.qLoc_dvd ℓ hℓS))).mpr
            (hℓ_spec.1.mul_left hcof_cop)
        · have h1 := (hu_loc_eq.of_dvd (P.local_cart_spec ℓ hℓS).1).trans
            (hℓ_spec.2.1.mul_right (g / P.gLoc ℓ))
          have h2 : P.rLoc ℓ * invCof ℓ * (g / P.gLoc ℓ) ≡ P.rLoc ℓ * 1 [MOD P.dLoc ℓ] := by
            rw [mul_assoc, mul_comm (invCof ℓ)]
            exact (Nat.ModEq.refl _).mul ((hinv_mul ℓ hℓS).of_dvd (P.local_cart_spec ℓ hℓS).1)
          rw [mul_one] at h2
          exact h1.trans h2
        · intro hex
          apply hℓ_spec.2.2
          have hq_pos : 0 < q := by dsimp only [q]; rw [(hq_pow ℓ hℓS).1]; exact pow_pos (P.S_prime ℓ hℓS).pos _
          have hu_lt : u_loc < q := Nat.mod_lt _ hq_pos
          refine mem_image.mpr ⟨u_loc, mem_filter.mpr ⟨hex, hu_lt⟩, ?_⟩
          change (u_loc * invCof ℓ) % q = u
          have hu_lt' : u < q := Nat.mod_lt _ hq_pos
          have hm : (u_loc * invCof ℓ) % q = u % q := hu_eq.symm
          rwa [Nat.mod_eq_of_lt hu_lt'] at hm
  -- Lift U, c₀, a₁, a₂ by CRT
  let Ufun (b : ℕ) : ℕ :=
    (crt_exists_unique P.S_prime P.eH (fun ℓ => P.ULoc ℓ (b % ℓ ^ (P.eB ℓ)))).choose
  have hU_mod : ∀ b (ℓ : ℕ), ℓ ∈ P.S →
      Ufun b ≡ P.ULoc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eH ℓ)] :=
    fun b => (crt_exists_unique P.S_prime P.eH (fun ℓ => P.ULoc ℓ (b % ℓ ^ (P.eB ℓ)))).choose_spec.2
  let c₀fun (b : ℕ) : ℕ :=
    (crt_exists_unique P.S_prime P.eH (fun ℓ => P.c₀Loc ℓ (b % ℓ ^ (P.eB ℓ)))).choose
  have hc₀_mod : ∀ b (ℓ : ℕ), ℓ ∈ P.S →
      c₀fun b ≡ P.c₀Loc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eH ℓ)] :=
    fun b => (crt_exists_unique P.S_prime P.eH (fun ℓ => P.c₀Loc ℓ (b % ℓ ^ (P.eB ℓ)))).choose_spec.2
  let a₁fun (b : ℕ) : ℕ :=
    (crt_exists_unique P.S_prime P.eB (fun ℓ => P.a₁Loc ℓ (b % ℓ ^ (P.eB ℓ)))).choose
  have ha₁_mod : ∀ b (ℓ : ℕ), ℓ ∈ P.S →
      a₁fun b ≡ P.a₁Loc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eB ℓ)] :=
    fun b => (crt_exists_unique P.S_prime P.eB (fun ℓ => P.a₁Loc ℓ (b % ℓ ^ (P.eB ℓ)))).choose_spec.2
  let a₂fun (b : ℕ) : ℕ :=
    (crt_exists_unique P.S_prime P.eB (fun ℓ => P.a₂Loc ℓ (b % ℓ ^ (P.eB ℓ)))).choose
  have ha₂_mod : ∀ b (ℓ : ℕ), ℓ ∈ P.S →
      a₂fun b ≡ P.a₂Loc ℓ (b % ℓ ^ (P.eB ℓ)) [MOD ℓ ^ (P.eB ℓ)] :=
    fun b => (crt_exists_unique P.S_prime P.eB (fun ℓ => P.a₂Loc ℓ (b % ℓ ^ (P.eB ℓ)))).choose_spec.2
  refine ⟨{
    d := P.d
    B := B
    H := H
    S := P.S
    Ω := Ω
    g := g
    U := Ufun
    c₀ := c₀fun
    a₁ := a₁fun
    a₂ := a₂fun
    d_sf := P.d_sf
    d_cop6 := P.d_cop6
    B_pos := hB_pos
    H_pos := hH_pos
    B_dvd_H := hB_dvd_H
    S_eq_B := hS_B
    S_eq_H := hS_H
    two_mem := P.two_mem
    three_mem := P.three_mem
    five_mem := P.five_mem
    d_sub_S := P.d_sub_S
    d_mNu_dvd_H := P.d_mNu_dvd
    Ω_nonempty := hΩ_nonempty
    Ω_lt_B := hΩ_lt
    Ω_coprime := hΩ_cop
    g_pos := hg_pos
    g_dvd_B := hg_dvd_B
    g_const := hg_const
    rad_D_eq := hrad_D
    cartesian_local := hcart
    U_coprime := fun b hb => by
      rw [hH_def]
      apply Nat.coprime_prod_right_iff.mpr
      intro ℓ hℓ
      have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
      have h1 := (hU_mod b ℓ hℓ).of_dvd (dvd_pow_self ℓ (by have := P.eB_pos ℓ hℓ; have := P.eB_le_eH ℓ hℓ; omega))
      exact ((coprime_of_modEq (P.S_prime ℓ hℓ) h1).mpr (P.ULoc_coprime ℓ hℓ _ hmem)).pow_right _
    c₀_coprime := fun b hb => by
      rw [hH_def]
      apply Nat.coprime_prod_right_iff.mpr
      intro ℓ hℓ
      have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
      have h1 := (hc₀_mod b ℓ hℓ).of_dvd (dvd_pow_self ℓ (by have := P.eB_pos ℓ hℓ; have := P.eB_le_eH ℓ hℓ; omega))
      exact ((coprime_of_modEq (P.S_prime ℓ hℓ) h1).mpr (P.c₀Loc_coprime ℓ hℓ _ hmem)).pow_right _
    a₁_coprime := fun b hb => by
      rw [hB_def]
      apply Nat.coprime_prod_right_iff.mpr
      intro ℓ hℓ
      have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
      have h1 := (ha₁_mod b ℓ hℓ).of_dvd (dvd_pow_self ℓ (by have := P.eB_pos ℓ hℓ; omega))
      exact ((coprime_of_modEq (P.S_prime ℓ hℓ) h1).mpr (P.a₁Loc_coprime ℓ hℓ _ hmem)).pow_right _
    a₂_coprime := fun b hb => by
      rw [hB_def]
      apply Nat.coprime_prod_right_iff.mpr
      intro ℓ hℓ
      have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
      have h1 := (ha₂_mod b ℓ hℓ).of_dvd (dvd_pow_self ℓ (by have := P.eB_pos ℓ hℓ; omega))
      exact ((coprime_of_modEq (P.S_prime ℓ hℓ) h1).mpr (P.a₂Loc_coprime ℓ hℓ _ hmem)).pow_right _
    k_large := P.k_large
    seed := fun b hb p hp => by
      have hm_dvd := P.d_mNu_dvd p hp
      have hm_ne : mNu ν p ≠ 0 := fun h0 => by
        -- Wait: if mNu ν p = 0 then 0 ∣ H, impossible since H > 0
        rw [h0] at hm_dvd
        exact hH_pos.ne' (zero_dvd_iff.mp hm_dvd)
      have hm_eq : mNu ν p = sPart P.S (mNu ν p) := by
        apply Nat.eq_of_factorization_eq hm_ne (sPart_pos P.S _).ne'
        intro ℓ
        by_cases hℓ : ℓ ∈ P.S
        · exact (sPart_factorization_eq hℓ (P.S_prime ℓ hℓ)).symm
        · rw [sPart_factorization_eq_zero hℓ]
          have hle := (Nat.factorization_le_iff_dvd hm_ne hH_pos.ne').mpr hm_dvd ℓ
          have hH0 : H.factorization ℓ = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            by_cases hpr : ℓ.Prime
            · right; left; intro hd
              exact hℓ (hS_H ▸ Nat.mem_primeFactors.mpr ⟨hpr, hd, hH_pos.ne'⟩)
            · left; exact hpr
          omega
      rw [hm_eq, modEq_sPart_iff]
      intro ℓ hℓ _
      have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
      have hfac_le : (mNu ν p).factorization ℓ ≤ P.eH ℓ := by
        have hle := (Nat.factorization_le_iff_dvd hm_ne hH_pos.ne').mpr hm_dvd ℓ
        rwa [hH_def, factorization_prod_prime_pow P.S_prime hℓ] at hle
      have hUℓ := (hU_mod b ℓ hℓ).of_dvd (pow_dvd_pow ℓ hfac_le)
      exact ((Nat.ModEq.refl P.d).mul hUℓ).trans (P.seed_loc p hp ℓ hℓ _ hmem)
    smallproduct := fun b hb => by
      rw [hB_def, modEq_prod_prime_pow_iff P.S_prime]
      intro ℓ hℓ
      have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
      have hUℓ := (hU_mod b ℓ hℓ).of_dvd (pow_dvd_pow ℓ (P.eB_le_eH ℓ hℓ))
      have hc₀ℓ := (hc₀_mod b ℓ hℓ).of_dvd (pow_dvd_pow ℓ (P.eB_le_eH ℓ hℓ))
      have ha₁ℓ := ha₁_mod b ℓ hℓ
      have ha₂ℓ := ha₂_mod b ℓ hℓ
      have hbℓ : b ≡ b % ℓ ^ (P.eB ℓ) [MOD ℓ ^ (P.eB ℓ)] := (Nat.mod_modEq b _).symm
      exact hUℓ.trans ((P.smallproduct_loc ℓ hℓ _ hmem).trans
        ((((hc₀ℓ.symm.mul ha₁ℓ.symm).mul ha₂ℓ.symm).mul (hbℓ.symm.pow _))))
    permit := fun b hb p hp hclass => by
      have hloc_all : ∀ ℓ ∈ P.S,
          (mNu ν p).factorization ℓ ≤ P.eH ℓ ∧
          P.d * P.ULoc ℓ (b % ℓ ^ (P.eB ℓ)) ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)] := by
        intro ℓ hℓ
        have hmem := (hΩ_mem b (hΩ_lt b hb)).mp hb ℓ hℓ
        apply P.permit_loc ℓ hℓ _ hmem p hp
        rcases hclass with h1 | h2 | h3 | h4
        · left
          exact (h1.of_dvd (by rw [hB_def]; exact dvd_prod_of_mem _ hℓ)).trans (Nat.mod_modEq b _).symm
        · right; left
          exact (h2.of_dvd (by rw [hB_def]; exact dvd_prod_of_mem _ hℓ)).trans (ha₁_mod b ℓ hℓ)
        · right; right; left
          exact (h3.of_dvd (by rw [hB_def]; exact dvd_prod_of_mem _ hℓ)).trans (ha₂_mod b ℓ hℓ)
        · right; right; right
          exact (h4.of_dvd (by rw [hH_def]; exact dvd_prod_of_mem _ hℓ)).trans (hc₀_mod b ℓ hℓ)
      constructor
      · rw [sPart_dvd_iff hH_pos.ne']
        intro ℓ hℓ _
        rw [hH_def, factorization_prod_prime_pow P.S_prime hℓ]
        exact (hloc_all ℓ hℓ).1
      · rw [modEq_sPart_iff]
        intro ℓ hℓ _
        have hUℓ := (hU_mod b ℓ hℓ).of_dvd (pow_dvd_pow ℓ (hloc_all ℓ hℓ).1)
        exact ((Nat.ModEq.refl P.d).mul hUℓ).trans (hloc_all ℓ hℓ).2
  }, rfl, rfl, rfl, rfl, hΩ_card,
    fun b hb => (hΩ_mem b (hΩ_lt b hb)).mp hb,
    fun b _ ℓ hℓ => hU_mod b ℓ hℓ,
    fun b _ ℓ hℓ => hc₀_mod b ℓ hℓ,
    fun b _ ℓ hℓ => ha₁_mod b ℓ hℓ,
    fun b _ ℓ hℓ => ha₂_mod b ℓ hℓ⟩

/-! ### Section 2.2: Common class for the prime factors (Theorem 2.3 and Theorem 1.1) -/

/-- Even-length obstruction for a common prime-factor class (Theorem 2.3 necessity). -/
theorem even_common_obstruction {n m a : ℕ} (h : IsWilliams n)
    (he : Even n.primeFactors.card) (ha : ∀ p ∈ n.primeFactors, p ≡ a [MOD m]) :
    Nat.gcd (a + 1) m ∣ 2 :=
  h.toOrdinary.even_common he ha

/-- Odd-power classification (remark after Corollary 1.3):
for units `a, b mod m`, `p ≡ a` for all `p ∣ n` and `n ≡ b mod m` occurs in `W*`
only when `b` is an odd power of `a`. -/
theorem odd_power_necessity {n m a b : ℕ} (h : IsFullWilliams n)
    (hp : ∀ p ∈ n.primeFactors, p ≡ a [MOD m]) (hn : n ≡ b [MOD m]) :
    ∃ j : ℕ, Odd j ∧ b ≡ a ^ j [MOD m] := by
  refine ⟨n.primeFactors.card, h.odd_card, ?_⟩
  have hprod := Nat.ModEq.prod hp
  rw [Nat.prod_primeFactors_of_squarefree h.1.2.1, prod_const] at hprod
  exact hn.symm.trans hprod

/-- Conversely, if `b ≡ a^j (mod m)` with `j` odd and `(a, m) = 1`, then every
`k ≡ j (mod 2 φ(m))` is odd and satisfies `a^k ≡ b (mod m)`. -/
theorem odd_power_exponent {m a b j k : ℕ} (hcop : Nat.Coprime a m)
    (hj : Odd j) (hb : b ≡ a ^ j [MOD m]) (hk : k ≡ j [MOD 2 * Nat.totient m]) :
    Odd k ∧ a ^ k ≡ b [MOD m] := by
  have hk_odd : Odd k := by
    have h2 : k % 2 = j % 2 := hk.of_dvd (dvd_mul_right 2 _)
    rw [Nat.odd_iff, h2]
    exact Nat.odd_iff.mp hj
  refine ⟨hk_odd, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.totient] at hk
    subst hk
    exact hb.symm
  · have hφ : k ≡ j [MOD Nat.totient m] := hk.of_dvd (dvd_mul_left _ 2)
    have hpow : a ^ k ≡ a ^ j [MOD m] := by
      haveI : NeZero m := ⟨hm.ne'⟩
      let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
      have hu : u ^ Nat.totient m = 1 := by
        rw [← ZMod.card_units_eq_totient m]
        exact pow_card_eq_one
      have heq : u ^ k = u ^ j := by
        rw [pow_eq_pow_iff_modEq]
        exact hφ.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hu)
      have hv := congrArg Units.val heq
      simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, ← Nat.cast_pow] at hv
      exact (ZMod.natCast_eq_natCast_iff _ _ m).mp hv
    exact hpow.trans hb.symm

lemma pow_odd_modEq_self {b k d : ℕ} (hk : Odd k) (hsq : b ^ 2 ≡ 1 [MOD d]) :
    b ^ k ≡ b [MOD d] := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_succ, pow_mul]
  simpa using (hsq.pow j).mul_right b

lemma pow_modEq_self_of_one {b k d : ℕ} (h1 : b ≡ 1 [MOD d]) :
    b ^ k ≡ b [MOD d] := by
  have h1' : b ^ k ≡ 1 [MOD d] := by simpa using h1.pow k
  exact h1'.trans h1.symm

/-- Singleton Cartesian description at a prime power `ℓ^e`: if `b₀ < ℓ^e`, `Nat.Coprime b₀ ℓ`,
and `g = gcd(b₀ + ℓ^e - 1, ℓ^e)` strictly divides `ℓ^e`, then `{b₀}` is a single residue class
modulo `q = ℓ^e / g` with zero exclusions. -/
lemma singleton_local_cart {ℓ e b₀ : ℕ} (hℓ : ℓ.Prime) (_he : 1 ≤ e)
    (hb_lt : b₀ < ℓ ^ e) (hb_cop : Nat.Coprime b₀ ℓ)
    (hb_ne1 : b₀ ≠ 1) :
    let Q := ℓ ^ e
    let g := Nat.gcd (b₀ + Q - 1) Q
    let q := Q / g
    0 < g ∧ g ∣ Q ∧ ℓ ∣ q ∧
    ∃ r_loc : ℕ,
      ∀ b < Q, b ∈ ({b₀} : Finset ℕ) ↔
        Nat.gcd (b + Q - 1) Q = g ∧
        let u := ((b + Q - 1) / g) % q
        Nat.Coprime u ℓ ∧ u ≡ r_loc [MOD q] ∧ u ∉ (∅ : Finset ℕ) := by
  intro Q g q
  have hQpos : 0 < Q := pow_pos hℓ.pos e
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hQpos
  have hg_dvd : g ∣ Q := Nat.gcd_dvd_right _ _
  have hb_pos : 1 ≤ b₀ := by
    by_contra! h0
    have hz : b₀ = 0 := by omega
    subst hz
    exact hℓ.ne_one (by simpa using hb_cop)
  have hlt_g : g < Q := by
    have hle := Nat.le_of_dvd hQpos hg_dvd
    by_contra! heq
    have hQg : Q = g := by omega
    have hQ_dvd : Q ∣ b₀ + Q - 1 := by
      have hd : g ∣ b₀ + Q - 1 := Nat.gcd_dvd_left (b₀ + Q - 1) Q
      rwa [← hQg] at hd
    have hsub : b₀ + Q - 1 = Q + (b₀ - 1) := by omega
    rw [hsub] at hQ_dvd
    have hd : Q ∣ b₀ - 1 := (Nat.dvd_add_right dvd_rfl).mp hQ_dvd
    have h0 : b₀ - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  have hℓ_dvd_q : ℓ ∣ q := by
    obtain ⟨t, ht, hgt⟩ := (Nat.dvd_prime_pow hℓ).mp hg_dvd
    have ht_lt : t < e := by
      by_contra! hge
      have hte : t = e := by omega
      rw [hte] at hgt
      omega
    have hq_eq : q = ℓ ^ (e - t) := by dsimp [q, Q]; rw [hgt, Nat.pow_div ht hℓ.pos]
    rw [hq_eq]
    exact dvd_pow_self ℓ (by omega)
  have hu0_cop : Nat.Coprime (((b₀ + Q - 1) / g) % q) ℓ := by
    have hcop_full : Nat.Coprime ((b₀ + Q - 1) / g) q :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_ℓ : Nat.Coprime ((b₀ + Q - 1) / g) ℓ := hcop_full.coprime_dvd_right hℓ_dvd_q
    exact (coprime_of_modEq hℓ ((Nat.mod_modEq _ q).of_dvd hℓ_dvd_q)).mpr hcop_ℓ
  refine ⟨hg_pos, hg_dvd, hℓ_dvd_q, ((b₀ + Q - 1) / g) % q, ?_⟩
  intro b hb
  rw [mem_singleton]
  constructor
  · rintro rfl
    exact ⟨rfl, hu0_cop, Nat.ModEq.refl _, notMem_empty _⟩
  · rintro ⟨hg_b, _, hu_mod, _⟩
    have h1 : (b + Q - 1) / g ≡ (b₀ + Q - 1) / g [MOD q] :=
      (Nat.mod_modEq _ q).symm.trans (hu_mod.trans (Nat.mod_modEq _ q))
    have h2 : g * ((b + Q - 1) / g) ≡ g * ((b₀ + Q - 1) / g) [MOD g * q] :=
      Nat.ModEq.mul_left' g h1
    have hd_b : g ∣ b + Q - 1 := by
      have hd := Nat.gcd_dvd_left (b + Q - 1) Q
      rwa [hg_b] at hd
    rw [Nat.mul_div_cancel' hd_b,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left (b₀ + Q - 1) Q), Nat.mul_div_cancel' hg_dvd] at h2
    have h3 : b + Q ≡ b₀ + Q [MOD Q] := by
      have := h2.add_right 1
      have ha : b + Q - 1 + 1 = b + Q := by omega
      have hb' : b₀ + Q - 1 + 1 = b₀ + Q := by omega
      rwa [ha, hb'] at this
    have h4 : b ≡ b₀ [MOD Q] := by
      simpa [Nat.ModEq] using h3
    change b % Q = b₀ % Q at h4
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb_lt] at h4
    exact h4

/-! ### Section 2.4: The missing factor of two and Corollary 2.6 -/

private lemma totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hpp (hs' q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpp, ih hs']

/-- **Equation (2.11)**: for `n ∈ W` with `n ≡ 1 (mod 4)` and `p ∣ n`,
`p^2 - 1 ∣ n - p` holds if and only if `v_2(p - 1) = v_2(n - 1)`. -/
theorem full_iff_two_val {n p : ℕ} (h : IsWilliams n) (hn4 : n % 4 = 1)
    (hp : p ∈ n.primeFactors) :
    (p ^ 2 - 1 ∣ n - p) ↔ (p - 1).factorization 2 = (n - 1).factorization 2 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hle : p ≤ n := Nat.le_of_dvd h.pos hpd
  have hp12 : p % 12 = n % 12 := h.toOrdinary.mod_twelve p hp
  have hp4 : p % 4 = 1 := by omega
  have hp_pos : 0 < p - 1 := by have := hpp.two_le; omega
  have hn_pos : 0 < n - 1 := by have := h.2.2.1; omega
  have h4 : (4 : ℤ) ∣ (p : ℤ) - 1 := by
    have h4' : 4 ∣ p - 1 := by omega
    rw [show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by rw [Int.ofNat_sub hpp.one_le]; rfl]
    exact_mod_cast h4'
  have hminus := (h.2.2.2.2 p hp).1
  have hplus := (h.2.2.2.2 p hp).2
  obtain ⟨k, hk⟩ := hminus
  have hk_int : (n : ℤ) - 1 = ((p : ℤ) - 1) * (k : ℤ) := by
    have := congrArg Int.ofNat hk
    simpa [Int.ofNat_sub h.pos, Int.ofNat_sub hpp.one_le] using this
  have hplus_int : (p : ℤ) + 1 ∣ (n : ℤ) + 1 := by exact_mod_cast hplus
  have hq_iff : ((p : ℤ) ^ 2 - 1 ∣ (n : ℤ) - p) ↔ Odd (k : ℤ) :=
    AstraShunia.williams_quotient (s := 1) (by decide) (by have := hpp.two_le; omega)
      h4 hk_int hplus_int
  have hnat_iff : (p ^ 2 - 1 ∣ n - p) ↔ Odd k := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub (Nat.one_le_pow 2 p hpp.pos),
      Int.ofNat_sub hle, Nat.cast_pow, Nat.cast_one, hq_iff]
    exact Int.odd_coe_nat k
  rw [hnat_iff]
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
  have hfac := congrArg (fun x => x.factorization 2) hk
  rw [Nat.factorization_mul hp_pos.ne' hk_ne, Finsupp.add_apply] at hfac
  constructor
  · intro hk_odd
    rw [Nat.factorization_eq_zero_of_not_dvd hk_odd.not_two_dvd_nat, add_zero] at hfac
    exact hfac.symm
  · intro heq
    have hk0 : k.factorization 2 = 0 := by omega
    have hnot2 : ¬ 2 ∣ k := fun hd => by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hk_ne).mp (show 2 ^ 1 ∣ k from hd)
      omega
    exact Nat.odd_iff.mpr (by omega)

/-- Every `n ∈ W` with `n ≡ 1 (mod 4)` has `2 * ω(n) ≤ v_2(φ(n))`. -/
theorem v2_totient_lower {n : ℕ} (h : IsWilliams n) (hn4 : n % 4 = 1) :
    2 * n.primeFactors.card ≤ (Nat.totient n).factorization 2 := by
  have htot : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h.2.1]
    exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [htot, Nat.factorization_prod
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega),
    Finsupp.finsetSum_apply]
  calc
    2 * n.primeFactors.card = ∑ _p ∈ n.primeFactors, 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ n.primeFactors, (p - 1).factorization 2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hp12 : p % 12 = n % 12 := h.toOrdinary.mod_twelve p hp
      have hp4 : 2 ^ 2 ∣ p - 1 := by omega
      have hne : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hp4

/-- **Corollary 2.6 lower bound for odd length**: if `n ∈ W` has odd length `k` and
`v_2(n - 1) ≥ 3`, then `2k + 1 ≤ v_2(φ(n))`. -/
theorem v2_totient_lower_odd {n : ℕ} (h : IsWilliams n) (ho : Odd n.primeFactors.card)
    (ht : 3 ≤ (n - 1).factorization 2) :
    2 * n.primeFactors.card + 1 ≤ (Nat.totient n).factorization 2 := by
  have hn_pos : 0 < n - 1 := by have := h.2.2.1; omega
  have h8 : 8 ∣ n - 1 := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn_pos.ne').mpr ht
    simpa using this
  have hn8 : n % 8 = 1 := by omega
  have htot : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h.2.1]
    exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [htot, Nat.factorization_prod
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega),
    Finsupp.finsetSum_apply]
  have hex : ∃ p ∈ n.primeFactors, 3 ≤ (p - 1).factorization 2 := by
    by_contra! hall
    have h5 : ∀ p ∈ n.primeFactors, p ≡ 5 [MOD 8] := by
      intro p hp
      have hp12 : p % 12 = n % 12 := h.toOrdinary.mod_twelve p hp
      have hne : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
      have hnot8 : ¬ 8 ∣ p - 1 := fun hd => by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (show 2 ^ 3 ∣ p - 1 from hd)
        have := hall p hp
        omega
      change p % 8 = 5
      omega
    have hprod := Nat.ModEq.prod h5
    rw [Nat.prod_primeFactors_of_squarefree h.2.1, prod_const] at hprod
    obtain ⟨j, hj⟩ := ho
    rw [hj, pow_succ, pow_mul] at hprod
    have h5sq : 5 ^ 2 ≡ 1 [MOD 8] := by decide
    have hfin := hprod.trans (by simpa using (h5sq.pow j).mul_right 5 : (5 ^ 2) ^ j * 5 ≡ 5 [MOD 8])
    change n % 8 = 5 at hfin
    omega
  obtain ⟨q, hq, hq3⟩ := hex
  rw [← Finset.add_sum_erase _ _ hq]
  have hrest : ∑ p ∈ n.primeFactors.erase q, 2 ≤
      ∑ p ∈ n.primeFactors.erase q, (p - 1).factorization 2 := by
    apply Finset.sum_le_sum
    intro p hp
    have hp' := (mem_erase.mp hp).2
    have hp12 : p % 12 = n % 12 := h.toOrdinary.mod_twelve p hp'
    have hne : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp').two_le; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (show 2 ^ 2 ∣ p - 1 by omega)
  simp only [sum_const, smul_eq_mul] at hrest
  have hcard := Finset.card_erase_add_one hq
  omega

/-- Every Williams number has at least 3 distinct prime factors (Korselt's 3-factor lemma). -/
theorem three_le_card {n : ℕ} (h : IsWilliams n) :
    3 ≤ n.primeFactors.card := by
  have h2 := h.two_le_card
  by_contra! hlt
  have hcard : n.primeFactors.card = 2 := by omega
  obtain ⟨p, q, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hprod : n = p * q := by
    have := (Nat.prod_primeFactors_of_squarefree h.2.1).symm
    rw [hset, prod_pair hne] at this
    exact this
  have hp_mem : p ∈ n.primeFactors := by rw [hset]; simp
  have hq_mem : q ∈ n.primeFactors := by rw [hset]; simp
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  have hq := Nat.prime_of_mem_primeFactors hq_mem
  wlog hlt_pq : p < q generalizing p q
  · exact this q p hne.symm (by rw [hset, pair_comm]) (by rw [hprod, mul_comm]) hq_mem hp_mem hq hp (by omega)
  have hq_dvd : q - 1 ∣ n - 1 := (h.2.2.2.2 q hq_mem).1
  have hident : n - 1 = p * (q - 1) + (p - 1) := by
    have h1 : p * (q - 1) + p = p * q := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right p hq.pos)
    rw [hprod, ← h1, Nat.add_sub_assoc hp.one_le]
  rw [hident] at hq_dvd
  have hdiv : q - 1 ∣ p - 1 := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hq_dvd
  have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hdiv
  have := hp.two_le
  omega

/-- Section 2.4 threshold bounds for `φ(n) ∣ (n - 1)^2`. -/
theorem totient_dvd_sq_bounds {n : ℕ} (h : IsWilliams n)
    (hdvd : Nat.totient n ∣ (n - 1) ^ 2) :
    let k := n.primeFactors.card
    let t := (n - 1).factorization 2
    3 ≤ t ∧
    k ≤ t ∧
    (Odd k → k + 1 ≤ t) ∧
    (Even k → k ≤ 2 * (n - 1).factorization 3) ∧
    (n.primeFactors.filter (fun p => p ^ 2 - 1 ∣ n - p)).card ≤ 1 ∧
    ((∃ p ∈ n.primeFactors, p ^ 2 - 1 ∣ n - p) → 2 * (k - 1) ≤ t) := by
  intro k t
  have hk3 : 3 ≤ k := three_le_card h
  have hn1_pos : 0 < n - 1 := by have := h.2.2.1; omega
  have htot_pos : 0 < Nat.totient n := Nat.totient_pos.mpr h.pos
  have htot_eq : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h.2.1]
    exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  have hle_fac : (Nat.totient n).factorization ≤ ((n - 1) ^ 2).factorization :=
    (Nat.factorization_le_iff_dvd htot_pos.ne' (pow_pos hn1_pos 2).ne').mpr hdvd
  have hv2_le : (Nat.totient n).factorization 2 ≤ 2 * t := by
    simpa [Nat.factorization_pow, t] using hle_fac 2
  have hv3_le : (Nat.totient n).factorization 3 ≤ 2 * (n - 1).factorization 3 := by
    simpa [Nat.factorization_pow] using hle_fac 3
  have hsum_v2 : (Nat.totient n).factorization 2 =
      ∑ p ∈ n.primeFactors, (p - 1).factorization 2 := by
    rw [htot_eq, Nat.factorization_prod
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega),
      Finsupp.finsetSum_apply]
  have ht1 : 1 ≤ t := by
    have h2 : 2 ^ 1 ∣ n - 1 := by obtain ⟨m, hm⟩ := h.1; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mp h2
  have ht3 : 3 ≤ t := by
    by_contra! hlt
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with ht1' | ht2'
    · have hall : ∀ p ∈ n.primeFactors, 1 ≤ (p - 1).factorization 2 := fun p hp => by
        have hpo := h.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hne : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by
          obtain ⟨m, rfl⟩ := hpo; exact ⟨m, by omega⟩)
      have hge : k ≤ (Nat.totient n).factorization 2 := by
        rw [hsum_v2]
        calc k = ∑ _p ∈ n.primeFactors, 1 := by simp [k]
          _ ≤ ∑ p ∈ n.primeFactors, (p - 1).factorization 2 := Finset.sum_le_sum hall
      omega
    · have h4 : 4 ∣ n - 1 := by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mpr (by omega : 2 ≤ t)
        simpa using this
      have hn4 : n % 4 = 1 := by omega
      have hge := v2_totient_lower h hn4
      omega
  have h8 : 8 ∣ n - 1 := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mpr ht3
    simpa using this
  have hn4 : n % 4 = 1 := by omega
  have h2k : 2 * k ≤ (Nat.totient n).factorization 2 := v2_totient_lower h hn4
  have hkt : k ≤ t := by omega
  have hodd : Odd k → k + 1 ≤ t := fun ho => by
    have := v2_totient_lower_odd h ho ht3
    omega
  have heven : Even k → k ≤ 2 * (n - 1).factorization 3 := fun he => by
    have hn12 : n % 12 = 1 := h.toOrdinary.even_mod_twelve he
    have hsum_v3 : (Nat.totient n).factorization 3 =
        ∑ p ∈ n.primeFactors, (p - 1).factorization 3 := by
      rw [htot_eq, Nat.factorization_prod
        (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega),
        Finsupp.finsetSum_apply]
    have hge3 : k ≤ (Nat.totient n).factorization 3 := by
      rw [hsum_v3]
      calc k = ∑ _p ∈ n.primeFactors, 1 := by simp [k]
        _ ≤ ∑ p ∈ n.primeFactors, (p - 1).factorization 3 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp12 : p % 12 = n % 12 := h.toOrdinary.mod_twelve p hp
          have hne : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
          exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp (show 3 ^ 1 ∣ p - 1 by omega)
    omega
  have h_each_ge2 : ∀ p ∈ n.primeFactors, 2 ≤ (p - 1).factorization 2 := fun p hp => by
    have hp12 : p % 12 = n % 12 := h.toOrdinary.mod_twelve p hp
    have hne : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (show 2 ^ 2 ∣ p - 1 by omega)
  have hone : (n.primeFactors.filter (fun p => p ^ 2 - 1 ∣ n - p)).card ≤ 1 := by
    by_contra! hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hp_mem, hp_full⟩ := mem_filter.mp hp
    obtain ⟨hq_mem, hq_full⟩ := mem_filter.mp hq
    have hpt : (p - 1).factorization 2 = t := (full_iff_two_val h hn4 hp_mem).mp hp_full
    have hqt : (q - 1).factorization 2 = t := (full_iff_two_val h hn4 hq_mem).mp hq_full
    have hrest_nonempty : (n.primeFactors.erase p |>.erase q).Nonempty := by
      have hcp : (n.primeFactors.erase p).card = k - 1 := card_erase_of_mem hp_mem
      have hqm : q ∈ n.primeFactors.erase p := mem_erase.mpr ⟨hpq.symm, hq_mem⟩
      have hcq : ((n.primeFactors.erase p).erase q).card = k - 2 := by
        rw [card_erase_of_mem hqm, hcp]; omega
      exact card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hrest_nonempty
    have hr_mem : r ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hr).2).2
    have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr).2).1
    have hrq : r ≠ q := (mem_erase.mp hr).1
    have hsub : ({p, q, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum_le : ∑ x ∈ ({p, q, r} : Finset ℕ), (x - 1).factorization 2 ≤
        (Nat.totient n).factorization 2 := by
      rw [hsum_v2]
      exact Finset.sum_le_sum_of_subset hsub
    have h3sum : ∑ x ∈ ({p, q, r} : Finset ℕ), (x - 1).factorization 2 =
        (p - 1).factorization 2 + (q - 1).factorization 2 + (r - 1).factorization 2 := by
      rw [sum_insert (by simp [hpq, hrp.symm]), sum_insert (by simp [hrq.symm]), sum_singleton]
      ring
    have hr2 := h_each_ge2 r hr_mem
    omega
  have hfull_bound : (∃ p ∈ n.primeFactors, p ^ 2 - 1 ∣ n - p) → 2 * (k - 1) ≤ t := by
    rintro ⟨p, hp_mem, hp_full⟩
    have hpt : (p - 1).factorization 2 = t := (full_iff_two_val h hn4 hp_mem).mp hp_full
    rw [← Finset.add_sum_erase _ _ hp_mem, hpt] at hsum_v2
    have hrest : 2 * (k - 1) ≤ ∑ q ∈ n.primeFactors.erase p, (q - 1).factorization 2 := by
      calc 2 * (k - 1) = ∑ _q ∈ n.primeFactors.erase p, 2 := by
            rw [sum_const, card_erase_of_mem hp_mem, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun q hq => h_each_ge2 q (mem_erase.mp hq).2
    omega
  exact ⟨ht3, hkt, hodd, heven, hone, hfull_bound⟩

end Williams.Progressions
