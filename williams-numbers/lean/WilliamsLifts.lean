/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsProgressions

/-!
# Section 2 (Part 3): Prescribing a divisor and cofactor (Lemma 2.4, Theorems 2.5 & 1.6, Corollary 2.6)

This module formalizes:

* **Lemma 2.4 (`lemma_2_4`)**: prime-by-prime local lift construction for prescribed squarefree
  divisor `d` (coprime to 6), modulus `H`, and cofactor unit `U mod H`, assembling into a
  `LocalPrescription ν k` with explicit `B`, exact `|Ω| = ∏_{ℓ ∈ S, ℓ ≥ 7} (ℓ - 3)`, and
  explicit local residue descriptions at `2, 3, 5` and `ℓ ≥ 7`.
* **Theorem 2.5 (`AdmissibleNonunit`, `nonunits_necessity`, `nonunits_sufficiency`,
  `nonunits_mod25_examples`, `prime_divisor_criterion`)**: complete necessary and sufficient
  finite congruence criterion `(2.10)` for arbitrary (not necessarily reduced) progressions
  `a mod m`, explicit size bounds on `H` and `2^e` (including optimality over odd lifts `z`),
  the mod-25 examples (`5, 20` vs `0, 10, 15`), and the prime-divisor criterion.
* **Theorem 1.6 (`classification_even_iff`)**: exact classification of reduced progressions
  `a mod m` occurring at even length in `W`.
* **Corollary 2.6 (`cor_minimum_local_even`, `cor_minimum_local_odd`,
  `cor_minimum_no_full_of_ge4`)**: local prescription attainability of the minimum `v_2(φ(n))`
  (`2k` for even `k`, `2k + 1` for odd `k`, with independent `v_3(n - 1)` for even `k` and
  arbitrary odd-prime exclusion from `φ(n)` for odd `k`), and the absence of full-congruence
  factors whenever `v_2(n - 1) ≥ 4`.
-/

namespace Williams.Progressions

open Finset Williams.Algebra

/-! ### Elementary mod-5, mod-3, and modular inversion helpers -/

private lemma prod_primeFactors_pow {m : ℕ} (hm : m ≠ 0) :
    (∏ ℓ ∈ m.primeFactors, ℓ ^ (m.factorization ℓ)) = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma crt_modEq {a b m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : a ≡ b [MOD Nat.gcd m n]) :
    ∃ z : ℕ, z ≡ a [MOD m] ∧ z ≡ b [MOD n] := by
  classical
  set S := (m * n).primeFactors
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hmS : m.primeFactors ⊆ S := fun ℓ hℓ =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hℓ) n, hmn.ne'⟩
  have hnS : n.primeFactors ⊆ S := fun ℓ hℓ =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hℓ) m, hmn.ne'⟩
  let e (ℓ : ℕ) : ℕ := max (m.factorization ℓ) (n.factorization ℓ)
  let f (ℓ : ℕ) : ℕ := if n.factorization ℓ ≤ m.factorization ℓ then a else b
  obtain ⟨z, _, hz⟩ := crt_exists_unique hS_pr e f
  refine ⟨z, ?_, ?_⟩
  · rw [← prod_primeFactors_pow hm.ne',
      modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have h1 := (hz ℓ (hmS hℓ)).of_dvd (pow_dvd_pow ℓ (le_max_left _ _))
    dsimp [f] at h1
    split_ifs at h1 with hle
    · exact h1
    · have hmin : ℓ ^ m.factorization ℓ ∣ Nat.gcd m n :=
        Nat.dvd_gcd (Nat.ordProj_dvd m ℓ)
          ((pow_dvd_pow ℓ (by omega : m.factorization ℓ ≤ n.factorization ℓ)).trans
            (Nat.ordProj_dvd n ℓ))
      exact h1.trans (h.of_dvd hmin).symm
  · rw [← prod_primeFactors_pow hn.ne',
      modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have h1 := (hz ℓ (hnS hℓ)).of_dvd (pow_dvd_pow ℓ (le_max_right _ _))
    dsimp [f] at h1
    split_ifs at h1 with hle
    · have hmin : ℓ ^ n.factorization ℓ ∣ Nat.gcd m n :=
        Nat.dvd_gcd ((pow_dvd_pow ℓ hle).trans (Nat.ordProj_dvd m ℓ)) (Nat.ordProj_dvd n ℓ)
      exact h1.trans (h.of_dvd hmin)
    · exact h1

private lemma isSq5_mul {x y : ℕ} (hx : x % 5 ≠ 0) (hy : y % 5 ≠ 0) :
    ((x * y) % 5 = 1 ∨ (x * y) % 5 = 4) ↔
      ((x % 5 = 1 ∨ x % 5 = 4) ↔ (y % 5 = 1 ∨ y % 5 = 4)) := by
  have h := Nat.mul_mod x y 5
  have h1 : x % 5 < 5 := Nat.mod_lt x (by decide)
  have h2 : y % 5 < 5 := Nat.mod_lt y (by decide)
  rcases (by omega : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with hx' | hx' | hx' | hx' <;>
    rcases (by omega : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4) with hy' | hy' | hy' | hy' <;>
    simp [h, hx', hy']

private lemma isSq5_two_pow (n : ℕ) :
    (2 ^ n % 5 = 1 ∨ 2 ^ n % 5 = 4) ↔ Even n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmod : 2 ^ (n + 1) % 5 = (2 * (2 ^ n % 5)) % 5 := by
      rw [pow_succ', Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 2 < 5)]
    have hnz : 2 ^ n % 5 ≠ 0 := by
      intro h0
      have hd : 5 ∣ 2 ^ n := Nat.dvd_of_mod_eq_zero h0
      have := Nat.prime_five.dvd_of_dvd_pow hd
      omega
    have hlt : 2 ^ n % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [Nat.even_add_one, ← ih]
    rcases (by omega : 2 ^ n % 5 = 1 ∨ 2 ^ n % 5 = 2 ∨ 2 ^ n % 5 = 3 ∨ 2 ^ n % 5 = 4) with
      h | h | h | h <;> simp [hmod, h]

private lemma prod_nonsq5 {s : Finset ℕ} (hs : ∀ p ∈ s, p % 5 = 2 ∨ p % 5 = 3) :
    ((∏ p ∈ s, p) % 5 = 1 ∨ (∏ p ∈ s, p) % 5 = 4) ↔ Even s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.even_add_one]
    have hp5 := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q % 5 = 2 ∨ q % 5 = 3 := fun q hq => hs q (mem_insert_of_mem hq)
    have hP_nz : (∏ q ∈ s, q) % 5 ≠ 0 := by
      intro h0
      have hd : 5 ∣ ∏ q ∈ s, q := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨q, hq, hq5⟩ := Nat.prime_five.prime.dvd_finsetProd_iff _ |>.mp hd
      have := hs' q hq
      omega
    rw [isSq5_mul (by omega) hP_nz, ih hs']
    have : ¬ (p % 5 = 1 ∨ p % 5 = 4) := by omega
    tauto

private lemma dvd_sq_sub_one_of_coprime_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    3 ∣ p ^ 2 - 1 := by
  have hnd : ¬ 3 ∣ p := fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hlt : p % 3 < 3 := Nat.mod_lt p (by decide)
  have hnz : p % 3 ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p ^ 2) % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> rw [h]
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  omega

private lemma dvd_mNu_three {ν p : ℕ} (hν : ν = 1 ∨ ν = 2) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    3 ∣ mNu ν p := by
  have h3 : 3 ∣ p ^ 2 - 1 := dvd_sq_sub_one_of_coprime_three hp hp3
  rcases hν with rfl | rfl
  · simpa [mNu] using h3
  · unfold mNu
    have h2 : 2 ∣ p ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
      refine ⟨2 * k ^ 2 + 2 * k, ?_⟩; ring_nf; omega
    have hcop : Nat.Coprime 3 2 := by decide
    have hmul : 3 ∣ 2 * ((p ^ 2 - 1) / 2) := by rwa [Nat.mul_div_cancel' h2]
    exact hcop.dvd_of_dvd_mul_left hmul

private lemma dvd_mNu_four {ν p : ℕ} (hν : ν = 1 ∨ ν = 2) (hp : p.Prime) (hp2 : p ≠ 2) :
    4 ∣ mNu ν p := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  have h8 : 8 ∣ (2 * k + 1) ^ 2 - 1 := by
    refine ⟨t, ?_⟩
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega
  rcases hν with rfl | rfl
  · simpa [mNu] using (by decide : 4 ∣ 8).trans h8
  · unfold mNu
    obtain ⟨q, hq⟩ := h8
    exact ⟨q, by omega⟩

private lemma dvd_mNu_of_dvd_sq_sub_one {ν p ℓ : ℕ} (hν : ν = 1 ∨ ν = 2) (hp : p.Prime)
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hd : ℓ ∣ p ^ 2 - 1) :
    ℓ ∣ mNu ν p := by
  rcases hν with rfl | rfl
  · simpa [mNu] using hd
  · unfold mNu
    have h2 : 2 ∣ p ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
      refine ⟨2 * k ^ 2 + 2 * k, ?_⟩; ring_nf; omega
    have hcop : Nat.Coprime ℓ 2 := (Nat.coprime_primes hℓ Nat.prime_two).mpr hℓ2
    have hmul : ℓ ∣ 2 * ((p ^ 2 - 1) / 2) := by rwa [Nat.mul_div_cancel' h2]
    exact hcop.dvd_of_dvd_mul_left hmul

private lemma modEq_inv_exists {a b m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ x < m, a * x ≡ b [MOD m] := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
  let xZ : ZMod m := (u⁻¹ : (ZMod m)ˣ) * (b : ZMod m)
  refine ⟨xZ.val, ZMod.val_lt xZ, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val, xZ]
  have hu : (a : ZMod m) = (u : ZMod m) := by simp [u]
  rw [hu, ← mul_assoc, Units.mul_inv, one_mul]

private lemma odd_v2_sq_sub_one_ge3 {z : ℕ} (hz_odd : Odd z) (hz_gt1 : 1 < z) :
    3 ≤ (z ^ 2 - 1).factorization 2 := by
  have hz2_gt : 1 < z ^ 2 := by nlinarith
  have hz2_pos : 0 < z ^ 2 - 1 := Nat.sub_pos_of_lt hz2_gt
  have h8 : 8 ∣ z ^ 2 - 1 := by
    obtain ⟨m, rfl⟩ := hz_odd
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    refine ⟨t, ?_⟩
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hz2_pos.ne').mp (by simpa using h8)

private lemma odd_mod_two_pow_ne_one {z : ℕ} (hz_odd : Odd z) (hz_gt1 : 1 < z) :
    let e := (z ^ 2 - 1).factorization 2
    z % 2 ^ e ≠ 1 ∧ z % 2 ^ e ≠ 2 ^ e - 1 := by
  intro e
  have hz2_gt : 1 < z ^ 2 := by nlinarith
  have hz2_pos : 0 < z ^ 2 - 1 := Nat.sub_pos_of_lt hz2_gt
  have hnot : ¬ 2 ^ (e + 1) ∣ z ^ 2 - 1 := fun hd => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hz2_pos.ne').mp hd
    omega
  have he3 := odd_v2_sq_sub_one_ge3 hz_odd hz_gt1
  have h2e_pos : 0 < 2 ^ e := pow_pos (by decide) e
  constructor
  · intro h1
    have hmod1 : z ≡ 1 [MOD 2 ^ e] := by
      change z % 2 ^ e = 1 % 2 ^ e
      have hgt1 : 1 < 2 ^ e := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he3; omega
      rw [h1, Nat.mod_eq_of_lt hgt1]
    have hd1 : 2 ^ e ∣ z - 1 := (Nat.modEq_iff_dvd' hz_gt1.le).mp hmod1.symm
    have hd2 : 2 ∣ z + 1 := by obtain ⟨m, rfl⟩ := hz_odd; exact ⟨m + 1, by omega⟩
    have hd_all : 2 ^ (e + 1) ∣ z ^ 2 - 1 := by
      rw [← Williams.Local.prod_neighbors hz_gt1.le, pow_succ]
      exact mul_dvd_mul hd1 hd2
    exact hnot hd_all
  · intro hm1
    have hmod : z + 1 ≡ 2 ^ e [MOD 2 ^ e] := by
      have h' : z ≡ 2 ^ e - 1 [MOD 2 ^ e] := by
        change z % 2 ^ e = (2 ^ e - 1) % 2 ^ e
        rw [hm1, Nat.mod_eq_of_lt (by omega)]
      have h'' := h'.add_right 1
      rwa [Nat.sub_add_cancel h2e_pos] at h''
    have hd2 : 2 ^ e ∣ z + 1 :=
      Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have hd1 : 2 ∣ z - 1 := by obtain ⟨m, rfl⟩ := hz_odd; exact ⟨m, by omega⟩
    have hd_all : 2 ^ (e + 1) ∣ z ^ 2 - 1 := by
      rw [← Williams.Local.prod_neighbors hz_gt1.le, pow_succ']
      exact mul_dvd_mul hd1 hd2
    exact hnot hd_all

private lemma prime_ge5_of_mem_d {d p : ℕ} (hd_cop6 : Nat.Coprime d 6)
    (hp : p ∈ d.primeFactors) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ 5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => by
    subst h
    have : 2 ∣ Nat.gcd d 6 := Nat.dvd_gcd hpd (by decide)
    rw [hd_cop6.gcd_eq_one] at this; omega
  have hp3 : p ≠ 3 := fun h => by
    subst h
    have : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd hpd (by decide)
    rw [hd_cop6.gcd_eq_one] at this; omega
  have hge5 : 5 ≤ p := by
    have := hpp.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
    omega
  exact ⟨hpp, hp2, hp3, hge5⟩

/-! ### Section 2.3: Lemma 2.4 prime-by-prime local lift construction -/

/-- Packaged prime-local output for Lemma 2.4 at a prime `ℓ ∈ S`. -/
private structure LiftLocalOut (d H U ν k ℓ : ℕ) where
  eB : ℕ
  L : Finset ℕ
  gLoc : ℕ
  dLoc : ℕ
  rLoc : ℕ
  exclLoc : Finset ℕ
  c₀Loc : ℕ → ℕ
  a₁Loc : ℕ → ℕ
  a₂Loc : ℕ → ℕ
  eB_pos : 1 ≤ eB
  eB_le_eH : eB ≤ H.factorization ℓ
  L_nonempty : L.Nonempty
  L_lt : ∀ b ∈ L, b < ℓ ^ eB
  L_coprime : ∀ b ∈ L, Nat.Coprime b ℓ
  gLoc_pos : 0 < gLoc
  gLoc_dvd : gLoc ∣ ℓ ^ eB
  qLoc_dvd : ℓ ∣ ℓ ^ eB / gLoc
  cart_spec : dLoc ∣ ℓ ^ eB / gLoc ∧ exclLoc.card ≤ 2
  cart_iff : ∀ b < ℓ ^ eB, b ∈ L ↔
    let q := ℓ ^ eB / gLoc
    Nat.gcd (b + ℓ ^ eB - 1) (ℓ ^ eB) = gLoc ∧
    let u := ((b + ℓ ^ eB - 1) / gLoc) % q
    Nat.Coprime u ℓ ∧ u ≡ rLoc [MOD dLoc] ∧ u ∉ exclLoc
  c₀_coprime : ∀ b ∈ L, Nat.Coprime (c₀Loc b) ℓ
  a₁_coprime : ∀ b ∈ L, Nat.Coprime (a₁Loc b) ℓ
  a₂_coprime : ∀ b ∈ L, Nat.Coprime (a₂Loc b) ℓ
  smallproduct : ∀ b ∈ L,
    U ≡ c₀Loc b * a₁Loc b * a₂Loc b * b ^ (k - d.primeFactors.card - 3) [MOD ℓ ^ eB]
  permit : ∀ b ∈ L, ∀ p : ℕ, p.Prime →
    (p ≡ b [MOD ℓ ^ eB] ∨ p ≡ a₁Loc b [MOD ℓ ^ eB] ∨
      p ≡ a₂Loc b [MOD ℓ ^ eB] ∨ p ≡ c₀Loc b [MOD ℓ ^ (H.factorization ℓ)]) →
    (mNu ν p).factorization ℓ ≤ H.factorization ℓ ∧
    d * U ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]
  eB_eq : eB = if ℓ = 2 then (if ν = 1 then ((d * U) ^ 2 - 1).factorization 2 else 4)
               else if ℓ = 3 then 2 else if ℓ = 5 then 2 else 1
  L_card_eq : L.card = if 7 ≤ ℓ then ℓ - 3 else 1
  two_ord_spec : ℓ = 2 → ν = 2 → ∀ b ∈ L,
    let b₀ := if (d * U) % 4 = 1 then 5 else 3
    b = b₀ ∧ c₀Loc b = b₀ ∧ a₁Loc b % 8 = b₀ % 8 ∧
    a₂Loc b = if b₀ ^ (k - d.primeFactors.card) ≡ U [MOD 8] then b₀ else b₀ + 4
  three_spec : ℓ = 3 → ∀ b ∈ L, ∀ x, (x = b ∨ x = c₀Loc b ∨ x = a₁Loc b ∨ x = a₂Loc b) →
    ((d * U) % 3 = 1 → x % 9 = 4 ∨ x % 9 = 7) ∧
    ((d * U) % 3 = 2 → x % 9 = 2 ∨ x % 9 = 5)
  five_spec : ℓ = 5 → ∀ b ∈ L,
    b = 2 ∧ a₁Loc b = 2 ∧ (a₂Loc b % 5 = 2 ∨ a₂Loc b % 5 = 3) ∧
    c₀Loc b = if ((U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - d.primeFactors.card)) then 2
              else if (d * U) % 5 = 1 then 6 else 9
  large_spec : 7 ≤ ℓ → ∀ b ∈ L, ∀ x, (x = b ∨ x = c₀Loc b ∨ x = a₁Loc b ∨ x = a₂Loc b) →
    2 ≤ x % ℓ ∧ x % ℓ ≤ ℓ - 2

private lemma local_two_full {d H U k : ℕ}
    (hd_sf : Squarefree d) (hd_cop6 : Nat.Coprime d 6)
    (hU_cop2 : Nat.Coprime U 2)
    (hseed : ∀ p ∈ d.primeFactors, d * U ≡ p [MOD mNu 1 p])
    (heven : Even k → (1 : ℕ) = 2 ∧ d * U ≡ 1 [MOD 24] ∧ ((d * U) % 5 = 1 ∨ (d * U) % 5 = 4))
    (hk_large : d.primeFactors.card + 3 ≤ k)
    (hz_ne1 : d * U ≠ 1)
    (he_le_H : ((d * U) ^ 2 - 1).factorization 2 ≤ H.factorization 2) :
    Nonempty (LiftLocalOut d H U 1 k 2) := by
  set z := d * U
  set w := d.primeFactors.card
  set e := (z ^ 2 - 1).factorization 2
  have hd_odd : Odd d := Nat.coprime_two_right.mp (hd_cop6.coprime_dvd_right (by decide))
  have hU_odd : Odd U := Nat.coprime_two_right.mp hU_cop2
  have hz_odd : Odd z := hd_odd.mul hU_odd
  have hz_gt1 : 1 < z := by obtain ⟨m, hm⟩ := hz_odd; omega
  have he3 : 3 ≤ e := odd_v2_sq_sub_one_ge3 hz_odd hz_gt1
  have hk_odd : Odd k := by
    rw [← Nat.not_even_iff_odd]
    intro he; have := (heven he).1; omega
  set b₀ := z % 2 ^ e
  have hb0_lt : b₀ < 2 ^ e := Nat.mod_lt z (pow_pos (by decide) e)
  have hb0_cop : Nat.Coprime b₀ 2 :=
    (coprime_of_modEq Nat.prime_two ((Nat.mod_modEq z _).of_dvd (dvd_pow_self 2 (by omega)))).mpr
      (Nat.coprime_two_right.mpr hz_odd)
  have hb0_ne1 : b₀ ≠ 1 := (odd_mod_two_pow_ne_one hz_odd hz_gt1).1
  obtain ⟨hg_pos, hg_dvd, h2q, rLoc, hcart⟩ :=
    singleton_local_cart Nat.prime_two (by omega : 1 ≤ e) hb0_lt hb0_cop hb0_ne1
  have hd_mod : d ≡ z ^ w [MOD 2 ^ e] := by
    have hfac : ∀ p ∈ d.primeFactors, p ≡ z [MOD 2 ^ e] := fun p hp => by
      obtain ⟨hpp, hp2, _, hp5⟩ := prime_ge5_of_mem_d hd_cop6 hp
      have hp_odd : Odd p := hpp.odd_of_ne_two hp2
      have hzp : z ≡ p [MOD p ^ 2 - 1] := by simpa [mNu] using hseed p hp
      have hzp2 : z ≡ p [MOD 2 ^ ((p ^ 2 - 1).factorization 2)] :=
        hzp.of_dvd (Nat.ordProj_dvd (p ^ 2 - 1) 2)
      have he_eq : e = (p ^ 2 - 1).factorization 2 :=
        two_val_sq_sub_one_eq hp_odd hpp.one_lt hzp2
      rw [he_eq]
      exact hzp2.symm
    have hprod := Nat.ModEq.prod hfac
    rw [Nat.prod_primeFactors_of_squarefree hd_sf, prod_const] at hprod
    exact hprod
  have hsmall : U ≡ b₀ * b₀ * b₀ * b₀ ^ (k - w - 3) [MOD 2 ^ e] := by
    have hz_sq : z ^ 2 ≡ 1 [MOD 2 ^ e] :=
      ((Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ z ^ 2)).mpr (Nat.ordProj_dvd (z ^ 2 - 1) 2)).symm
    have hzk : z ^ k ≡ z [MOD 2 ^ e] := pow_odd_modEq_self hk_odd hz_sq
    have hmul : d * (b₀ * b₀ * b₀ * b₀ ^ (k - w - 3)) ≡ d * U [MOD 2 ^ e] := by
      have hb_z : b₀ * b₀ * b₀ * b₀ ^ (k - w - 3) ≡ z ^ (k - w) [MOD 2 ^ e] := by
        have h1 : b₀ * b₀ * b₀ * b₀ ^ (k - w - 3) = b₀ ^ (k - w) := by
          rw [show b₀ * b₀ * b₀ = b₀ ^ 3 by ring, ← pow_add, show 3 + (k - w - 3) = k - w by omega]
        rw [h1]
        exact (Nat.mod_modEq z (2 ^ e)).pow (k - w)
      calc d * (b₀ * b₀ * b₀ * b₀ ^ (k - w - 3))
          ≡ z ^ w * z ^ (k - w) [MOD 2 ^ e] := hd_mod.mul hb_z
        _ = z ^ k := by rw [← pow_add, show w + (k - w) = k by omega]
        _ ≡ z [MOD 2 ^ e] := hzk
    exact (Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_right.mpr hd_odd).pow_right e).symm hmul).symm
  refine ⟨{
    eB := e
    L := {b₀}
    gLoc := Nat.gcd (b₀ + 2 ^ e - 1) (2 ^ e)
    dLoc := 2 ^ e / Nat.gcd (b₀ + 2 ^ e - 1) (2 ^ e)
    rLoc := rLoc
    exclLoc := ∅
    c₀Loc := fun _ => b₀
    a₁Loc := fun _ => b₀
    a₂Loc := fun _ => b₀
    eB_pos := by omega
    eB_le_eH := he_le_H
    L_nonempty := singleton_nonempty b₀
    L_lt := fun b hb => by rw [mem_singleton.mp hb]; exact hb0_lt
    L_coprime := fun b hb => by rw [mem_singleton.mp hb]; exact hb0_cop
    gLoc_pos := hg_pos
    gLoc_dvd := hg_dvd
    qLoc_dvd := h2q
    cart_spec := ⟨dvd_rfl, by simp⟩
    cart_iff := hcart
    c₀_coprime := fun _ _ => hb0_cop
    a₁_coprime := fun _ _ => hb0_cop
    a₂_coprime := fun _ _ => hb0_cop
    smallproduct := fun b hb => by rw [mem_singleton.mp hb]; exact hsmall
    permit := fun b hb p _ hcl => by
      have hpb0 : p ≡ b₀ [MOD 2 ^ e] := by
        rw [mem_singleton.mp hb] at hcl
        rcases hcl with h | h | h | h
        · exact h
        · exact h
        · exact h
        · exact h.of_dvd (pow_dvd_pow 2 he_le_H)
      have hpz : p ≡ z [MOD 2 ^ e] := hpb0.trans (Nat.mod_modEq z (2 ^ e))
      have hvp : (p ^ 2 - 1).factorization 2 = e := two_val_sq_sub_one_eq hz_odd hz_gt1 hpz
      refine ⟨by simpa [mNu, hvp] using he_le_H, ?_⟩
      simpa [mNu, hvp] using hpz.symm
    eB_eq := by simp [e, z]
    L_card_eq := by simp
    two_ord_spec := fun _ h => absurd h (by decide)
    three_spec := fun h => absurd h (by decide)
    five_spec := fun h => absurd h (by decide)
    large_spec := fun h => by omega
  }⟩

private lemma local_two_ord {d H U k : ℕ}
    (hd_sf : Squarefree d) (hd_cop6 : Nat.Coprime d 6)
    (hH_16 : 4 ≤ H.factorization 2) (hU_cop2 : Nat.Coprime U 2)
    (hseed : ∀ p ∈ d.primeFactors, d * U ≡ p [MOD mNu 2 p])
    (heven : Even k → (2 : ℕ) = 2 ∧ d * U ≡ 1 [MOD 24] ∧ ((d * U) % 5 = 1 ∨ (d * U) % 5 = 4))
    (hk_large : d.primeFactors.card + 3 ≤ k) :
    Nonempty (LiftLocalOut d H U 2 k 2) := by
  set z := d * U
  set w := d.primeFactors.card
  have hd_odd : Odd d := Nat.coprime_two_right.mp (hd_cop6.coprime_dvd_right (by decide))
  have hU_odd : Odd U := Nat.coprime_two_right.mp hU_cop2
  have hz_odd : Odd z := hd_odd.mul hU_odd
  have hz4_cases : z % 4 = 1 ∨ z % 4 = 3 := by obtain ⟨m, hm⟩ := hz_odd; omega
  let b₀ : ℕ := if z % 4 = 1 then 5 else 3
  have hb0_lt : b₀ < 2 ^ 4 := by dsimp [b₀]; split_ifs <;> decide
  have hb0_cop : Nat.Coprime b₀ 2 := by dsimp [b₀]; split_ifs <;> decide
  have hb0_odd : Odd b₀ := Nat.coprime_two_right.mp hb0_cop
  have hb0_ne1 : b₀ ≠ 1 := by dsimp [b₀]; split_ifs <;> decide
  have hb0_mod4 : b₀ ≡ z [MOD 4] := by
    change b₀ % 4 = z % 4
    rcases hz4_cases with h | h <;> simp [b₀, h]
  have hb0_val : (b₀ ^ 2 - 1).factorization 2 = 3 := by
    dsimp [b₀]; split_ifs
    · have : (24 : ℕ).factorization 2 = 3 := by
        rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      exact this
    · have : (8 : ℕ).factorization 2 = 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      exact this
  have hd_mod4 : d ≡ b₀ ^ w [MOD 4] := by
    have hfac : ∀ p ∈ d.primeFactors, p ≡ b₀ [MOD 4] := fun p hp => by
      obtain ⟨hpp, hp2, _, _⟩ := prime_ge5_of_mem_d hd_cop6 hp
      exact ((hseed p hp).of_dvd (dvd_mNu_four (Or.inr rfl) hpp hp2)).symm.trans hb0_mod4.symm
    have hprod := Nat.ModEq.prod hfac
    rw [Nat.prod_primeFactors_of_squarefree hd_sf, prod_const] at hprod
    exact hprod
  have hpow4 : b₀ ^ (k - w) ≡ U [MOD 4] := by
    have hb0k : b₀ ^ k ≡ z [MOD 4] := by
      rcases hz4_cases with h1 | h3
      · have hb1 : b₀ ≡ 1 [MOD 4] := by simp [b₀, h1, Nat.ModEq]
        exact (by simpa using hb1.pow k : b₀ ^ k ≡ 1 [MOD 4]).trans
          (by change 1 % 4 = z % 4; omega)
      · have hk_odd : Odd k := by
          rw [← Nat.not_even_iff_odd]
          intro he
          have h24 := (heven he).2.1
          have h4 : z % 4 = 1 % 4 := h24.of_dvd (by decide : 4 ∣ 24)
          omega
        have hsq : b₀ ^ 2 ≡ 1 [MOD 4] := by simp [b₀, h3, Nat.ModEq]
        exact (pow_odd_modEq_self hk_odd hsq).trans hb0_mod4
    have hmul : d * b₀ ^ (k - w) ≡ d * U [MOD 4] :=
      (hd_mod4.mul_right _).trans (by rw [← pow_add, show w + (k - w) = k by omega]; exact hb0k)
    exact Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_right.mpr hd_odd).pow_right 2).symm hmul
  let a₂ : ℕ := if b₀ ^ (k - w) ≡ U [MOD 8] then b₀ else b₀ + 4
  have ha2_cop : Nat.Coprime a₂ 2 := by
    dsimp [a₂, b₀]; split_ifs <;> decide
  have ha2_z8 : ¬ (b₀ ^ (k - w) ≡ U [MOD 8]) → a₂ ≡ z [MOD 8] := by
    intro hneq
    by_contra hbad
    have hz8_eq : z ≡ b₀ [MOD 8] := by
      change z % 8 = b₀ % 8
      change ¬ (a₂ % 8 = z % 8) at hbad
      dsimp [a₂, b₀] at hbad ⊢
      rw [if_neg hneq] at hbad
      by_cases h1 : z % 4 = 1
      · simp only [h1, ↓reduceIte] at hbad ⊢; omega
      · have h3 : z % 4 = 3 := by omega
        simp only [h1, ↓reduceIte] at hbad ⊢; omega
    have hk_odd : Odd k := by
      rw [← Nat.not_even_iff_odd]
      intro he
      have h8 : z % 8 = 1 % 8 := (heven he).2.1.of_dvd (by decide : 8 ∣ 24)
      change z % 8 = b₀ % 8 at hz8_eq
      dsimp [b₀] at hz8_eq; split_ifs at hz8_eq <;> omega
    have hd_mod8 : d ≡ b₀ ^ w [MOD 8] := by
      have hfac : ∀ p ∈ d.primeFactors, p ≡ b₀ [MOD 8] := fun p hp => by
        obtain ⟨hpp, hp2, _, _⟩ := prime_ge5_of_mem_d hd_cop6 hp
        have hp_odd : Odd p := hpp.odd_of_ne_two hp2
        have hp4 : p ≡ b₀ [MOD 4] :=
          ((hseed p hp).of_dvd (dvd_mNu_four (Or.inr rfl) hpp hp2)).symm.trans hb0_mod4.symm
        by_contra hne8
        have hp8_alt : p % 8 = (b₀ + 4) % 8 := by
          change p % 4 = b₀ % 4 at hp4
          change ¬ (p % 8 = b₀ % 8) at hne8
          dsimp [b₀] at hp4 hne8 ⊢; split_ifs at hp4 hne8 ⊢ <;> omega
        have h16 : 16 ∣ p ^ 2 - 1 := by
          have hmod8 : p % 8 = 1 ∨ p % 8 = 7 := by
            dsimp [b₀] at hp8_alt; split_ifs at hp8_alt <;> omega
          have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
          have hq : (p ^ 2) % 16 = 1 := by
            have : (p % 16) % 8 = p % 8 := Nat.mod_mod_of_dvd p (by decide)
            have hlt16 : p % 16 < 16 := Nat.mod_lt p (by decide)
            rw [pow_two, Nat.mul_mod]
            rcases (by omega : p % 16 = 1 ∨ p % 16 = 7 ∨ p % 16 = 9 ∨ p % 16 = 15) with
              h | h | h | h <;> rw [h]
          omega
        have h8m : 8 ∣ mNu 2 p := by unfold mNu; obtain ⟨q, hq⟩ := h16; exact ⟨q, by omega⟩
        have hzp8 : z ≡ p [MOD 8] := (hseed p hp).of_dvd h8m
        exact hne8 (hzp8.symm.trans hz8_eq)
      have hprod := Nat.ModEq.prod hfac
      rw [Nat.prod_primeFactors_of_squarefree hd_sf, prod_const] at hprod
      exact hprod
    have hsq8 : b₀ ^ 2 ≡ 1 [MOD 8] := by dsimp [b₀]; split_ifs <;> decide
    have hmul8 : d * b₀ ^ (k - w) ≡ d * U [MOD 8] :=
      (hd_mod8.mul_right _).trans (by
        rw [← pow_add, show w + (k - w) = k by omega]
        exact (pow_odd_modEq_self hk_odd hsq8).trans hz8_eq.symm)
    exact hneq (Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_right.mpr hd_odd).pow_right 3).symm hmul8)
  have hmod8 : b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) ≡ U [MOD 8] := by
    by_cases h8 : b₀ ^ (k - w) ≡ U [MOD 8]
    · have ha2_eq : a₂ = b₀ := if_pos h8
      rw [ha2_eq, show b₀ * b₀ * b₀ * b₀ ^ (k - w - 3) = b₀ ^ (k - w) by
        rw [show b₀ * b₀ * b₀ = b₀ ^ 3 by ring, ← pow_add, show 3 + (k - w - 3) = k - w by omega]]
      exact h8
    · have ha2_eq : a₂ = b₀ + 4 := if_neg h8
      have hsplit : b₀ * b₀ * (b₀ + 4) * b₀ ^ (k - w - 3) =
          b₀ ^ (k - w) + 4 * (b₀ ^ (k - w - 1)) := by
        have h1 : b₀ * b₀ * b₀ * b₀ ^ (k - w - 3) = b₀ ^ (k - w) := by
          rw [show b₀ * b₀ * b₀ = b₀ ^ 3 by ring, ← pow_add, show 3 + (k - w - 3) = k - w by omega]
        have h2 : b₀ * b₀ * b₀ ^ (k - w - 3) = b₀ ^ (k - w - 1) := by
          rw [show b₀ * b₀ = b₀ ^ 2 by ring, ← pow_add, show 2 + (k - w - 3) = k - w - 1 by omega]
        calc b₀ * b₀ * (b₀ + 4) * b₀ ^ (k - w - 3)
            = b₀ * b₀ * b₀ * b₀ ^ (k - w - 3) + 4 * (b₀ * b₀ * b₀ ^ (k - w - 3)) := by ring
          _ = b₀ ^ (k - w) + 4 * b₀ ^ (k - w - 1) := by rw [h1, h2]
      rw [ha2_eq, hsplit]
      have hodd_pow : Odd (b₀ ^ (k - w - 1)) := hb0_odd.pow
      change (b₀ ^ (k - w) + 4 * b₀ ^ (k - w - 1)) % 8 = U % 8
      change b₀ ^ (k - w) % 4 = U % 4 at hpow4
      change ¬ (b₀ ^ (k - w) % 8 = U % 8) at h8
      obtain ⟨t, ht⟩ := hodd_pow
      omega
  let a₁ : ℕ := if b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) ≡ U [MOD 16] then b₀ else b₀ + 8
  have ha1_cop : Nat.Coprime a₁ 2 := by dsimp [a₁, b₀]; split_ifs <;> decide
  have ha1_mod8 : a₁ % 8 = b₀ % 8 := by dsimp [a₁]; split_ifs <;> omega
  have hmod16 : b₀ * a₁ * a₂ * b₀ ^ (k - w - 3) ≡ U [MOD 16] := by
    by_cases h16 : b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) ≡ U [MOD 16]
    · rw [show a₁ = b₀ from if_pos h16]; exact h16
    · rw [show a₁ = b₀ + 8 from if_neg h16]
      have hsplit : b₀ * (b₀ + 8) * a₂ * b₀ ^ (k - w - 3) =
          b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) + 8 * (b₀ * a₂ * b₀ ^ (k - w - 3)) := by ring
      rw [hsplit]
      have hodd_fac : Odd (b₀ * a₂ * b₀ ^ (k - w - 3)) :=
        (hb0_odd.mul (Nat.coprime_two_right.mp ha2_cop)).mul hb0_odd.pow
      change (b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) + 8 * (b₀ * a₂ * b₀ ^ (k - w - 3))) % 16 = U % 16
      change b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) % 8 = U % 8 at hmod8
      change ¬ (b₀ * b₀ * a₂ * b₀ ^ (k - w - 3) % 16 = U % 16) at h16
      obtain ⟨t, ht⟩ := hodd_fac
      omega
  have hperm_b0 : ∀ p : ℕ, p.Prime → p ≡ b₀ [MOD 8] →
      (mNu 2 p).factorization 2 ≤ H.factorization 2 ∧
      z ≡ p [MOD 2 ^ (mNu 2 p).factorization 2] := by
    intro p hp hp8
    have hp_odd : Odd p := by
      have hm2 : p % 2 = b₀ % 2 := hp8.of_dvd (by decide)
      rw [Nat.odd_iff, hm2]; exact Nat.odd_iff.mp hb0_odd
    have hvp : (p ^ 2 - 1).factorization 2 = 3 := by
      have := two_val_sq_sub_one_eq (p := p) hb0_odd (by dsimp [b₀]; split_ifs <;> decide)
        (by rw [hb0_val]; exact hp8)
      rwa [hb0_val] at this
    have hm2 : (mNu 2 p).factorization 2 = 2 := by
      rw [mNu_factorization_two (Or.inr rfl) hp_odd hp.one_lt, hvp]
    refine ⟨by omega, ?_⟩
    rw [hm2]
    exact hb0_mod4.symm.trans (hp8.symm.of_dvd (by decide))
  obtain ⟨hg_pos, hg_dvd, h2q, rLoc, hcart⟩ :=
    singleton_local_cart Nat.prime_two (by decide : 1 ≤ 4) hb0_lt hb0_cop hb0_ne1
  refine ⟨{
    eB := 4
    L := {b₀}
    gLoc := Nat.gcd (b₀ + 2 ^ 4 - 1) (2 ^ 4)
    dLoc := 2 ^ 4 / Nat.gcd (b₀ + 2 ^ 4 - 1) (2 ^ 4)
    rLoc := rLoc
    exclLoc := ∅
    c₀Loc := fun _ => b₀
    a₁Loc := fun _ => a₁
    a₂Loc := fun _ => a₂
    eB_pos := by decide
    eB_le_eH := hH_16
    L_nonempty := singleton_nonempty b₀
    L_lt := fun b hb => by rw [mem_singleton.mp hb]; exact hb0_lt
    L_coprime := fun b hb => by rw [mem_singleton.mp hb]; exact hb0_cop
    gLoc_pos := hg_pos
    gLoc_dvd := hg_dvd
    qLoc_dvd := h2q
    cart_spec := ⟨dvd_rfl, by simp⟩
    cart_iff := hcart
    c₀_coprime := fun _ _ => hb0_cop
    a₁_coprime := fun _ _ => ha1_cop
    a₂_coprime := fun _ _ => ha2_cop
    smallproduct := fun b hb => by rw [mem_singleton.mp hb]; exact hmod16.symm
    permit := fun b hb p hp hcl => by
      rw [mem_singleton.mp hb] at hcl
      rcases hcl with h | h | h | h
      · exact hperm_b0 p hp (h.of_dvd (by decide))
      · exact hperm_b0 p hp ((h.of_dvd (by decide)).trans ha1_mod8)
      · by_cases h8 : b₀ ^ (k - w) ≡ U [MOD 8]
        · have ha2_eq : a₂ = b₀ := if_pos h8
          rw [ha2_eq] at h
          exact hperm_b0 p hp (h.of_dvd (by decide))
        · have ha2_eq : a₂ = b₀ + 4 := if_neg h8
          have ha2_val : (a₂ ^ 2 - 1).factorization 2 = 4 := by
            rw [ha2_eq]; dsimp [b₀]; split_ifs
            · rw [show (5 + 4) ^ 2 - 1 = 2 ^ 4 * 5 by decide,
                Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
            · rw [show (3 + 4) ^ 2 - 1 = 2 ^ 4 * 3 by decide,
                Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
          have ha2_odd : Odd a₂ := Nat.coprime_two_right.mp ha2_cop
          have hp_odd : Odd p := by
            have hm2 : p % 2 = a₂ % 2 := h.of_dvd (by decide)
            rw [Nat.odd_iff, hm2]; exact Nat.odd_iff.mp ha2_odd
          have hvp : (p ^ 2 - 1).factorization 2 = 4 := by
            have := two_val_sq_sub_one_eq (p := p) ha2_odd
              (by rw [ha2_eq]; dsimp [b₀]; split_ifs <;> decide)
              (by rw [ha2_val]; exact h)
            rwa [ha2_val] at this
          have hm2 : (mNu 2 p).factorization 2 = 3 := by
            rw [mNu_factorization_two (Or.inr rfl) hp_odd hp.one_lt, hvp]
          refine ⟨by omega, ?_⟩
          rw [hm2]
          exact (ha2_z8 h8).symm.trans (h.symm.of_dvd (by decide))
      · exact hperm_b0 p hp ((h.of_dvd (pow_dvd_pow 2 hH_16)).of_dvd (by decide))
    eB_eq := by simp
    L_card_eq := by simp
    two_ord_spec := fun _ _ b hb => by
      rw [mem_singleton.mp hb]; exact ⟨rfl, rfl, ha1_mod8, rfl⟩
    three_spec := fun h => absurd h (by decide)
    five_spec := fun h => absurd h (by decide)
    large_spec := fun h => by omega
  }⟩

private lemma local_three {d H U ν k : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hd_sf : Squarefree d) (hd_cop6 : Nat.Coprime d 6)
    (hH_9 : 2 ≤ H.factorization 3) (hU_cop3 : Nat.Coprime U 3)
    (hseed : ∀ p ∈ d.primeFactors, d * U ≡ p [MOD mNu ν p])
    (heven : Even k → ν = 2 ∧ d * U ≡ 1 [MOD 24] ∧ ((d * U) % 5 = 1 ∨ (d * U) % 5 = 4))
    (hk_large : d.primeFactors.card + 3 ≤ k) :
    Nonempty (LiftLocalOut d H U ν k 3) := by
  set z := d * U
  set w := d.primeFactors.card
  have hd_cop3 : Nat.Coprime d 3 := hd_cop6.coprime_dvd_right (by decide)
  have hz_cop3 : Nat.Coprime z 3 := hd_cop3.mul_left hU_cop3
  have hz3_cases : z % 3 = 1 ∨ z % 3 = 2 := by
    have hnd : ¬ 3 ∣ z := (Nat.prime_three.coprime_iff_not_dvd.mp hz_cop3.symm)
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    have hnz : z % 3 ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    omega
  let b₀ : ℕ := if z % 3 = 1 then 4 else 2
  have hb0_lt : b₀ < 3 ^ 2 := by dsimp [b₀]; split_ifs <;> decide
  have hb0_cop : Nat.Coprime b₀ 3 := by dsimp [b₀]; split_ifs <;> decide
  have hb0_ne1 : b₀ ≠ 1 := by dsimp [b₀]; split_ifs <;> decide
  have hb0_mod3 : b₀ ≡ z [MOD 3] := by
    change b₀ % 3 = z % 3
    rcases hz3_cases with h | h <;> simp [b₀, h]
  have hd_mod3 : d ≡ b₀ ^ w [MOD 3] := by
    have hfac : ∀ p ∈ d.primeFactors, p ≡ b₀ [MOD 3] := fun p hp => by
      obtain ⟨hpp, hp2, hp3, _⟩ := prime_ge5_of_mem_d hd_cop6 hp
      exact ((hseed p hp).of_dvd (dvd_mNu_three hν hpp hp2 hp3)).symm.trans hb0_mod3.symm
    have hprod := Nat.ModEq.prod hfac
    rw [Nat.prod_primeFactors_of_squarefree hd_sf, prod_const] at hprod
    exact hprod
  have hpow3 : b₀ ^ (k - w) ≡ U [MOD 3] := by
    have hb0k : b₀ ^ k ≡ z [MOD 3] := by
      rcases hz3_cases with h1 | h2
      · have hb1 : b₀ ≡ 1 [MOD 3] := by simp [b₀, h1, Nat.ModEq]
        exact (by simpa using hb1.pow k : b₀ ^ k ≡ 1 [MOD 3]).trans
          (by change 1 % 3 = z % 3; omega)
      · have hk_odd : Odd k := by
          rw [← Nat.not_even_iff_odd]
          intro he
          have h3 : z % 3 = 1 % 3 := (heven he).2.1.of_dvd (by decide : 3 ∣ 24)
          omega
        have hsq : b₀ ^ 2 ≡ 1 [MOD 3] := by simp [b₀, h2, Nat.ModEq]
        exact (pow_odd_modEq_self hk_odd hsq).trans hb0_mod3
    have hmul : d * b₀ ^ (k - w) ≡ d * U [MOD 3] :=
      (hd_mod3.mul_right _).trans (by rw [← pow_add, show w + (k - w) = k by omega]; exact hb0k)
    exact Nat.ModEq.cancel_left_of_coprime hd_cop3.symm hmul
  have hbase_cop9 : Nat.Coprime (b₀ * b₀ ^ (k - w - 3)) 9 :=
    (hb0_cop.mul_left (hb0_cop.pow_left _)).pow_right 2
  obtain ⟨t, ht_lt, ht_mod9⟩ := modEq_inv_exists (by decide : 0 < 9) hbase_cop9 (b := U)
  have ht_mod3 : t % 3 = 1 := by
    have h1 : b₀ * b₀ ^ (k - w - 3) * t ≡ b₀ * b₀ ^ (k - w - 3) * 1 [MOD 3] := by
      have hb0_sq : b₀ ^ 2 ≡ 1 [MOD 3] := by dsimp [b₀]; split_ifs <;> decide
      have hsplit : b₀ ^ (k - w) = b₀ * b₀ ^ (k - w - 3) * b₀ ^ 2 := by
        rw [show b₀ * b₀ ^ (k - w - 3) * b₀ ^ 2 = b₀ ^ (1 + (k - w - 3) + 2) by
          rw [pow_add, pow_add, pow_one]]
        congr 1; omega
      exact (ht_mod9.of_dvd (by decide : 3 ∣ 9)).trans
        (hpow3.symm.trans (by rw [hsplit]; exact (Nat.ModEq.refl _).mul hb0_sq))
    have h2 := Nat.ModEq.cancel_left_of_coprime
      (hbase_cop9.coprime_dvd_right (by decide : 3 ∣ 9)).symm h1
    simpa [Nat.ModEq] using h2
  let a₁ : ℕ := if z % 3 = 1 then (if t = 1 then 4 else if t = 4 then 7 else 4)
                else (if t = 1 then 2 else if t = 4 then 2 else 5)
  let a₂ : ℕ := if z % 3 = 1 then (if t = 1 then 7 else if t = 4 then 7 else 4)
                else (if t = 1 then 5 else if t = 4 then 2 else 5)
  have ht_cases : t = 1 ∨ t = 4 ∨ t = 7 := by omega
  have ha12_prod : a₁ * a₂ ≡ t [MOD 9] := by
    by_cases h1 : z % 3 = 1
    · rcases ht_cases with rfl | rfl | rfl <;> simp [a₁, a₂, h1, Nat.ModEq]
    · rcases ht_cases with rfl | rfl | rfl <;> simp [a₁, a₂, h1, Nat.ModEq]
  have ha1_cop : Nat.Coprime a₁ 3 := by
    by_cases h1 : z % 3 = 1
    · rcases ht_cases with rfl | rfl | rfl <;> simp only [a₁, h1, ↓reduceIte] <;> decide
    · rcases ht_cases with rfl | rfl | rfl <;> simp only [a₁, h1, ↓reduceIte] <;> decide
  have ha2_cop : Nat.Coprime a₂ 3 := by
    by_cases h1 : z % 3 = 1
    · rcases ht_cases with rfl | rfl | rfl <;> simp only [a₂, h1, ↓reduceIte] <;> decide
    · rcases ht_cases with rfl | rfl | rfl <;> simp only [a₂, h1, ↓reduceIte] <;> decide
  have hsmall : U ≡ b₀ * a₁ * a₂ * b₀ ^ (k - w - 3) [MOD 9] := by
    have hrearr : b₀ * a₁ * a₂ * b₀ ^ (k - w - 3) = (b₀ * b₀ ^ (k - w - 3)) * (a₁ * a₂) := by ring
    rw [hrearr]
    exact ht_mod9.symm.trans ((Nat.ModEq.refl _).mul ha12_prod.symm)
  have hperm_x : ∀ x : ℕ, (z % 3 = 1 → x = 4 ∨ x = 7) → (z % 3 = 2 → x = 2 ∨ x = 5) →
      ∀ p : ℕ, p.Prime → p ≡ x [MOD 9] →
      (mNu ν p).factorization 3 ≤ H.factorization 3 ∧
      z ≡ p [MOD 3 ^ (mNu ν p).factorization 3] := by
    intro x hx1 hx2 p hp hpx
    have hx_gt1 : 1 < x := by
      rcases hz3_cases with h | h
      · rcases hx1 h with rfl | rfl <;> decide
      · rcases hx2 h with rfl | rfl <;> decide
    have hx_val : (x ^ 2 - 1).factorization 3 = 1 := by
      rcases hz3_cases with h | h
      · rcases hx1 h with rfl | rfl
        · rw [show 4 ^ 2 - 1 = 3 ^ 1 * 5 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
        · rw [show 7 ^ 2 - 1 = 3 ^ 1 * 16 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      · rcases hx2 h with rfl | rfl
        · rw [show 2 ^ 2 - 1 = 3 ^ 1 by decide,
            Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
        · rw [show 5 ^ 2 - 1 = 3 ^ 1 * 8 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hx_mod3 : z ≡ x [MOD 3] := by
      change z % 3 = x % 3
      rcases hz3_cases with h | h
      · rcases hx1 h with rfl | rfl <;> omega
      · rcases hx2 h with rfl | rfl <;> omega
    have hvp : (p ^ 2 - 1).factorization 3 = 1 := by
      have := odd_prime_val_sq_sub_one_eq (p := p) Nat.prime_three hx_gt1
        (by rw [hx_val]; exact hpx)
      rwa [hx_val] at this
    have hle := mNu_factorization_le_sq_sub_one hν hp (by decide : 3 ≠ 2)
    have hle1 : (mNu ν p).factorization 3 ≤ 1 := by omega
    refine ⟨by omega, ?_⟩
    exact (hx_mod3.trans (hpx.symm.of_dvd (by decide : 3 ∣ 9))).of_dvd
      (by simpa using pow_dvd_pow 3 hle1)
  obtain ⟨hg_pos, hg_dvd, h3q, rLoc, hcart⟩ :=
    singleton_local_cart Nat.prime_three (by decide : 1 ≤ 2) hb0_lt hb0_cop hb0_ne1
  refine ⟨{
    eB := 2
    L := {b₀}
    gLoc := Nat.gcd (b₀ + 3 ^ 2 - 1) (3 ^ 2)
    dLoc := 3 ^ 2 / Nat.gcd (b₀ + 3 ^ 2 - 1) (3 ^ 2)
    rLoc := rLoc
    exclLoc := ∅
    c₀Loc := fun _ => b₀
    a₁Loc := fun _ => a₁
    a₂Loc := fun _ => a₂
    eB_pos := by decide
    eB_le_eH := hH_9
    L_nonempty := singleton_nonempty b₀
    L_lt := fun b hb => by rw [mem_singleton.mp hb]; exact hb0_lt
    L_coprime := fun b hb => by rw [mem_singleton.mp hb]; exact hb0_cop
    gLoc_pos := hg_pos
    gLoc_dvd := hg_dvd
    qLoc_dvd := h3q
    cart_spec := ⟨dvd_rfl, by simp⟩
    cart_iff := hcart
    c₀_coprime := fun _ _ => hb0_cop
    a₁_coprime := fun _ _ => ha1_cop
    a₂_coprime := fun _ _ => ha2_cop
    smallproduct := fun b hb => by rw [mem_singleton.mp hb]; exact hsmall
    permit := fun b hb p hp hcl => by
      rw [mem_singleton.mp hb] at hcl
      rcases hcl with h | h | h | h
      · exact hperm_x b₀ (fun h1 => Or.inl (by simp [b₀, h1]))
          (fun h2 => Or.inl (by simp [b₀, h2])) p hp h
      · exact hperm_x a₁
          (fun h1 => by rcases ht_cases with rfl | rfl | rfl <;> simp [a₁, h1])
          (fun h2 => by rcases ht_cases with rfl | rfl | rfl <;> simp [a₁, h2]) p hp h
      · exact hperm_x a₂
          (fun h1 => by rcases ht_cases with rfl | rfl | rfl <;> simp [a₂, h1])
          (fun h2 => by rcases ht_cases with rfl | rfl | rfl <;> simp [a₂, h2]) p hp h
      · exact hperm_x b₀ (fun h1 => Or.inl (by simp [b₀, h1]))
          (fun h2 => Or.inl (by simp [b₀, h2])) p hp (h.of_dvd (pow_dvd_pow 3 hH_9))
    eB_eq := by simp
    L_card_eq := by simp
    two_ord_spec := fun h => absurd h (by decide)
    three_spec := fun _ b hb x hx => by
      rw [mem_singleton.mp hb] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine ⟨fun h => by change z % 3 = 1 at h; simp only [b₀, h, ↓reduceIte]; decide, fun h => ?_⟩
        change z % 3 = 2 at h
        have h1 : z % 3 ≠ 1 := by omega
        simp only [b₀, h1, ↓reduceIte]; decide
      · refine ⟨fun h => by change z % 3 = 1 at h; simp only [b₀, h, ↓reduceIte]; decide, fun h => ?_⟩
        change z % 3 = 2 at h
        have h1 : z % 3 ≠ 1 := by omega
        simp only [b₀, h1, ↓reduceIte]; decide
      · refine ⟨fun h => by change z % 3 = 1 at h; rcases ht_cases with rfl | rfl | rfl <;> simp only [a₁, h, ↓reduceIte] <;> decide, fun h => ?_⟩
        change z % 3 = 2 at h
        have h1 : z % 3 ≠ 1 := by omega
        rcases ht_cases with rfl | rfl | rfl <;> simp only [a₁, h1, ↓reduceIte] <;> decide
      · refine ⟨fun h => by change z % 3 = 1 at h; rcases ht_cases with rfl | rfl | rfl <;> simp only [a₂, h, ↓reduceIte] <;> decide, fun h => ?_⟩
        change z % 3 = 2 at h
        have h1 : z % 3 ≠ 1 := by omega
        rcases ht_cases with rfl | rfl | rfl <;> simp only [a₂, h1, ↓reduceIte] <;> decide
    five_spec := fun h => absurd h (by decide)
    large_spec := fun h => by omega
  }⟩

private lemma local_five {d H U ν k : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hd_sf : Squarefree d) (hd_cop6 : Nat.Coprime d 6)
    (hH_25 : 2 ≤ H.factorization 5) (hU_cop5 : Nat.Coprime U 5)
    (hseed : ∀ p ∈ d.primeFactors, d * U ≡ p [MOD mNu ν p])
    (heven : Even k → ν = 2 ∧ d * U ≡ 1 [MOD 24] ∧ ((d * U) % 5 = 1 ∨ (d * U) % 5 = 4))
    (hfive : 5 ∣ d → ((d / 5) * U) % 5 = 1 ∨ ((d / 5) * U) % 5 = 4)
    (hk_large : d.primeFactors.card + 3 ≤ k) :
    Nonempty (LiftLocalOut d H U ν k 5) := by
  classical
  set z := d * U
  set w := d.primeFactors.card
  have hU_nz : U % 5 ≠ 0 := fun h0 =>
    (Nat.prime_five.coprime_iff_not_dvd.mp hU_cop5.symm) (Nat.dvd_of_mod_eq_zero h0)
  let cond : Prop := (U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - w)
  have hz_sq_of_not_cond : ¬ cond → z % 5 = 1 ∨ z % 5 = 4 := by
    intro hnc
    by_cases h5d : 5 ∣ d
    · exfalso
      have h5_mem : 5 ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5d, hd_sf.ne_zero⟩
      have hk_odd : Odd k := by
        rw [← Nat.not_even_iff_odd]
        intro he
        have hz14 := (heven he).2.2
        have h5z : 5 ∣ z := dvd_mul_of_dvd_left h5d U
        omega
      have hother : ∀ p ∈ d.primeFactors.erase 5, p % 5 = 2 ∨ p % 5 = 3 := by
        intro p hp
        obtain ⟨hp5, hp_mem⟩ := mem_erase.mp hp
        obtain ⟨hpp, hp2, _, _⟩ := prime_ge5_of_mem_d hd_cop6 hp_mem
        have hnd5 : ¬ 5 ∣ p := fun hd => hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hpp).mp hd).symm
        have hlt5 : p % 5 < 5 := Nat.mod_lt p (by decide)
        have hnz5 : p % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
        by_contra hbad
        have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by omega
        have h5sq : 5 ∣ p ^ 2 - 1 := by
          have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
          have hsq : (p ^ 2) % 5 = 1 := by
            rw [pow_two, Nat.mul_mod]; rcases hp14 with h | h <;> rw [h]
          omega
        have h5m := dvd_mNu_of_dvd_sq_sub_one hν hpp hp2 Nat.prime_five (by decide) h5sq
        have hzp5 : z ≡ p [MOD 5] := (hseed p hp_mem).of_dvd h5m
        have h5z : 5 ∣ z := dvd_mul_of_dvd_left h5d U
        exact hnd5 (Nat.modEq_zero_iff_dvd.mp (hzp5.symm.trans (Nat.modEq_zero_iff_dvd.mpr h5z)))
      have hd5_eq : d / 5 = ∏ p ∈ d.primeFactors.erase 5, p := by
        have hprod := Nat.prod_primeFactors_of_squarefree hd_sf
        rw [← Finset.mul_prod_erase _ _ h5_mem] at hprod
        exact Nat.div_eq_of_eq_mul_right (by decide) hprod.symm
      have hd5_sq : ((d / 5) % 5 = 1 ∨ (d / 5) % 5 = 4) ↔ Even (w - 1) := by
        rw [hd5_eq, prod_nonsq5 hother, card_erase_of_mem h5_mem]
      have hd5_nz : (d / 5) % 5 ≠ 0 := by
        intro h0
        have h25 : 5 * 5 ∣ d := by
          have := Nat.dvd_of_mod_eq_zero h0
          rw [← Nat.mul_div_cancel' h5d]
          exact mul_dvd_mul_left 5 this
        exact absurd (hd_sf 5 h25) (by decide)
      have h5U := hfive h5d
      rw [isSq5_mul hd5_nz hU_nz, hd5_sq] at h5U
      apply hnc
      have hpar : Even (w - 1) ↔ Even (k - w) := by
        have hw1 : 1 ≤ w := card_pos.mpr ⟨5, h5_mem⟩
        obtain ⟨j, hj⟩ := hk_odd
        rw [Nat.even_iff, Nat.even_iff]; omega
      exact h5U.symm.trans hpar
    · have hz_nz : z % 5 ≠ 0 := fun h0 => by
        rcases Nat.prime_five.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hd | hU
        · exact h5d hd
        · exact hU_nz (Nat.mod_eq_zero_of_dvd hU)
      have hlt5 : z % 5 < 5 := Nat.mod_lt z (by decide)
      by_contra hbad
      have hz23 : z % 5 = 2 ∨ z % 5 = 3 := by omega
      have hk_odd : Odd k := by
        rw [← Nat.not_even_iff_odd]
        intro he
        have := (heven he).2.2
        omega
      have hall : ∀ p ∈ d.primeFactors, p % 5 = 2 ∨ p % 5 = 3 := by
        intro p hp
        obtain ⟨hpp, hp2, _, _⟩ := prime_ge5_of_mem_d hd_cop6 hp
        have hnd5 : ¬ 5 ∣ p := fun hd => h5d (hd.trans (Nat.dvd_of_mem_primeFactors hp))
        have hltp : p % 5 < 5 := Nat.mod_lt p (by decide)
        have hnzp : p % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
        by_contra hbadp
        have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by omega
        have h5sq : 5 ∣ p ^ 2 - 1 := by
          have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
          have hsq : (p ^ 2) % 5 = 1 := by
            rw [pow_two, Nat.mul_mod]; rcases hp14 with h | h <;> rw [h]
          omega
        have h5m := dvd_mNu_of_dvd_sq_sub_one hν hpp hp2 Nat.prime_five (by decide) h5sq
        have hzp5 : z % 5 = p % 5 := (hseed p hp).of_dvd h5m
        omega
      have hd_sq : (d % 5 = 1 ∨ d % 5 = 4) ↔ Even w := by
        have hprod := prod_nonsq5 hall
        rwa [Nat.prod_primeFactors_of_squarefree hd_sf] at hprod
      have hd_nz : d % 5 ≠ 0 := fun h0 => h5d (Nat.dvd_of_mod_eq_zero h0)
      have hnot_zsq : ¬ (z % 5 = 1 ∨ z % 5 = 4) := by omega
      rw [show z = d * U from rfl, isSq5_mul hd_nz hU_nz, hd_sq] at hnot_zsq
      apply hnc
      have hpar : ¬ Even w ↔ Even (k - w) := by
        obtain ⟨j, hj⟩ := hk_odd
        rw [Nat.even_iff, Nat.even_iff]; omega
      change (U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - w)
      rw [← hpar]
      constructor
      · intro hU hw; exact hnot_zsq ⟨fun _ => hU, fun _ => hw⟩
      · intro hnw
        by_contra hnu
        exact hnot_zsq ⟨fun hw => absurd hw hnw, fun hU => absurd hU hnu⟩
  let c₀ : ℕ := if cond then 2 else if z % 5 = 1 then 6 else 9
  have hc0_cop : Nat.Coprime c₀ 5 := by dsimp [c₀]; split_ifs <;> decide
  have hbase_cop25 : Nat.Coprime (c₀ * 2 ^ (k - w - 3)) 25 :=
    (hc0_cop.mul_left ((by decide : Nat.Coprime 2 5).pow_left _)).pow_right 2
  obtain ⟨t, _, ht_mod25⟩ := modEq_inv_exists (by decide : 0 < 25) hbase_cop25 (b := U)
  have ht_sq5 : t % 5 = 1 ∨ t % 5 = 4 := by
    have hbase_nz : (c₀ * 2 ^ (k - w - 3)) % 5 ≠ 0 := fun h0 =>
      (Nat.prime_five.coprime_iff_not_dvd.mp
        (hbase_cop25.coprime_dvd_right (by decide : 5 ∣ 25)).symm) (Nat.dvd_of_mod_eq_zero h0)
    have ht_nz : t % 5 ≠ 0 := fun h0 => by
      have h5t : 5 ∣ t := Nat.dvd_of_mod_eq_zero h0
      have h5U : 5 ∣ U := Nat.modEq_zero_iff_dvd.mp
        ((ht_mod25.of_dvd (by decide : 5 ∣ 25)).symm.trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h5t _)))
      exact hU_nz (Nat.mod_eq_zero_of_dvd h5U)
    have h5mod : ((c₀ * 2 ^ (k - w - 3)) * t) % 5 = U % 5 := ht_mod25.of_dvd (by decide : 5 ∣ 25)
    have hbase_sq : ((c₀ * 2 ^ (k - w - 3)) % 5 = 1 ∨ (c₀ * 2 ^ (k - w - 3)) % 5 = 4) ↔
        (U % 5 = 1 ∨ U % 5 = 4) := by
      have hc0_nz : c₀ % 5 ≠ 0 := by dsimp [c₀]; split_ifs <;> decide
      have h2_nz : (2 ^ (k - w - 3)) % 5 ≠ 0 := fun h0 => by
        have := Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0); omega
      rw [isSq5_mul hc0_nz h2_nz, isSq5_two_pow]
      have hpar : Even (k - w - 3) ↔ ¬ Even (k - w) := by
        rw [Nat.even_iff, Nat.even_iff]; omega
      by_cases hc : cond
      · have hc0_eq : c₀ = 2 := if_pos hc
        rw [hc0_eq, hpar]
        have h2not : ¬ (2 % 5 = 1 ∨ 2 % 5 = 4) := by decide
        have hc' : (U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - w) := hc
        constructor
        · intro h1; exact hc'.mpr (by_contra fun hne => h2not (h1.mpr hne))
        · intro hU; exact ⟨fun h2 => absurd h2 h2not, fun hne => absurd (hc'.mp hU) hne⟩
      · have hc0_sq : c₀ % 5 = 1 ∨ c₀ % 5 = 4 := by
          dsimp [c₀]; rw [if_neg hc]; split_ifs <;> decide
        rw [hpar]
        have hc' : ¬ ((U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - w)) := hc
        constructor
        · intro h1
          have hne : ¬ Even (k - w) := h1.mp hc0_sq
          by_contra hnu
          exact hc' ⟨fun hu => absurd hu hnu, fun he => absurd he hne⟩
        · intro hU
          have hne : ¬ Even (k - w) := fun he => hc' ⟨fun _ => he, fun _ => hU⟩
          exact ⟨fun _ => hne, fun _ => hc0_sq⟩
    have hmul_sq := isSq5_mul hbase_nz ht_nz
    rw [h5mod, hbase_sq] at hmul_sq
    by_cases hU : U % 5 = 1 ∨ U % 5 = 4
    · exact (hmul_sq.mp hU).mp hU
    · by_contra ht_not
      exact hU (hmul_sq.mpr ⟨fun hu => absurd hu hU, fun ht' => absurd ht' ht_not⟩)
  let a₂ : ℕ := (t * 13) % 25
  have ha2_mod5 : a₂ % 5 = 2 ∨ a₂ % 5 = 3 := by
    have h1 : a₂ % 5 = (t * 13) % 5 := Nat.mod_mod_of_dvd (t * 13) (by decide : 5 ∣ 25)
    rw [h1, Nat.mul_mod]
    rcases ht_sq5 with h | h <;> rw [h] <;> decide
  have ha2_cop : Nat.Coprime a₂ 5 := by
    rw [Nat.coprime_comm, Nat.prime_five.coprime_iff_not_dvd]
    intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hsmall : U ≡ c₀ * 2 * a₂ * 2 ^ (k - w - 3) [MOD 25] := by
    have h2a2 : 2 * a₂ ≡ t [MOD 25] := by
      have h1 : 2 * a₂ ≡ 2 * (t * 13) [MOD 25] := (Nat.ModEq.refl 2).mul (Nat.mod_modEq (t * 13) 25)
      have h2 : 2 * (t * 13) = 26 * t := by ring
      have h3 : 26 * t ≡ t [MOD 25] := by
        simpa using (show 26 ≡ 1 [MOD 25] by decide).mul_right t
      exact h1.trans (by rw [h2]; exact h3)
    have hrearr : c₀ * 2 * a₂ * 2 ^ (k - w - 3) = (c₀ * 2 ^ (k - w - 3)) * (2 * a₂) := by ring
    rw [hrearr]
    exact ht_mod25.symm.trans ((Nat.ModEq.refl _).mul h2a2.symm)
  have hperm_nonsq : ∀ x : ℕ, (x % 5 = 2 ∨ x % 5 = 3) →
      ∀ p : ℕ, p.Prime → p ≡ x [MOD 25] →
      (mNu ν p).factorization 5 ≤ H.factorization 5 ∧
      z ≡ p [MOD 5 ^ (mNu ν p).factorization 5] := by
    intro x hx p hp hpx
    have hp5 : p % 5 = x % 5 := hpx.of_dvd (by decide : 5 ∣ 25)
    have hnd5 : ¬ 5 ∣ p ^ 2 - 1 := by
      intro hd
      have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      have hsq : (p ^ 2) % 5 = (p % 5 * (p % 5)) % 5 := by rw [pow_two, Nat.mul_mod]
      have h0 : (p ^ 2 - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
      rcases hx with h | h <;> rw [h] at hp5 <;> rw [hp5] at hsq <;> omega
    have hvp0 : (p ^ 2 - 1).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd5
    have hle := mNu_factorization_le_sq_sub_one hν hp (by decide : 5 ≠ 2)
    have hm0 : (mNu ν p).factorization 5 = 0 := by omega
    rw [hm0, pow_zero]
    exact ⟨Nat.zero_le _, Nat.modEq_one⟩
  obtain ⟨hg_pos, hg_dvd, h5q, rLoc, hcart⟩ :=
    singleton_local_cart Nat.prime_five (by decide : 1 ≤ 2) (by decide : 2 < 5 ^ 2) (by decide) (by decide)
  refine ⟨{
    eB := 2
    L := {2}
    gLoc := Nat.gcd (2 + 5 ^ 2 - 1) (5 ^ 2)
    dLoc := 5 ^ 2 / Nat.gcd (2 + 5 ^ 2 - 1) (5 ^ 2)
    rLoc := rLoc
    exclLoc := ∅
    c₀Loc := fun _ => c₀
    a₁Loc := fun _ => 2
    a₂Loc := fun _ => a₂
    eB_pos := by decide
    eB_le_eH := hH_25
    L_nonempty := singleton_nonempty 2
    L_lt := fun b hb => by rw [mem_singleton.mp hb]; decide
    L_coprime := fun b hb => by rw [mem_singleton.mp hb]; decide
    gLoc_pos := hg_pos
    gLoc_dvd := hg_dvd
    qLoc_dvd := h5q
    cart_spec := ⟨dvd_rfl, by simp⟩
    cart_iff := hcart
    c₀_coprime := fun _ _ => hc0_cop
    a₁_coprime := fun _ _ => by decide
    a₂_coprime := fun _ _ => ha2_cop
    smallproduct := fun b hb => by rw [mem_singleton.mp hb]; exact hsmall
    permit := fun b hb p hp hcl => by
      rw [mem_singleton.mp hb] at hcl
      rcases hcl with h | h | h | h
      · exact hperm_nonsq 2 (Or.inl rfl) p hp h
      · exact hperm_nonsq 2 (Or.inl rfl) p hp h
      · exact hperm_nonsq a₂ ha2_mod5 p hp h
      · have hp25 : p ≡ c₀ [MOD 25] := h.of_dvd (pow_dvd_pow 5 hH_25)
        by_cases hc : cond
        · have hc0_eq : c₀ = 2 := if_pos hc
          rw [hc0_eq] at hp25
          exact hperm_nonsq 2 (Or.inl rfl) p hp hp25
        · have hz14 := hz_sq_of_not_cond hc
          have hc0_gt1 : 1 < c₀ := by dsimp [c₀]; rw [if_neg hc]; split_ifs <;> decide
          have hc0_val : (c₀ ^ 2 - 1).factorization 5 = 1 := by
            dsimp [c₀]; rw [if_neg hc]; split_ifs
            · rw [show 6 ^ 2 - 1 = 5 ^ 1 * 7 by decide,
                Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                Nat.prime_five.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
            · rw [show 9 ^ 2 - 1 = 5 ^ 1 * 16 by decide,
                Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                Nat.prime_five.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
          have hvp : (p ^ 2 - 1).factorization 5 = 1 := by
            have := odd_prime_val_sq_sub_one_eq (p := p) Nat.prime_five hc0_gt1
              (by rw [hc0_val]; exact hp25)
            rwa [hc0_val] at this
          have hle := mNu_factorization_le_sq_sub_one hν hp (by decide : 5 ≠ 2)
          have hle1 : (mNu ν p).factorization 5 ≤ 1 := by omega
          have hz_c0 : z ≡ c₀ [MOD 5] := by
            change z % 5 = c₀ % 5
            dsimp [c₀]; rw [if_neg hc]
            rcases hz14 with h | h <;> simp [h]
          refine ⟨by omega, ?_⟩
          exact (hz_c0.trans (hp25.symm.of_dvd (by decide : 5 ∣ 25))).of_dvd
            (by simpa using pow_dvd_pow 5 hle1)
    eB_eq := by simp
    L_card_eq := by simp
    two_ord_spec := fun h => absurd h (by decide)
    three_spec := fun h => absurd h (by decide)
    five_spec := fun _ b hb => by
      rw [mem_singleton.mp hb]; exact ⟨rfl, rfl, ha2_mod5, rfl⟩
    large_spec := fun h => by omega
  }⟩

private lemma local_large_prime {d H U ν k ℓ : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hℓ : ℓ.Prime) (hℓ7 : 7 ≤ ℓ)
    (hH_ℓ : 1 ≤ H.factorization ℓ) (hU_cop : Nat.Coprime U ℓ) :
    Nonempty (LiftLocalOut d H U ν k ℓ) := by
  classical
  set w := d.primeFactors.card
  let L : Finset ℕ := Finset.Icc 2 (ℓ - 2)
  have hL_card : L.card = ℓ - 3 := by simp [L]; omega
  have hL_spec : ∀ x ∈ L, x < ℓ ∧ Nat.Coprime x ℓ ∧ 2 ≤ x ∧ x ≤ ℓ - 2 := by
    intro x hx
    obtain ⟨h2x, hxℓ⟩ := Finset.mem_Icc.mp hx
    have hcop : Nat.Coprime x ℓ :=
      (hℓ.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by omega) hd; omega).symm
    exact ⟨by omega, hcop, h2x, hxℓ⟩
  have h2L : 2 ∈ L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hex_pair : ∀ b ∈ L, ∃ a₁ ∈ L, ∃ a₂ ∈ L,
      U ≡ 2 * a₁ * a₂ * b ^ (k - w - 3) [MOD ℓ] := by
    intro b hb
    have hbase_cop : Nat.Coprime (2 * b ^ (k - w - 3)) ℓ :=
      ((hL_spec 2 h2L).2.1).mul_left ((hL_spec b hb).2.1.pow_left _)
    let uU : (ZMod ℓ)ˣ := ZMod.unitOfCoprime U hU_cop
    let uB : (ZMod ℓ)ˣ := ZMod.unitOfCoprime (2 * b ^ (k - w - 3)) hbase_cop
    let T : (ZMod ℓ)ˣ := uU * uB⁻¹
    let A : Finset (ZMod ℓ)ˣ := (Finset.univ.erase (1 : (ZMod ℓ)ˣ)).erase (-1 : (ZMod ℓ)ˣ)
    have h1_ne_m1 : (1 : (ZMod ℓ)ˣ) ≠ -1 := by
      intro heq
      have hval := congrArg Units.val heq
      simp only [Units.val_one, Units.val_neg] at hval
      have h20 : ((2 : ℕ) : ZMod ℓ) = 0 := by
        have : (1 : ZMod ℓ) + 1 = 0 := by rw [← neg_eq_iff_add_eq_zero]; exact hval.symm
        simpa [one_add_one_eq_two] using this
      have hℓ2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h20
      have := Nat.le_of_dvd (by decide) hℓ2; omega
    have hcard_units : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
    have hA_card : A.card = ℓ - 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h1_ne_m1.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, hcard_units]
      omega
    let B : Finset (ZMod ℓ)ˣ := A.image (fun x => T * x⁻¹)
    have hB_card : B.card = ℓ - 3 := by
      rw [Finset.card_image_of_injOn, hA_card]
      intro x₁ _ x₂ _ heq
      have h1 : x₁⁻¹ = x₂⁻¹ := mul_left_cancel heq
      exact inv_injective h1
    have hinter : (A ∩ B).Nonempty := by
      have hle : (A ∪ B).card ≤ ℓ - 1 := by
        rw [← hcard_units]; exact card_le_univ _
      have hu := card_union_add_card_inter A B
      exact card_pos.mp (by omega)
    obtain ⟨x₁, hx₁⟩ := hinter
    obtain ⟨hx₁A, hx₁B⟩ := mem_inter.mp hx₁
    obtain ⟨x₂, hx₂A, hx₂_eq⟩ := mem_image.mp hx₁B
    have hmem_L : ∀ x ∈ A, (x : ZMod ℓ).val ∈ L := fun x hx => by
      have hne_m1 : x ≠ -1 := (mem_erase.mp hx).1
      have hne_1 : x ≠ 1 := (mem_erase.mp (mem_erase.mp hx).2).1
      have hlt : (x : ZMod ℓ).val < ℓ := ZMod.val_lt _
      have hne0 : (x : ZMod ℓ).val ≠ 0 := fun h0 => by
        have hz : (x : ZMod ℓ) = 0 := by rw [← ZMod.natCast_zmod_val (x : ZMod ℓ), h0]; simp
        exact Units.ne_zero x hz
      have hne1 : (x : ZMod ℓ).val ≠ 1 := fun h1 => hne_1 (Units.ext (by
        rw [← ZMod.natCast_zmod_val (x : ZMod ℓ), h1]; simp))
      have hneℓ1 : (x : ZMod ℓ).val ≠ ℓ - 1 := fun hℓ1 => hne_m1 (Units.ext (by
        rw [← ZMod.natCast_zmod_val (x : ZMod ℓ), hℓ1, Units.val_neg, Units.val_one]
        have : ((ℓ - 1 : ℕ) : ZMod ℓ) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod ℓ), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ ℓ),
            ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left this))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨(x₁ : ZMod ℓ).val, hmem_L x₁ hx₁A, (x₂ : ZMod ℓ).val, hmem_L x₂ hx₂A, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hprod_u : x₁ * x₂ = T := by rw [← hx₂_eq, mul_assoc, inv_mul_cancel, mul_one]
    have hprod_val : ((x₁ : ZMod ℓ).val : ZMod ℓ) * ((x₂ : ZMod ℓ).val : ZMod ℓ) = (T : ZMod ℓ) := by
      simp only [ZMod.natCast_zmod_val, ← Units.val_mul, hprod_u]
    have hrearr : ((2 * (x₁ : ZMod ℓ).val * (x₂ : ZMod ℓ).val * b ^ (k - w - 3) : ℕ) : ZMod ℓ) =
        ((2 * b ^ (k - w - 3) : ℕ) : ZMod ℓ) *
          (((x₁ : ZMod ℓ).val : ZMod ℓ) * ((x₂ : ZMod ℓ).val : ZMod ℓ)) := by
      push_cast; ring
    rw [hrearr, hprod_val]
    have hB : ((2 * b ^ (k - w - 3) : ℕ) : ZMod ℓ) = (uB : ZMod ℓ) := by simp [uB]
    have hU : (U : ZMod ℓ) = (uU : ZMod ℓ) := by simp [uU]
    rw [hB, hU, show (T : ZMod ℓ) = (uU : ZMod ℓ) * (uB⁻¹ : ZMod ℓ) by rfl,
      mul_comm (uB : ZMod ℓ), mul_assoc, inv_mul_cancel₀ (Units.ne_zero uB), mul_one]
  let a₁Loc : ℕ → ℕ := fun b => if hb : b ∈ L then (hex_pair b hb).choose else 2
  let a₂Loc : ℕ → ℕ := fun b => if hb : b ∈ L then (hex_pair b hb).choose_spec.2.choose else 2
  have ha₁_mem : ∀ b ∈ L, a₁Loc b ∈ L := fun b hb => by
    simp only [a₁Loc, hb, ↓reduceDIte]; exact (hex_pair b hb).choose_spec.1
  have ha₂_mem : ∀ b ∈ L, a₂Loc b ∈ L := fun b hb => by
    simp only [a₂Loc, hb, ↓reduceDIte]; exact (hex_pair b hb).choose_spec.2.choose_spec.1
  have hsmall : ∀ b ∈ L, U ≡ 2 * a₁Loc b * a₂Loc b * b ^ (k - w - 3) [MOD ℓ] := fun b hb => by
    simp only [a₁Loc, a₂Loc, hb, ↓reduceDIte]
    exact (hex_pair b hb).choose_spec.2.choose_spec.2
  have hperm_L : ∀ x ∈ L, ∀ p : ℕ, p.Prime → p ≡ x [MOD ℓ] →
      (mNu ν p).factorization ℓ ≤ H.factorization ℓ ∧
      d * U ≡ p [MOD ℓ ^ (mNu ν p).factorization ℓ] := by
    intro x hx p hp hpx
    obtain ⟨hx_lt, _, hx2, hxℓ⟩ := hL_spec x hx
    have hnd : ¬ ℓ ∣ p ^ 2 - 1 := by
      intro hd
      have hsq : p ^ 2 ≡ x ^ 2 [MOD ℓ] := hpx.pow 2
      have h1 : x ^ 2 ≡ 1 [MOD ℓ] :=
        hsq.symm.trans ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 p hp.pos)).mpr hd).symm
      have hx2_ge : 1 ≤ x ^ 2 := by nlinarith
      have hdiv : ℓ ∣ x ^ 2 - 1 := (Nat.modEq_iff_dvd' hx2_ge).mp h1.symm
      rw [← Williams.Local.prod_neighbors (by omega)] at hdiv
      rcases hℓ.dvd_mul.mp hdiv with h1' | h2'
      · have := Nat.le_of_dvd (by omega) h1'; omega
      · have := Nat.le_of_dvd (by omega) h2'; omega
    have hv0 : (p ^ 2 - 1).factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
    have hle := mNu_factorization_le_sq_sub_one hν hp (by omega : ℓ ≠ 2)
    have hm0 : (mNu ν p).factorization ℓ = 0 := by omega
    rw [hm0, pow_zero]
    exact ⟨Nat.zero_le _, Nat.modEq_one⟩
  have hcart : ∀ b < ℓ ^ 1, b ∈ L ↔
      let q := ℓ ^ 1 / 1
      Nat.gcd (b + ℓ ^ 1 - 1) (ℓ ^ 1) = 1 ∧
      let u := ((b + ℓ ^ 1 - 1) / 1) % q
      Nat.Coprime u ℓ ∧ u ≡ 0 [MOD 1] ∧ u ∉ ({ℓ - 2, ℓ - 1} : Finset ℕ) := by
    intro b hb
    simp only [pow_one, Nat.div_one, mem_insert, mem_singleton, not_or, L, Finset.mem_Icc] at hb ⊢
    constructor
    · rintro ⟨h2b, hbℓ⟩
      have hu : (b + ℓ - 1) % ℓ = b - 1 := by
        have heq : b + ℓ - 1 = (b - 1) + ℓ := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hcop_b1 : Nat.Coprime (b - 1) ℓ :=
        (hℓ.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by omega) hd; omega).symm
      refine ⟨?_, ?_, Nat.modEq_one, ?_, ?_⟩
      · rw [← Nat.coprime_iff_gcd_eq_one]
        exact (coprime_of_modEq hℓ (by rw [← hu]; exact (Nat.mod_modEq _ _).symm)).mpr hcop_b1
      · rwa [hu]
      · rw [hu]; omega
      · rw [hu]; omega
    · rintro ⟨hgcd, _, _, hne2, hne1⟩
      have hb_ne0 : b ≠ 0 := fun h0 => by
        subst h0; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hne1; exact hne1 rfl
      have hb_ne1 : b ≠ 1 := fun h1 => by
        subst h1
        rw [show 1 + ℓ - 1 = ℓ by omega, Nat.gcd_self] at hgcd
        omega
      have hu : (b + ℓ - 1) % ℓ = b - 1 := by
        have heq : b + ℓ - 1 = (b - 1) + ℓ := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hu] at hne2
      omega
  refine ⟨{
    eB := 1
    L := L
    gLoc := 1
    dLoc := 1
    rLoc := 0
    exclLoc := {ℓ - 2, ℓ - 1}
    c₀Loc := fun _ => 2
    a₁Loc := a₁Loc
    a₂Loc := a₂Loc
    eB_pos := le_rfl
    eB_le_eH := hH_ℓ
    L_nonempty := ⟨2, h2L⟩
    L_lt := fun b hb => by rw [pow_one]; exact (hL_spec b hb).1
    L_coprime := fun b hb => (hL_spec b hb).2.1
    gLoc_pos := by decide
    gLoc_dvd := one_dvd _
    qLoc_dvd := by simp
    cart_spec := ⟨one_dvd _, by
      calc ({ℓ - 2, ℓ - 1} : Finset ℕ).card ≤ ({ℓ - 1} : Finset ℕ).card + 1 := card_insert_le _ _
        _ = 2 := by simp⟩
    cart_iff := hcart
    c₀_coprime := fun _ _ => (hL_spec 2 h2L).2.1
    a₁_coprime := fun b hb => (hL_spec _ (ha₁_mem b hb)).2.1
    a₂_coprime := fun b hb => (hL_spec _ (ha₂_mem b hb)).2.1
    smallproduct := fun b hb => by rw [pow_one]; exact hsmall b hb
    permit := fun b hb p hp hcl => by
      rcases hcl with h | h | h | h
      · exact hperm_L b hb p hp (by simpa using h)
      · exact hperm_L (a₁Loc b) (ha₁_mem b hb) p hp (by simpa using h)
      · exact hperm_L (a₂Loc b) (ha₂_mem b hb) p hp (by simpa using h)
      · exact hperm_L 2 h2L p hp (h.of_dvd (dvd_pow_self ℓ (by omega)))
    eB_eq := by
      have h2 : ℓ ≠ 2 := by omega
      have h3 : ℓ ≠ 3 := by omega
      have h5 : ℓ ≠ 5 := by omega
      simp [h2, h3, h5]
    L_card_eq := by simp [hL_card, hℓ7]
    two_ord_spec := fun h => by omega
    three_spec := fun h => by omega
    five_spec := fun h => by omega
    large_spec := fun _ b hb x hx => by
      have hxL : x ∈ L := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact hb
        · exact h2L
        · exact ha₁_mem b hb
        · exact ha₂_mem b hb
      obtain ⟨hlt, _, h2x, hxℓ⟩ := hL_spec x hxL
      rw [Nat.mod_eq_of_lt hlt]
      exact ⟨h2x, hxℓ⟩
  }⟩

/-- **Lemma 2.4 (`lem:classes`)**: Given squarefree `d` coprime to `6`, `H` divisible by
`16 * 9 * 25` and every `mNu ν p` (`p ∣ d`) with prime support `S`, unit `U mod H`, and `k ≥ ω(d) + 3`
satisfying `(2.5)`, `(2.7)`, `(2.8)` (and `z ≠ 1, v_2(z^2 - 1) ≤ v_2(H)` when `ν = 1`),
constructs a `LocalPrescription ν k` with `lp.d = d`, `lp.H = H`, `lp.S = S`,
`lp.B = 2^u * 9 * 25 * ∏_{ℓ ∈ S, ℓ ≥ 7} ℓ`, `lp.Ω.card = ∏_{ℓ ∈ S, ℓ ≥ 7} (ℓ - 3)`,
`lp.U b ≡ U [MOD H]`, and explicit local residue data at `2, 3, 5` and all `ℓ ≥ 7`. -/
theorem lemma_2_4 {d H U ν k : ℕ} {S : Finset ℕ}
    (hν : ν = 1 ∨ ν = 2)
    (hd_sf : Squarefree d) (hd_cop6 : Nat.Coprime d 6)
    (hH_pos : 0 < H) (hS_eq : S = H.primeFactors)
    (hH_16 : 16 ∣ H) (hH_9 : 9 ∣ H) (hH_25 : 25 ∣ H)
    (hd_sub : d.primeFactors ⊆ S)
    (hd_mNu : ∀ p ∈ d.primeFactors, mNu ν p ∣ H)
    (hU_cop : Nat.Coprime U H)
    (hseed : ∀ p ∈ d.primeFactors, d * U ≡ p [MOD mNu ν p])
    (heven : Even k → ν = 2 ∧ d * U ≡ 1 [MOD 24] ∧ ((d * U) % 5 = 1 ∨ (d * U) % 5 = 4))
    (hfive : 5 ∣ d → ((d / 5) * U) % 5 = 1 ∨ ((d / 5) * U) % 5 = 4)
    (hν1 : ν = 1 → d * U ≠ 1 ∧ ((d * U) ^ 2 - 1).factorization 2 ≤ H.factorization 2)
    (hk_large : d.primeFactors.card + 3 ≤ k) :
    ∃ lp : LocalPrescription ν k,
      lp.d = d ∧ lp.H = H ∧ lp.S = S ∧
      lp.B = 2 ^ (if ν = 1 then ((d * U) ^ 2 - 1).factorization 2 else 4) * 9 * 25 *
        (∏ ℓ ∈ S.filter (7 ≤ ·), ℓ) ∧
      lp.Ω.card = ∏ ℓ ∈ S.filter (7 ≤ ·), (ℓ - 3) ∧
      (∀ b ∈ lp.Ω, lp.U b ≡ U [MOD H]) ∧
      (ν = 2 → ∀ b ∈ lp.Ω,
        let b₀ := if (d * U) % 4 = 1 then 5 else 3
        b % 16 = b₀ ∧ lp.c₀ b % 16 = b₀ ∧ lp.a₁ b % 8 = b₀ % 8 ∧
        lp.a₂ b % 16 = if b₀ ^ (k - d.primeFactors.card) ≡ U [MOD 8] then b₀ else b₀ + 4) ∧
      (∀ b ∈ lp.Ω, ∀ x, (x = b ∨ x = lp.c₀ b ∨ x = lp.a₁ b ∨ x = lp.a₂ b) →
        ((d * U) % 3 = 1 → x % 9 = 4 ∨ x % 9 = 7) ∧
        ((d * U) % 3 = 2 → x % 9 = 2 ∨ x % 9 = 5)) ∧
      (∀ b ∈ lp.Ω,
        b % 25 = 2 ∧ lp.a₁ b % 25 = 2 ∧ (lp.a₂ b % 5 = 2 ∨ lp.a₂ b % 5 = 3) ∧
        lp.c₀ b % 25 = if ((U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - d.primeFactors.card)) then 2
                       else if (d * U) % 5 = 1 then 6 else 9) ∧
      (∀ ℓ ∈ S, 7 ≤ ℓ → ∀ b ∈ lp.Ω,
        ∀ x, (x = b ∨ x = lp.c₀ b ∨ x = lp.a₁ b ∨ x = lp.a₂ b) →
          2 ≤ x % ℓ ∧ x % ℓ ≤ ℓ - 2) := by
  classical
  have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ =>
    Nat.prime_of_mem_primeFactors (hS_eq ▸ hℓ)
  have hH_v2 : 4 ≤ H.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hH_pos.ne').mp (by simpa using hH_16)
  have hH_v3 : 2 ≤ H.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hH_pos.ne').mp (by simpa using hH_9)
  have hH_v5 : 2 ≤ H.factorization 5 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization hH_pos.ne').mp (by simpa using hH_25)
  have h2S : 2 ∈ S := hS_eq ▸ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (by decide : 2 ∣ 16).trans hH_16, hH_pos.ne'⟩
  have h3S : 3 ∈ S := hS_eq ▸ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (by decide : 3 ∣ 9).trans hH_9, hH_pos.ne'⟩
  have h5S : 5 ∈ S := hS_eq ▸ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five, (by decide : 5 ∣ 25).trans hH_25, hH_pos.ne'⟩
  have hH_prod : H = ∏ ℓ ∈ S, ℓ ^ (H.factorization ℓ) := by
    rw [hS_eq]; exact (Nat.prod_factorization_pow_eq_self hH_pos.ne').symm
  have hlocal : ∀ ℓ ∈ S, Nonempty (LiftLocalOut d H U ν k ℓ) := by
    intro ℓ hℓ
    have hpr := hS_prime ℓ hℓ
    have hℓ_dvd_H : ℓ ∣ H := Nat.dvd_of_mem_primeFactors (hS_eq ▸ hℓ)
    have hU_copℓ : Nat.Coprime U ℓ := hU_cop.coprime_dvd_right hℓ_dvd_H
    by_cases h2 : ℓ = 2
    · subst h2
      rcases hν with rfl | rfl
      · exact local_two_full hd_sf hd_cop6 hU_copℓ hseed heven hk_large (hν1 rfl).1 (hν1 rfl).2
      · exact local_two_ord hd_sf hd_cop6 hH_v2 hU_copℓ hseed heven hk_large
    · by_cases h3 : ℓ = 3
      · subst h3
        exact local_three hν hd_sf hd_cop6 hH_v3 hU_copℓ hseed heven hk_large
      · by_cases h5 : ℓ = 5
        · subst h5
          exact local_five hν hd_sf hd_cop6 hH_v5 hU_copℓ hseed heven hfive hk_large
        · have h7 : 7 ≤ ℓ := by
            have := hpr.two_le
            have hne4 : ℓ ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
            have hne6 : ℓ ≠ 6 := fun h => by subst h; exact absurd hpr (by decide)
            omega
          have hv1 : 1 ≤ H.factorization ℓ := hpr.factorization_pos_of_dvd hH_pos.ne' hℓ_dvd_H
          exact local_large_prime hν hpr h7 hv1 hU_copℓ
  let loc (ℓ : ℕ) (hℓ : ℓ ∈ S) : LiftLocalOut d H U ν k ℓ := Classical.choice (hlocal ℓ hℓ)
  let eB (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).eB else 1
  let L (ℓ : ℕ) : Finset ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).L else {1}
  let gLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).gLoc else 1
  let dLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).dLoc else 1
  let rLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).rLoc else 0
  let exclLoc (ℓ : ℕ) : Finset ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).exclLoc else ∅
  let c₀Loc (ℓ b : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).c₀Loc b else 1
  let a₁Loc (ℓ b : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).a₁Loc b else 1
  let a₂Loc (ℓ b : ℕ) : ℕ := if hℓ : ℓ ∈ S then (loc ℓ hℓ).a₂Loc b else 1
  have heB_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : eB ℓ = (loc ℓ hℓ).eB := dif_pos hℓ
  have hL_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : L ℓ = (loc ℓ hℓ).L := dif_pos hℓ
  have hg_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : gLoc ℓ = (loc ℓ hℓ).gLoc := dif_pos hℓ
  have hd_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : dLoc ℓ = (loc ℓ hℓ).dLoc := dif_pos hℓ
  have hr_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : rLoc ℓ = (loc ℓ hℓ).rLoc := dif_pos hℓ
  have hex_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : exclLoc ℓ = (loc ℓ hℓ).exclLoc := dif_pos hℓ
  have hc₀_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) (b : ℕ) : c₀Loc ℓ b = (loc ℓ hℓ).c₀Loc b := dif_pos hℓ
  have ha₁_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) (b : ℕ) : a₁Loc ℓ b = (loc ℓ hℓ).a₁Loc b := dif_pos hℓ
  have ha₂_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) (b : ℕ) : a₂Loc ℓ b = (loc ℓ hℓ).a₂Loc b := dif_pos hℓ
  let P : PrimeByPrimeData ν k := {
    d := d
    S := S
    eB := eB
    eH := fun ℓ => H.factorization ℓ
    L := L
    gLoc := gLoc
    dLoc := dLoc
    rLoc := rLoc
    exclLoc := exclLoc
    ULoc := fun _ _ => U
    c₀Loc := c₀Loc
    a₁Loc := a₁Loc
    a₂Loc := a₂Loc
    d_sf := hd_sf
    d_cop6 := hd_cop6
    S_prime := hS_prime
    two_mem := h2S
    three_mem := h3S
    five_mem := h5S
    d_sub_S := hd_sub
    d_mNu_dvd := fun p hp => by rw [← hH_prod]; exact hd_mNu p hp
    eB_pos := fun ℓ hℓ => by rw [heB_eq ℓ hℓ]; exact (loc ℓ hℓ).eB_pos
    eB_le_eH := fun ℓ hℓ => by rw [heB_eq ℓ hℓ]; exact (loc ℓ hℓ).eB_le_eH
    L_nonempty := fun ℓ hℓ => by rw [hL_eq ℓ hℓ]; exact (loc ℓ hℓ).L_nonempty
    L_lt := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; rw [heB_eq ℓ hℓ]; exact (loc ℓ hℓ).L_lt b hb
    L_coprime := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ] at hb; exact (loc ℓ hℓ).L_coprime b hb
    gLoc_pos := fun ℓ hℓ => by rw [hg_eq ℓ hℓ]; exact (loc ℓ hℓ).gLoc_pos
    gLoc_dvd := fun ℓ hℓ => by rw [hg_eq ℓ hℓ, heB_eq ℓ hℓ]; exact (loc ℓ hℓ).gLoc_dvd
    qLoc_dvd := fun ℓ hℓ => by rw [hg_eq ℓ hℓ, heB_eq ℓ hℓ]; exact (loc ℓ hℓ).qLoc_dvd
    local_cart_spec := fun ℓ hℓ => by
      rw [hd_eq ℓ hℓ, hg_eq ℓ hℓ, heB_eq ℓ hℓ, hex_eq ℓ hℓ]; exact (loc ℓ hℓ).cart_spec
    local_cart_iff := fun ℓ hℓ b hb => by
      rw [hL_eq ℓ hℓ, heB_eq ℓ hℓ, hg_eq ℓ hℓ, hd_eq ℓ hℓ, hr_eq ℓ hℓ, hex_eq ℓ hℓ]
      rw [heB_eq ℓ hℓ] at hb
      exact (loc ℓ hℓ).cart_iff b hb
    ULoc_coprime := fun ℓ hℓ _ _ => hU_cop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (hS_eq ▸ hℓ))
    c₀Loc_coprime := fun ℓ hℓ b hb => by
      rw [hc₀_eq ℓ hℓ]; rw [hL_eq ℓ hℓ] at hb; exact (loc ℓ hℓ).c₀_coprime b hb
    a₁Loc_coprime := fun ℓ hℓ b hb => by
      rw [ha₁_eq ℓ hℓ]; rw [hL_eq ℓ hℓ] at hb; exact (loc ℓ hℓ).a₁_coprime b hb
    a₂Loc_coprime := fun ℓ hℓ b hb => by
      rw [ha₂_eq ℓ hℓ]; rw [hL_eq ℓ hℓ] at hb; exact (loc ℓ hℓ).a₂_coprime b hb
    k_large := hk_large
    seed_loc := fun p hp ℓ _ _ _ => (hseed p hp).of_dvd (Nat.ordProj_dvd (mNu ν p) ℓ)
    smallproduct_loc := fun ℓ hℓ b hb => by
      rw [hc₀_eq ℓ hℓ, ha₁_eq ℓ hℓ, ha₂_eq ℓ hℓ, heB_eq ℓ hℓ]
      rw [hL_eq ℓ hℓ] at hb
      exact (loc ℓ hℓ).smallproduct b hb
    permit_loc := fun ℓ hℓ b hb p hp hcl => by
      rw [hc₀_eq ℓ hℓ, ha₁_eq ℓ hℓ, ha₂_eq ℓ hℓ, heB_eq ℓ hℓ] at hcl
      rw [hL_eq ℓ hℓ] at hb
      exact (loc ℓ hℓ).permit b hb p hp hcl
  }
  obtain ⟨lp, hd_lp, hS_lp, hB_lp, hH_lp, hΩ_card, hΩ_loc, hU_loc, hc₀_loc, ha₁_loc, ha₂_loc⟩ :=
    crt_assemble P
  have hH_eq : lp.H = H := hH_lp.trans hH_prod.symm
  have hS_split : S = insert 2 (insert 3 (insert 5 (S.filter (7 ≤ ·)))) := by
    ext ℓ
    simp only [mem_insert, mem_filter]
    constructor
    · intro hℓ
      have hpr := hS_prime ℓ hℓ
      by_cases h2 : ℓ = 2
      · exact Or.inl h2
      · by_cases h3 : ℓ = 3
        · exact Or.inr (Or.inl h3)
        · by_cases h5 : ℓ = 5
          · exact Or.inr (Or.inr (Or.inl h5))
          · right; right; right
            refine ⟨hℓ, ?_⟩
            have := hpr.two_le
            have hne4 : ℓ ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
            have hne6 : ℓ ≠ 6 := fun h => by subst h; exact absurd hpr (by decide)
            omega
    · rintro (rfl | rfl | rfl | ⟨hℓ, _⟩) <;> assumption
  have hB_formula : lp.B = 2 ^ (if ν = 1 then ((d * U) ^ 2 - 1).factorization 2 else 4) *
      9 * 25 * ∏ ℓ ∈ S.filter (7 ≤ ·), ℓ := by
    rw [hB_lp, show P.S = S from rfl]
    change (∏ ℓ ∈ S, ℓ ^ eB ℓ) = _
    conv_lhs => rw [hS_split]
    rw [prod_insert (by simp), prod_insert (by simp), prod_insert (by simp)]
    have he2 : eB 2 = if ν = 1 then ((d * U) ^ 2 - 1).factorization 2 else 4 := by
      rw [heB_eq 2 h2S, (loc 2 h2S).eB_eq]; simp
    have he3 : eB 3 = 2 := by rw [heB_eq 3 h3S, (loc 3 h3S).eB_eq]; simp
    have he5 : eB 5 = 2 := by rw [heB_eq 5 h5S, (loc 5 h5S).eB_eq]; simp
    have hrest : (∏ ℓ ∈ S.filter (7 ≤ ·), ℓ ^ eB ℓ) = ∏ ℓ ∈ S.filter (7 ≤ ·), ℓ := by
      apply Finset.prod_congr rfl
      intro ℓ hℓ
      obtain ⟨hℓS, h7⟩ := mem_filter.mp hℓ
      rw [heB_eq ℓ hℓS, (loc ℓ hℓS).eB_eq]
      have h2 : ℓ ≠ 2 := by omega
      have h3 : ℓ ≠ 3 := by omega
      have h5 : ℓ ≠ 5 := by omega
      simp [h2, h3, h5]
    rw [he2, he3, he5, hrest]
    ring
  have hΩ_formula : lp.Ω.card = ∏ ℓ ∈ S.filter (7 ≤ ·), (ℓ - 3) := by
    rw [hΩ_card, show P.S = S from rfl]
    change (∏ ℓ ∈ S, (L ℓ).card) = _
    conv_lhs => rw [hS_split]
    rw [prod_insert (by simp), prod_insert (by simp), prod_insert (by simp)]
    have hc2 : (L 2).card = 1 := by rw [hL_eq 2 h2S, (loc 2 h2S).L_card_eq]; decide
    have hc3 : (L 3).card = 1 := by rw [hL_eq 3 h3S, (loc 3 h3S).L_card_eq]; decide
    have hc5 : (L 5).card = 1 := by rw [hL_eq 5 h5S, (loc 5 h5S).L_card_eq]; decide
    have hrest : (∏ ℓ ∈ S.filter (7 ≤ ·), (L ℓ).card) = ∏ ℓ ∈ S.filter (7 ≤ ·), (ℓ - 3) := by
      apply Finset.prod_congr rfl
      intro ℓ hℓ
      obtain ⟨hℓS, h7⟩ := mem_filter.mp hℓ
      rw [hL_eq ℓ hℓS, (loc ℓ hℓS).L_card_eq, if_pos h7]
    rw [hc2, hc3, hc5, hrest, one_mul, one_mul, one_mul]
  refine ⟨lp, hd_lp, hH_eq, hS_lp, hB_formula, hΩ_formula, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [hH_prod, modEq_prod_prime_pow_iff hS_prime]
    intro ℓ hℓ
    exact hU_loc b hb ℓ hℓ
  · intro hν2 b hb
    have he2 : eB 2 = 4 := by
      rw [heB_eq 2 h2S, (loc 2 h2S).eB_eq, hν2]; simp
    have hmem2 : b % 16 ∈ (loc 2 h2S).L := by
      have h1 : b % 2 ^ eB 2 ∈ L 2 := hΩ_loc b hb 2 h2S
      simpa [he2, hL_eq 2 h2S] using h1
    have hspec2 := (loc 2 h2S).two_ord_spec rfl hν2 (b % 16) hmem2
    have hb_eq : b % 16 = if (d * U) % 4 = 1 then 5 else 3 := hspec2.1
    have hc0_m : lp.c₀ b ≡ (loc 2 h2S).c₀Loc (b % 16) [MOD 16] := by
      have h1 : lp.c₀ b ≡ c₀Loc 2 (b % 2 ^ eB 2) [MOD 2 ^ H.factorization 2] := hc₀_loc b hb 2 h2S
      simpa [he2, hc₀_eq 2 h2S] using h1.of_dvd (pow_dvd_pow 2 hH_v2)
    have ha1_m : lp.a₁ b ≡ (loc 2 h2S).a₁Loc (b % 16) [MOD 16] := by
      have h1 : lp.a₁ b ≡ a₁Loc 2 (b % 2 ^ eB 2) [MOD 2 ^ eB 2] := ha₁_loc b hb 2 h2S
      simpa [he2, ha₁_eq 2 h2S] using h1
    have ha2_m : lp.a₂ b ≡ (loc 2 h2S).a₂Loc (b % 16) [MOD 16] := by
      have h1 : lp.a₂ b ≡ a₂Loc 2 (b % 2 ^ eB 2) [MOD 2 ^ eB 2] := ha₂_loc b hb 2 h2S
      simpa [he2, ha₂_eq 2 h2S] using h1
    have hb0_lt16 : (if (d * U) % 4 = 1 then 5 else 3) < 16 := by split_ifs <;> decide
    have ha2_lt16 : (if (if (d * U) % 4 = 1 then 5 else 3) ^ (k - d.primeFactors.card) ≡ U [MOD 8]
        then (if (d * U) % 4 = 1 then 5 else 3)
        else (if (d * U) % 4 = 1 then 5 else 3) + 4) < 16 := by split_ifs <;> decide
    refine ⟨hb_eq, ?_, ?_, ?_⟩
    · rw [hc0_m, hspec2.2.1, Nat.mod_eq_of_lt hb0_lt16]
    · have h8 : lp.a₁ b % 8 = (loc 2 h2S).a₁Loc (b % 16) % 8 := ha1_m.of_dvd (by decide)
      rw [h8, hspec2.2.2.1]
    · rw [ha2_m, hspec2.2.2.2, Nat.mod_eq_of_lt ha2_lt16]
  · intro b hb x hx
    have he3 : eB 3 = 2 := by rw [heB_eq 3 h3S, (loc 3 h3S).eB_eq]; simp
    have hmem3 : b % 9 ∈ (loc 3 h3S).L := by
      have h1 : b % 3 ^ eB 3 ∈ L 3 := hΩ_loc b hb 3 h3S
      simpa [he3, hL_eq 3 h3S] using h1
    rcases hx with hx | hx | hx | hx
    · rw [hx]
      have := (loc 3 h3S).three_spec rfl (b % 9) hmem3 (b % 9) (Or.inl rfl)
      simpa [Nat.mod_mod] using this
    · rw [hx]
      have hm : lp.c₀ b % 9 = (loc 3 h3S).c₀Loc (b % 9) % 9 := by
        have h1 : lp.c₀ b ≡ c₀Loc 3 (b % 3 ^ eB 3) [MOD 3 ^ H.factorization 3] := hc₀_loc b hb 3 h3S
        have h2 : lp.c₀ b ≡ (loc 3 h3S).c₀Loc (b % 9) [MOD 9] := by
          simpa [he3, hc₀_eq 3 h3S] using h1.of_dvd (pow_dvd_pow 3 hH_v3)
        exact h2
      rw [hm]
      exact (loc 3 h3S).three_spec rfl (b % 9) hmem3 _ (Or.inr (Or.inl rfl))
    · rw [hx]
      have hm : lp.a₁ b % 9 = (loc 3 h3S).a₁Loc (b % 9) % 9 := by
        have h1 : lp.a₁ b ≡ a₁Loc 3 (b % 3 ^ eB 3) [MOD 3 ^ eB 3] := ha₁_loc b hb 3 h3S
        have h2 : lp.a₁ b ≡ (loc 3 h3S).a₁Loc (b % 9) [MOD 9] := by
          simpa [he3, ha₁_eq 3 h3S] using h1
        exact h2
      rw [hm]
      exact (loc 3 h3S).three_spec rfl (b % 9) hmem3 _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hx]
      have hm : lp.a₂ b % 9 = (loc 3 h3S).a₂Loc (b % 9) % 9 := by
        have h1 : lp.a₂ b ≡ a₂Loc 3 (b % 3 ^ eB 3) [MOD 3 ^ eB 3] := ha₂_loc b hb 3 h3S
        have h2 : lp.a₂ b ≡ (loc 3 h3S).a₂Loc (b % 9) [MOD 9] := by
          simpa [he3, ha₂_eq 3 h3S] using h1
        exact h2
      rw [hm]
      exact (loc 3 h3S).three_spec rfl (b % 9) hmem3 _ (Or.inr (Or.inr (Or.inr rfl)))
  · intro b hb
    have he5 : eB 5 = 2 := by rw [heB_eq 5 h5S, (loc 5 h5S).eB_eq]; simp
    have hmem5 : b % 25 ∈ (loc 5 h5S).L := by
      have h1 : b % 5 ^ eB 5 ∈ L 5 := hΩ_loc b hb 5 h5S
      simpa [he5, hL_eq 5 h5S] using h1
    have hspec5 := (loc 5 h5S).five_spec rfl (b % 25) hmem5
    have hc0_m : lp.c₀ b % 25 = (loc 5 h5S).c₀Loc (b % 25) % 25 := by
      have h1 : lp.c₀ b ≡ c₀Loc 5 (b % 5 ^ eB 5) [MOD 5 ^ H.factorization 5] := hc₀_loc b hb 5 h5S
      have h2 : lp.c₀ b ≡ (loc 5 h5S).c₀Loc (b % 25) [MOD 25] := by
        simpa [he5, hc₀_eq 5 h5S] using h1.of_dvd (pow_dvd_pow 5 hH_v5)
      exact h2
    have ha1_m : lp.a₁ b % 25 = (loc 5 h5S).a₁Loc (b % 25) % 25 := by
      have h1 : lp.a₁ b ≡ a₁Loc 5 (b % 5 ^ eB 5) [MOD 5 ^ eB 5] := ha₁_loc b hb 5 h5S
      have h2 : lp.a₁ b ≡ (loc 5 h5S).a₁Loc (b % 25) [MOD 25] := by
        simpa [he5, ha₁_eq 5 h5S] using h1
      exact h2
    have ha2_m : lp.a₂ b % 5 = (loc 5 h5S).a₂Loc (b % 25) % 5 := by
      have h1 : lp.a₂ b ≡ a₂Loc 5 (b % 5 ^ eB 5) [MOD 5 ^ eB 5] := ha₂_loc b hb 5 h5S
      have h2 : lp.a₂ b ≡ (loc 5 h5S).a₂Loc (b % 25) [MOD 25] := by
        simpa [he5, ha₂_eq 5 h5S] using h1
      exact h2.of_dvd (by decide : 5 ∣ 25)
    have hc0_lt : (if ((U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - d.primeFactors.card)) then 2
                   else if (d * U) % 5 = 1 then 6 else 9) < 25 := by split_ifs <;> decide
    refine ⟨hspec5.1, ?_, ?_, ?_⟩
    · rw [ha1_m, hspec5.2.1]
    · rw [ha2_m]; exact hspec5.2.2.1
    · rw [hc0_m, hspec5.2.2.2, Nat.mod_eq_of_lt hc0_lt]
  · intro ℓ hℓ h7 b hb x hx
    have h2 : ℓ ≠ 2 := by omega
    have h3 : ℓ ≠ 3 := by omega
    have h5 : ℓ ≠ 5 := by omega
    have heℓ : eB ℓ = 1 := by rw [heB_eq ℓ hℓ, (loc ℓ hℓ).eB_eq]; simp [h2, h3, h5]
    have hmemℓ : b % ℓ ∈ (loc ℓ hℓ).L := by
      have h1 : b % ℓ ^ eB ℓ ∈ L ℓ := hΩ_loc b hb ℓ hℓ
      simpa [heℓ, hL_eq ℓ hℓ] using h1
    have hv1 : 1 ≤ H.factorization ℓ :=
      (hS_prime ℓ hℓ).factorization_pos_of_dvd hH_pos.ne' (Nat.dvd_of_mem_primeFactors (hS_eq ▸ hℓ))
    rcases hx with hx | hx | hx | hx
    · rw [hx]
      have := (loc ℓ hℓ).large_spec h7 (b % ℓ) hmemℓ (b % ℓ) (Or.inl rfl)
      simpa [Nat.mod_mod] using this
    · rw [hx]
      have hm : lp.c₀ b % ℓ = (loc ℓ hℓ).c₀Loc (b % ℓ) % ℓ := by
        have h1 : lp.c₀ b ≡ c₀Loc ℓ (b % ℓ ^ eB ℓ) [MOD ℓ ^ H.factorization ℓ] := hc₀_loc b hb ℓ hℓ
        have h2 : lp.c₀ b ≡ (loc ℓ hℓ).c₀Loc (b % ℓ) [MOD ℓ] := by
          simpa [heℓ, hc₀_eq ℓ hℓ] using h1.of_dvd (dvd_pow_self ℓ (by omega : H.factorization ℓ ≠ 0))
        exact h2
      rw [hm]
      exact (loc ℓ hℓ).large_spec h7 (b % ℓ) hmemℓ _ (Or.inr (Or.inl rfl))
    · rw [hx]
      have hm : lp.a₁ b % ℓ = (loc ℓ hℓ).a₁Loc (b % ℓ) % ℓ := by
        have h1 : lp.a₁ b ≡ a₁Loc ℓ (b % ℓ ^ eB ℓ) [MOD ℓ ^ eB ℓ] := ha₁_loc b hb ℓ hℓ
        have h2 : lp.a₁ b ≡ (loc ℓ hℓ).a₁Loc (b % ℓ) [MOD ℓ] := by
          simpa [heℓ, ha₁_eq ℓ hℓ] using h1
        exact h2
      rw [hm]
      exact (loc ℓ hℓ).large_spec h7 (b % ℓ) hmemℓ _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hx]
      have hm : lp.a₂ b % ℓ = (loc ℓ hℓ).a₂Loc (b % ℓ) % ℓ := by
        have h1 : lp.a₂ b ≡ a₂Loc ℓ (b % ℓ ^ eB ℓ) [MOD ℓ ^ eB ℓ] := ha₂_loc b hb ℓ hℓ
        have h2 : lp.a₂ b ≡ (loc ℓ hℓ).a₂Loc (b % ℓ) [MOD ℓ] := by
          simpa [heℓ, ha₂_eq ℓ hℓ] using h1
        exact h2
      rw [hm]
      exact (loc ℓ hℓ).large_spec h7 (b % ℓ) hmemℓ _ (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Theorem 2.5 (Arbitrary progressions) and Theorem 1.6 (Classification) -/

/-- The finite congruence admissibility criterion `(2.10)` of **Theorem 2.5**. -/
def AdmissibleNonunit (a m k ν : ℕ) : Prop :=
  let d := Nat.gcd a m
  Squarefree d ∧ Nat.Coprime d 6 ∧
  ∃ z : ℕ,
    z ≡ a [MOD m] ∧
    (∀ p ∈ d.primeFactors, z ≡ p [MOD mNu ν p]) ∧
    (Even k → ν = 2 ∧ z ≡ 1 [MOD 24] ∧ (z % 5 = 1 ∨ z % 5 = 4)) ∧
    (5 ∣ d → (z / 5) % 5 = 1 ∨ (z / 5) % 5 = 4)

/-- **Theorem 2.5 (necessity)**: every `n ∈ W_ν` of length `k` with `n ≡ a (mod m)`
forces `AdmissibleNonunit a m k ν`. -/
theorem nonunits_necessity {a m k ν n : ℕ} (hν : ν = 1 ∨ ν = 2)
    (hn : InW ν n) (hlen : n.primeFactors.card = k) (hmod : n ≡ a [MOD m]) :
    AdmissibleNonunit a m k ν := by
  have hw : IsWilliams n := by
    rcases hν with rfl | rfl
    · exact hn.1
    · exact hn
  set d := Nat.gcd a m
  have hd_dvd_n : d ∣ n := by
    have hd_a : d ∣ a := Nat.gcd_dvd_left a m
    have hd_m : d ∣ m := Nat.gcd_dvd_right a m
    exact Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd hd_m).trans (Nat.modEq_zero_iff_dvd.mpr hd_a))
  have hd_sf : Squarefree d := hw.2.1.squarefree_of_dvd hd_dvd_n
  have hn_cop6 : Nat.Coprime n 6 := by
    have h2 : ¬ 2 ∣ n := hw.1.not_two_dvd_nat
    have h3 : ¬ 3 ∣ n := by
      intro h3d
      have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hw.pos.ne'⟩
      have hn3 : n % 12 = 3 % 12 := (hw.toOrdinary.mod_twelve 3 h3m).symm
      have hcard := hw.two_le_card
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
      have hp3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by
        have hpm : p % 12 = n % 12 := hw.toOrdinary.mod_twelve p hp; omega)
      have hq3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by
        have hqm : q % 12 = n % 12 := hw.toOrdinary.mod_twelve q hq; omega)
      have hp_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp hp3
      have hq_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hq)).mp hq3
      exact hpq (hp_eq.symm.trans hq_eq)
    have hcop2 : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hcop3 : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    simpa using hcop2.mul_right hcop3
  have hd_cop6 : Nat.Coprime d 6 := hn_cop6.coprime_dvd_left hd_dvd_n
  refine ⟨hd_sf, hd_cop6, n, hmod, ?_, ?_, ?_⟩
  · intro p hp
    have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd_n, hw.pos.ne'⟩
    have hle : p ≤ n := Nat.le_of_dvd hw.pos (Nat.dvd_of_mem_primeFactors hp_n)
    rcases hν with rfl | rfl
    · have hdvd : mNu 1 p ∣ n - p := by simpa [mNu] using ((isFullWilliams_iff n).mp hn).2.2.2.2 p hp_n
      exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
    · have hdvd : mNu 2 p ∣ n - p := ((isWilliams_iff_mNu n).mp hn).2.2.2.2 p hp_n
      exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
  · intro hk_even
    have hν2 : ν = 2 := by
      rcases hν with rfl | rfl
      · exfalso
        have ho : Odd k := hlen ▸ hn.odd_card
        exact (Nat.not_even_iff_odd.mpr ho) hk_even
      · rfl
    have hn12 : n % 12 = 1 := hw.toOrdinary.even_mod_twelve (hlen.symm ▸ hk_even)
    have hn8 : n % 8 = 1 := by
      have hn4 : n % 4 = 1 := by omega
      by_contra hne8
      have hn5 : n % 8 = 5 := by omega
      have hall5 : ∀ p ∈ n.primeFactors, p ≡ 5 [MOD 8] := by
        intro p hp
        have hp12 : p % 12 = 1 := by rw [hw.toOrdinary.mod_twelve p hp, hn12]
        have hp_dvd : p - 1 ∣ n - 1 := (hw.2.2.2.2 p hp).1
        have hnot8 : ¬ 8 ∣ p - 1 := fun h8 => by
          have := h8.trans hp_dvd; omega
        change p % 8 = 5; omega
      have hprod := Nat.ModEq.prod hall5
      rw [Nat.prod_primeFactors_of_squarefree hw.2.1, prod_const, hlen] at hprod
      obtain ⟨j, hj⟩ := hk_even
      rw [hj, show j + j = 2 * j by omega, pow_mul] at hprod
      have h5sq : (5 ^ 2) ^ j ≡ 1 [MOD 8] := by
        simpa using (show 5 ^ 2 ≡ 1 [MOD 8] by decide).pow j
      have h1 := hprod.trans h5sq
      change n % 8 = 1 % 8 at h1; omega
    have hn24 : n ≡ 1 [MOD 24] := by change n % 24 = 1; omega
    have hn5 : n % 5 = 1 ∨ n % 5 = 4 := by
      have hnd5 : ¬ 5 ∣ n := fun h5 => by
        have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hw.pos.ne'⟩
        have h5mod : 5 % 12 = n % 12 := hw.toOrdinary.mod_twelve 5 h5m
        omega
      have hlt5 : n % 5 < 5 := Nat.mod_lt n (by decide)
      have hnz5 : n % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
      by_contra hbad
      have hn23 : n % 5 = 2 ∨ n % 5 = 3 := by omega
      have hall23 : ∀ p ∈ n.primeFactors, p % 5 = 2 ∨ p % 5 = 3 := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hnd5p : ¬ 5 ∣ p := fun h5p => hnd5 (h5p.trans hpd)
        have hltp : p % 5 < 5 := Nat.mod_lt p (by decide)
        have hnzp : p % 5 ≠ 0 := fun h0 => hnd5p (Nat.dvd_of_mod_eq_zero h0)
        by_contra hbadp
        have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by omega
        have h5sq : 5 ∣ p ^ 2 - 1 := by
          have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
          have hsq : (p ^ 2) % 5 = 1 := by
            rw [pow_two, Nat.mul_mod]; rcases hp14 with h | h <;> rw [h]
          have : (p ^ 2 - 1) % 5 = 0 := by omega
          exact Nat.dvd_of_mod_eq_zero this
        have hp2 : p ≠ 2 := fun h => by subst h; exact hw.1.not_two_dvd_nat hpd
        have h5m := dvd_mNu_of_dvd_sq_sub_one (Or.inr rfl) hpp hp2 Nat.prime_five (by decide) h5sq
        have hnp : n ≡ p [MOD 5] := by
          have hdvd : mNu 2 p ∣ n - p := ((isWilliams_iff_mNu n).mp hw).2.2.2.2 p hp
          exact (((Nat.modEq_iff_dvd' (Nat.le_of_dvd hw.pos hpd)).mpr hdvd).symm).of_dvd h5m
        change n % 5 = p % 5 at hnp; omega
      have hprod := (prod_nonsq5 hall23).mpr (hlen.symm ▸ hk_even)
      rw [Nat.prod_primeFactors_of_squarefree hw.2.1] at hprod
      omega
    exact ⟨hν2, hn24, hn5⟩
  · intro h5d
    have h5n : 5 ∣ n := h5d.trans hd_dvd_n
    have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5n, hw.pos.ne'⟩
    have hn_odd_card : Odd n.primeFactors.card := by
      rw [← Nat.not_even_iff_odd]
      intro he
      have hn12 : n % 12 = 1 := hw.toOrdinary.even_mod_twelve he
      have h5mod : 5 % 12 = n % 12 := hw.toOrdinary.mod_twelve 5 h5m
      omega
    have hother : ∀ p ∈ n.primeFactors.erase 5, p % 5 = 2 ∨ p % 5 = 3 := by
      intro p hp
      obtain ⟨hp5, hp_mem⟩ := mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hp_mem
      have hpd := Nat.dvd_of_mem_primeFactors hp_mem
      have hnd5p : ¬ 5 ∣ p := fun h5p => hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hpp).mp h5p).symm
      have hltp : p % 5 < 5 := Nat.mod_lt p (by decide)
      have hnzp : p % 5 ≠ 0 := fun h0 => hnd5p (Nat.dvd_of_mod_eq_zero h0)
      by_contra hbadp
      have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by omega
      have h5sq : 5 ∣ p ^ 2 - 1 := by
        have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
        have hsq : (p ^ 2) % 5 = 1 := by
          rw [pow_two, Nat.mul_mod]; rcases hp14 with h | h <;> rw [h]
        have : (p ^ 2 - 1) % 5 = 0 := by omega
        exact Nat.dvd_of_mod_eq_zero this
      have hp2 : p ≠ 2 := fun h => by subst h; exact hw.1.not_two_dvd_nat hpd
      have h5m' := dvd_mNu_of_dvd_sq_sub_one (Or.inr rfl) hpp hp2 Nat.prime_five (by decide) h5sq
      have hnp : n ≡ p [MOD 5] := by
        have hdvd : mNu 2 p ∣ n - p := ((isWilliams_iff_mNu n).mp hw).2.2.2.2 p hp_mem
        exact (((Nat.modEq_iff_dvd' (Nat.le_of_dvd hw.pos hpd)).mpr hdvd).symm).of_dvd h5m'
      exact hnd5p (Nat.modEq_zero_iff_dvd.mp (hnp.symm.trans (Nat.modEq_zero_iff_dvd.mpr h5n)))
    have hn5_eq : n / 5 = ∏ p ∈ n.primeFactors.erase 5, p := by
      have hprod := Nat.prod_primeFactors_of_squarefree hw.2.1
      rw [← Finset.mul_prod_erase _ _ h5m] at hprod
      exact Nat.div_eq_of_eq_mul_right (by decide) hprod.symm
    rw [hn5_eq, prod_nonsq5 hother, card_erase_of_mem h5m]
    obtain ⟨j, hj⟩ := hn_odd_card
    exact ⟨j, by omega⟩

/-- Helper: given any `a, m` with `Nat.Coprime a 2`, construct an odd lift `z₂ > 1` of
`a mod 2^(v_2(m))` minimizing `v_2(z₂^2 - 1)` among all odd lifts `> 1`, with
`v_2(z₂^2 - 1) ≤ max 2 (v_2(m)) + 1`. -/
private lemma minimal_odd_lift_two {a e₀ : ℕ} (ha_odd : 1 ≤ e₀ → Odd a) :
    ∃ z₂ : ℕ, Odd z₂ ∧ 1 < z₂ ∧ z₂ ≡ a [MOD 2 ^ e₀] ∧
      (z₂ ^ 2 - 1).factorization 2 ≤ max 2 e₀ + 1 ∧
      (∀ z : ℕ, Odd z → 1 < z → z ≡ a [MOD 2 ^ e₀] →
        (z₂ ^ 2 - 1).factorization 2 ≤ (z ^ 2 - 1).factorization 2) := by
  by_cases he : e₀ ≤ 1
  · refine ⟨3, by decide, by decide, ?_, ?_, ?_⟩
    · rcases (by omega : e₀ = 0 ∨ e₀ = 1) with rfl | rfl
      · exact Nat.modEq_one
      · obtain ⟨t, ht⟩ := ha_odd le_rfl
        change 3 % 2 = a % 2; omega
    · rw [show 3 ^ 2 - 1 = 2 ^ 3 by decide, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      omega
    · intro z hz_odd hz_gt1 _
      rw [show 3 ^ 2 - 1 = 2 ^ 3 by decide, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      exact odd_v2_sq_sub_one_ge3 hz_odd hz_gt1
  · have he2 : 2 ≤ e₀ := by omega
    have h2e_ge4 : 4 ≤ 2 ^ e₀ := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ e₀ := Nat.pow_le_pow_right (by decide) he2
    set r := a % 2 ^ e₀
    have hr_lt : r < 2 ^ e₀ := Nat.mod_lt a (by omega)
    have hr_odd : Odd r := by
      have hm2 : r % 2 = a % 2 := (Nat.mod_modEq a (2 ^ e₀)).of_dvd (dvd_pow_self 2 (by omega))
      rw [Nat.odd_iff, hm2]; exact Nat.odd_iff.mp (ha_odd (by omega))
    have hmax_eq : max 2 e₀ = e₀ := max_eq_right he2
    by_cases hr1 : r = 1
    · have hfac : ((1 + 2 ^ e₀) ^ 2 - 1).factorization 2 = e₀ + 1 := by
        have hsub : (1 + 2 ^ e₀) ^ 2 - 1 = 2 ^ (e₀ + 1) * (1 + 2 ^ (e₀ - 1)) := by
          have hpow : 2 ^ (e₀ + 1) * 2 ^ (e₀ - 1) = (2 ^ e₀) ^ 2 := by
            rw [← pow_add, ← pow_mul, show e₀ + 1 + (e₀ - 1) = e₀ * 2 by omega]
          have h1 : (1 + 2 ^ e₀) ^ 2 = 1 + 2 ^ (e₀ + 1) + (2 ^ e₀) ^ 2 := by
            rw [pow_succ]; ring
          rw [h1, mul_add, mul_one, hpow, add_assoc, Nat.add_sub_cancel_left]
        have hodd_f : Odd (1 + 2 ^ (e₀ - 1)) := by
          obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : e₀ - 1 ≠ 0)
          exact ⟨s, by omega⟩
        rw [hsub, Nat.factorization_mul (pow_pos (by decide) _).ne' (by positivity),
          Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hodd_f.not_two_dvd_nat, add_zero]
      refine ⟨1 + 2 ^ e₀, ?_, by omega, ?_, by rw [hfac, hmax_eq], ?_⟩
      · obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : e₀ ≠ 0)
        exact ⟨s, by omega⟩
      · change (1 + 2 ^ e₀) % 2 ^ e₀ = a % 2 ^ e₀
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ← hr1]
      · intro z hz_odd hz_gt1 hza
        have hz1 : z ≡ 1 [MOD 2 ^ e₀] := hza.trans (by
          change r = 1 % 2 ^ e₀; rw [hr1, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ e₀)])
        have hd1 : 2 ^ e₀ ∣ z - 1 := ((Nat.modEq_iff_dvd' hz_gt1.le).mp hz1.symm)
        have hd2 : 2 ∣ z + 1 := by obtain ⟨m, rfl⟩ := hz_odd; exact ⟨m + 1, by omega⟩
        have hd_all : 2 ^ (e₀ + 1) ∣ z ^ 2 - 1 := by
          rw [← Williams.Local.prod_neighbors hz_gt1.le, pow_succ]
          exact mul_dvd_mul hd1 hd2
        have hz2_ne : z ^ 2 - 1 ≠ 0 := by
          have : 1 < z ^ 2 := by nlinarith
          omega
        have hge : e₀ + 1 ≤ (z ^ 2 - 1).factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hz2_ne).mp hd_all
        omega
    · by_cases hrm1 : r = 2 ^ e₀ - 1
      · have hfac : ((2 ^ e₀ - 1) ^ 2 - 1).factorization 2 = e₀ + 1 := by
          have hsub : (2 ^ e₀ - 1) ^ 2 - 1 = 2 ^ (e₀ + 1) * (2 ^ (e₀ - 1) - 1) := by
            have hpow2 : 2 ^ e₀ = 2 * 2 ^ (e₀ - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e₀)]
            rw [← Williams.Local.prod_neighbors (by omega),
              show 2 ^ e₀ - 1 + 1 = 2 ^ e₀ by omega,
              show 2 ^ e₀ - 1 - 1 = 2 * (2 ^ (e₀ - 1) - 1) by omega]
            rw [pow_succ]; ring
          have hodd_f : Odd (2 ^ (e₀ - 1) - 1) := by
            obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : e₀ - 1 ≠ 0)
            have hge2 : 2 ≤ 2 ^ (e₀ - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (e₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨s - 1, by omega⟩
          have hne_f : 2 ^ (e₀ - 1) - 1 ≠ 0 := by obtain ⟨t, ht⟩ := hodd_f; omega
          rw [hsub, Nat.factorization_mul (pow_pos (by decide) _).ne' hne_f,
            Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hodd_f.not_two_dvd_nat, add_zero]
        refine ⟨2 ^ e₀ - 1, ?_, by omega, ?_, by omega, ?_⟩
        · obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : e₀ ≠ 0)
          exact ⟨s - 1, by omega⟩
        · change (2 ^ e₀ - 1) % 2 ^ e₀ = a % 2 ^ e₀
          rw [Nat.mod_eq_of_lt (by omega), ← hrm1]
        · intro z hz_odd hz_gt1 hza
          have hzm1 : z + 1 ≡ 2 ^ e₀ [MOD 2 ^ e₀] := by
            have h' : z ≡ 2 ^ e₀ - 1 [MOD 2 ^ e₀] := hza.trans (by
              change r = (2 ^ e₀ - 1) % 2 ^ e₀
              rw [hrm1, Nat.mod_eq_of_lt (by omega : 2 ^ e₀ - 1 < 2 ^ e₀)])
            have h'' := h'.add_right 1
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ e₀)] at h''
          have hd2 : 2 ^ e₀ ∣ z + 1 :=
            Nat.modEq_zero_iff_dvd.mp (hzm1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
          have hd1 : 2 ∣ z - 1 := by obtain ⟨m, rfl⟩ := hz_odd; exact ⟨m, by omega⟩
          have hd_all : 2 ^ (e₀ + 1) ∣ z ^ 2 - 1 := by
            rw [← Williams.Local.prod_neighbors hz_gt1.le, pow_succ']
            exact mul_dvd_mul hd1 hd2
          have hz2_ne : z ^ 2 - 1 ≠ 0 := by
            have : 1 < z ^ 2 := by nlinarith
            omega
          have hge : e₀ + 1 ≤ (z ^ 2 - 1).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization hz2_ne).mp hd_all
          omega
      · have hr_gt1 : 1 < r := by obtain ⟨m, hm⟩ := hr_odd; omega
        have hr_v2 : (r ^ 2 - 1).factorization 2 ≤ e₀ := by
          by_contra! hgt
          have hr2_ne : r ^ 2 - 1 ≠ 0 := by
            have : 1 < r ^ 2 := by nlinarith
            omega
          have hd : 2 ^ (e₀ + 1) ∣ r ^ 2 - 1 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization hr2_ne).mpr hgt
          rw [← Williams.Local.prod_neighbors hr_gt1.le] at hd
          have hcases : (2 ∣ r - 1 ∧ ¬ 4 ∣ r - 1) ∨ (2 ∣ r + 1 ∧ ¬ 4 ∣ r + 1) := by
            obtain ⟨t, ht⟩ := hr_odd; omega
          rcases hcases with ⟨_, hn4⟩ | ⟨_, hn4⟩
          · have hcop' : Nat.Coprime (2 ^ e₀) ((r - 1) / 2) :=
              (Nat.coprime_two_left.mpr (by obtain ⟨t, ht⟩ := hr_odd; rw [Nat.odd_iff]; omega)).pow_left _
            have hmul : (r - 1) * (r + 1) = 2 * (((r - 1) / 2) * (r + 1)) := by
              obtain ⟨t, ht⟩ := hr_odd
              have h1 : (r - 1) / 2 = t := by omega
              have h2 : r - 1 = 2 * t := by omega
              rw [h1, h2]; ring
            rw [hmul, pow_succ' 2 e₀] at hd
            have hd_p : 2 ^ e₀ ∣ r + 1 :=
              hcop'.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd)
            have := Nat.le_of_dvd (by omega) hd_p
            omega
          · have hcop' : Nat.Coprime (2 ^ e₀) ((r + 1) / 2) :=
              (Nat.coprime_two_left.mpr (by obtain ⟨t, ht⟩ := hr_odd; rw [Nat.odd_iff]; omega)).pow_left _
            have hmul : (r - 1) * (r + 1) = 2 * ((r - 1) * ((r + 1) / 2)) := by
              obtain ⟨t, ht⟩ := hr_odd
              have h1 : (r + 1) / 2 = t + 1 := by omega
              have h2 : r + 1 = 2 * (t + 1) := by omega
              rw [h1, h2]; ring
            rw [hmul, pow_succ' 2 e₀] at hd
            have hd_m : 2 ^ e₀ ∣ r - 1 :=
              hcop'.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd)
            have := Nat.le_of_dvd (by omega) hd_m
            omega
        refine ⟨r, hr_odd, hr_gt1, Nat.mod_modEq a (2 ^ e₀), by omega, ?_⟩
        intro z _ _ hza
        have hzr : z ≡ r [MOD 2 ^ ((r ^ 2 - 1).factorization 2)] :=
          (hza.trans (Nat.mod_modEq a (2 ^ e₀)).symm).of_dvd (pow_dvd_pow 2 hr_v2)
        rw [two_val_sq_sub_one_eq hr_odd hr_gt1 hzr]

/-- **Theorem 2.5 (sufficiency)**: given `m > 0`, `ν ∈ {1, 2}`, `AdmissibleNonunit a m k ν`,
and `k ≥ ω(gcd(a, m)) + 3`, constructs a `LocalPrescription ν k` with `lp.d = gcd(a, m)`,
`m ∣ lp.H`, `lp.d * lp.U b ≡ a [MOD m]` for every `b ∈ lp.Ω`, explicit bounds
`lp.H ∣ 7200 * m * ∏ p ∈ d.primeFactors, mNu ν p`, `lp.H ≤ 7200 * m * d ^ 2`, and
in the full case `ν = 1`, `2 ^ e ≤ 8 * m` and optimality `e ≤ v_2(z^2 - 1)` over all
odd witnesses `z > 1` of `(2.10)`. -/
theorem nonunits_sufficiency {a m k ν : ℕ} (hm : 0 < m) (hν : ν = 1 ∨ ν = 2)
    (hadm : AdmissibleNonunit a m k ν) (hk_large : (Nat.gcd a m).primeFactors.card + 3 ≤ k) :
    ∃ lp : LocalPrescription ν k,
      lp.d = Nat.gcd a m ∧
      m ∣ lp.H ∧
      (∀ b ∈ lp.Ω, lp.d * lp.U b ≡ a [MOD m]) ∧
      lp.H ∣ 7200 * m * (∏ p ∈ (Nat.gcd a m).primeFactors, mNu ν p) ∧
      lp.H ≤ 7200 * m * (Nat.gcd a m) ^ 2 ∧
      (ν = 1 → ∀ b ∈ lp.Ω,
        2 ^ (((lp.d * lp.U b) ^ 2 - 1).factorization 2) ≤ 8 * m ∧
        ∀ z : ℕ, Odd z → 1 < z → z ≡ a [MOD m] →
          (∀ p ∈ (Nat.gcd a m).primeFactors, z ≡ p [MOD mNu 1 p]) →
          ((lp.d * lp.U b) ^ 2 - 1).factorization 2 ≤ (z ^ 2 - 1).factorization 2) := by
  classical
  set d := Nat.gcd a m
  obtain ⟨hd_sf, hd_cop6, z₀, hz0_mod, hz0_seed, hz0_even, hz0_five⟩ := hadm
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hm
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a m
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right a m
  have hmNu_pos : ∀ p ∈ d.primeFactors, 0 < mNu ν p := fun p hp => by
    obtain ⟨_, _, _, hp5⟩ := prime_ge5_of_mem_d hd_cop6 hp
    have hp2 : 25 ≤ p ^ 2 := by nlinarith
    rcases hν with rfl | rfl <;> unfold mNu <;> simp <;> omega
  set M_prod := ∏ p ∈ d.primeFactors, mNu ν p
  have hM_pos : 0 < M_prod := prod_pos hmNu_pos
  set S := (30 * m * M_prod).primeFactors
  have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have h30mM_pos : 0 < 30 * m * M_prod := by positivity
  have h2S : 2 ∈ S := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) m) M_prod, h30mM_pos.ne'⟩
  have h3S : 3 ∈ S := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) m) M_prod, h30mM_pos.ne'⟩
  have h5S : 5 ∈ S := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) m) M_prod, h30mM_pos.ne'⟩
  have hmS : m.primeFactors ⊆ S := fun ℓ hℓ =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hℓ) 30) M_prod,
      h30mM_pos.ne'⟩
  have hdS : d.primeFactors ⊆ S := fun ℓ hℓ =>
    hmS (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      (Nat.dvd_of_mem_primeFactors hℓ).trans hd_dvd_m, hm.ne'⟩)
  have hmNu_S : ∀ p ∈ d.primeFactors, (mNu ν p).primeFactors ⊆ S := fun p hp ℓ hℓ =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      dvd_mul_of_dvd_right ((Nat.dvd_of_mem_primeFactors hℓ).trans
        (dvd_prod_of_mem (fun q => mNu ν q) hp)) _, h30mM_pos.ne'⟩
  -- Local exponent of H at each ℓ ∈ S
  let eReq (ℓ : ℕ) : ℕ :=
    max (m.factorization ℓ) (d.primeFactors.sup (fun p => (mNu ν p).factorization ℓ))
  let eH (ℓ : ℕ) : ℕ :=
    if ℓ = 2 then max 4 (eReq ℓ + if ν = 1 ∧ d = 1 then 1 else 0)
    else if ℓ = 3 then max 2 (eReq ℓ)
    else if ℓ = 5 then max 2 (eReq ℓ)
    else max 1 (eReq ℓ)
  have heH_pos : ∀ ℓ ∈ S, 1 ≤ eH ℓ := fun ℓ _ => by dsimp [eH]; split_ifs <;> omega
  set H := ∏ ℓ ∈ S, ℓ ^ eH ℓ
  have hH_pos : 0 < H := prod_pos fun ℓ hℓ => pow_pos (hS_prime ℓ hℓ).pos _
  have hS_H : S = H.primeFactors := (primeFactors_prod_prime_pow hS_prime heH_pos).symm
  have hH_fac : ∀ ℓ ∈ S, H.factorization ℓ = eH ℓ := fun ℓ hℓ =>
    factorization_prod_prime_pow hS_prime hℓ
  have hH_16 : 16 ∣ H := by
    have h4 : 4 ≤ H.factorization 2 := by rw [hH_fac 2 h2S]; dsimp [eH]; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hH_pos.ne').mpr h4
  have hH_9 : 9 ∣ H := by
    have h2 : 2 ≤ H.factorization 3 := by rw [hH_fac 3 h3S]; dsimp [eH]; omega
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hH_pos.ne').mpr h2
  have hH_25 : 25 ∣ H := by
    have h2 : 2 ≤ H.factorization 5 := by rw [hH_fac 5 h5S]; dsimp [eH]; omega
    exact (Nat.prime_five.pow_dvd_iff_le_factorization hH_pos.ne').mpr h2
  have hm_dvd_H : m ∣ H := by
    rw [← Nat.factorization_le_iff_dvd hm.ne' hH_pos.ne']
    intro ℓ
    by_cases hℓ : ℓ ∈ m.primeFactors
    · rw [hH_fac ℓ (hmS hℓ)]
      dsimp [eH, eReq]; split_ifs <;> omega
    · by_cases hpℓ : ℓ.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hℓ (Nat.mem_primeFactors.mpr
          ⟨hpℓ, hd, hm.ne'⟩))]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpℓ]; exact Nat.zero_le _
  have hd_mNu_dvd_H : ∀ p ∈ d.primeFactors, mNu ν p ∣ H := by
    intro p hp
    rw [← Nat.factorization_le_iff_dvd (hmNu_pos p hp).ne' hH_pos.ne']
    intro ℓ
    by_cases hℓ : ℓ ∈ (mNu ν p).primeFactors
    · rw [hH_fac ℓ (hmNu_S p hp hℓ)]
      have hsup : (mNu ν p).factorization ℓ ≤ d.primeFactors.sup (fun q => (mNu ν q).factorization ℓ) :=
        Finset.le_sup (f := fun q => (mNu ν q).factorization ℓ) hp
      dsimp [eH, eReq]; split_ifs <;> omega
    · by_cases hpℓ : ℓ.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hℓ (Nat.mem_primeFactors.mpr
          ⟨hpℓ, hd, (hmNu_pos p hp).ne'⟩))]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpℓ]; exact Nat.zero_le _
  -- Special lift at ℓ = 2 when ν = 1 and d = 1
  have ha_odd_if : 1 ≤ m.factorization 2 → Odd a := by
    intro hm2
    have h2m : 2 ∣ m := (dvd_pow_self 2 (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr hm2)
    rw [← Nat.coprime_two_right]
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2a => ?_).symm
    have h2d : 2 ∣ d := Nat.dvd_gcd h2a h2m
    have : 2 ∣ Nat.gcd d 6 := Nat.dvd_gcd h2d (by decide)
    rw [hd_cop6.gcd_eq_one] at this; omega
  obtain ⟨z₂_min, hz2_odd, hz2_gt1, hz2_mod, hz2_v2, hz2_opt⟩ := minimal_odd_lift_two ha_odd_if
  -- Key lemma: if ℓ ∈ d.primeFactors, then ℓ ∤ mNu ν p for all p ∈ d.primeFactors
  have hd_not_mNu : ∀ ℓ ∈ d.primeFactors, ∀ p ∈ d.primeFactors, (mNu ν p).factorization ℓ = 0 := by
    intro ℓ hℓ p hp
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hℓ_mNu
    have hℓ_z0 : ℓ ∣ z₀ := Nat.modEq_zero_iff_dvd.mp
      ((hz0_mod.of_dvd ((Nat.dvd_of_mem_primeFactors hℓ).trans hd_dvd_m)).trans
        (Nat.modEq_zero_iff_dvd.mpr ((Nat.dvd_of_mem_primeFactors hℓ).trans hd_dvd_a)))
    have hℓ_p : ℓ ∣ p := Nat.modEq_zero_iff_dvd.mp
      (((hz0_seed p hp).of_dvd hℓ_mNu).symm.trans (Nat.modEq_zero_iff_dvd.mpr hℓ_z0))
    have hℓ_eq_p : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ_pr (Nat.prime_of_mem_primeFactors hp)).mp hℓ_p
    subst hℓ_eq_p
    have hℓ_sq : ℓ ∣ ℓ ^ 2 - 1 := hℓ_mNu.trans (by
      rcases hν with rfl | rfl
      · simp [mNu]
      · unfold mNu
        exact Nat.div_dvd_of_dvd (by
          obtain ⟨hpp, hp2, _, _⟩ := prime_ge5_of_mem_d hd_cop6 hp
          obtain ⟨j, rfl⟩ := hpp.odd_of_ne_two hp2
          refine ⟨2 * j ^ 2 + 2 * j, ?_⟩; ring_nf; omega))
    have h1 : ℓ ∣ ℓ ^ 2 - (ℓ ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self ℓ (by decide)) hℓ_sq
    have hℓ2_ge : 1 ≤ ℓ ^ 2 := by have := hℓ_pr.two_le; nlinarith
    rw [show ℓ ^ 2 - (ℓ ^ 2 - 1) = 1 by omega] at h1
    exact hℓ_pr.not_dvd_one h1
  -- Construct local cofactor U_ℓ at each ℓ ∈ S
  have hU_loc_ex : ∀ ℓ ∈ S, ∃ u : ℕ,
      Nat.Coprime u ℓ ∧
      d * u ≡ a [MOD ℓ ^ (m.factorization ℓ)] ∧
      (∀ p ∈ d.primeFactors, d * u ≡ p [MOD ℓ ^ ((mNu ν p).factorization ℓ)]) ∧
      (ℓ = 2 → Even k → d * u ≡ 1 [MOD 8]) ∧
      (ℓ = 3 → Even k → d * u ≡ 1 [MOD 3]) ∧
      (ℓ = 5 → Even k → (d * u) % 5 = 1 ∨ (d * u) % 5 = 4) ∧
      (ℓ = 5 → 5 ∣ d → ((d / 5) * u) % 5 = 1 ∨ ((d / 5) * u) % 5 = 4) ∧
      (ℓ = 2 → ν = 1 → d = 1 → u ≡ z₂_min [MOD 2 ^ eH 2]) ∧
      (ℓ = 2 → ν = 1 → d ≠ 1 → d * u ≡ z₀ [MOD 2 ^ eH 2]) := by
    intro ℓ hℓ
    have hpr := hS_prime ℓ hℓ
    by_cases hℓd : ℓ ∈ d.primeFactors
    · -- ℓ ∣ d (so ℓ ≥ 5 and ℓ ∤ mNu ν p for all p ∣ d)
      obtain ⟨_, hℓ2, hℓ3, hℓ5⟩ := prime_ge5_of_mem_d hd_cop6 hℓd
      have hℓ_dvd_d : ℓ ∣ d := Nat.dvd_of_mem_primeFactors hℓd
      have hcop_dℓ : Nat.Coprime (d / ℓ) ℓ := by
        rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
        intro h2
        have hsq : ℓ * ℓ ∣ d := by rw [← Nat.mul_div_cancel' hℓ_dvd_d]; exact mul_dvd_mul_left ℓ h2
        exact hpr.ne_one (Nat.isUnit_iff.mp (hd_sf ℓ hsq))
      have hℓ_dvd_a : ℓ ∣ a := hℓ_dvd_d.trans hd_dvd_a
      have hℓ_dvd_m : ℓ ∣ m := hℓ_dvd_d.trans hd_dvd_m
      have hvm_pos : 1 ≤ m.factorization ℓ := hpr.factorization_pos_of_dvd hm.ne' hℓ_dvd_m
      by_cases hvm2 : 2 ≤ m.factorization ℓ
      · -- Solve (d / ℓ) * u ≡ a / ℓ [MOD ℓ^(v - 1)]
        have hcop_aℓ : Nat.Coprime (a / ℓ) ℓ := by
          rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
          intro h2
          have hsq_a : ℓ ^ 2 ∣ a := by
            rw [pow_two, ← Nat.mul_div_cancel' hℓ_dvd_a]; exact mul_dvd_mul_left ℓ h2
          have hsq_m : ℓ ^ 2 ∣ m := (hpr.pow_dvd_iff_le_factorization hm.ne').mpr hvm2
          have hsq_d : ℓ * ℓ ∣ d := by rw [← pow_two]; exact Nat.dvd_gcd hsq_a hsq_m
          exact hpr.ne_one (Nat.isUnit_iff.mp (hd_sf ℓ hsq_d))
        obtain ⟨u, _, hu_mod⟩ := modEq_inv_exists (pow_pos hpr.pos (m.factorization ℓ - 1))
          (hcop_dℓ.pow_right (m.factorization ℓ - 1)) (b := a / ℓ)
        have hu_cop : Nat.Coprime u ℓ := by
          have h1 : (d / ℓ) * u ≡ a / ℓ [MOD ℓ] :=
            hu_mod.of_dvd (dvd_pow_self ℓ (by omega))
          have hcop_prod := (coprime_of_modEq hpr h1).mpr hcop_aℓ
          exact (Nat.coprime_mul_iff_left.mp hcop_prod).2
        have hdu_a : d * u ≡ a [MOD ℓ ^ (m.factorization ℓ)] := by
          have hmul := hu_mod.mul_left' ℓ
          rw [← mul_assoc, Nat.mul_div_cancel' hℓ_dvd_d, Nat.mul_div_cancel' hℓ_dvd_a,
            ← pow_succ', Nat.sub_add_cancel hvm_pos] at hmul
          exact hmul
        refine ⟨u, hu_cop, hdu_a,
          fun p hp => by rw [hd_not_mNu ℓ hℓd p hp, pow_zero]; exact Nat.modEq_one,
          fun h => absurd h hℓ2, fun h => absurd h hℓ3, ?_, ?_,
          fun h => absurd h hℓ2, fun h => absurd h hℓ2⟩
        · rintro rfl hk_even
          exfalso
          have hz14 := (hz0_even hk_even).2.2
          have h5z : 5 ∣ z₀ := Nat.modEq_zero_iff_dvd.mp
            ((hz0_mod.of_dvd hℓ_dvd_m).trans (Nat.modEq_zero_iff_dvd.mpr hℓ_dvd_a))
          omega
        · rintro rfl _
          have h5z : 5 ∣ z₀ := Nat.modEq_zero_iff_dvd.mp
            ((hz0_mod.of_dvd hℓ_dvd_m).trans (Nat.modEq_zero_iff_dvd.mpr hℓ_dvd_a))
          have h25m : 25 ∣ m := (Nat.prime_five.pow_dvd_iff_le_factorization hm.ne').mpr hvm2
          have hz_a25 : z₀ ≡ a [MOD 25] := hz0_mod.of_dvd h25m
          have hdiv5 : z₀ / 5 ≡ a / 5 [MOD 5] := by
            have h1 : 5 * (z₀ / 5) ≡ 5 * (a / 5) [MOD 5 * 5] := by
              rw [Nat.mul_div_cancel' h5z, Nat.mul_div_cancel' hℓ_dvd_a]; exact hz_a25
            exact Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) h1
          have hdu5 : (d / 5) * u ≡ a / 5 [MOD 5] := hu_mod.of_dvd (dvd_pow_self 5 (by omega))
          have hmod5 : ((d / 5) * u) % 5 = (z₀ / 5) % 5 := hdu5.trans hdiv5.symm
          rw [hmod5]
          exact hz0_five hℓ_dvd_d
      · -- v_ℓ(m) = 1
        have hvm1 : m.factorization ℓ = 1 := by omega
        by_cases hℓ5' : ℓ = 5
        · subst hℓ5'
          have hz5_14 := hz0_five hℓ_dvd_d
          have hz5_cop : Nat.Coprime (z₀ / 5) 5 := by
            rw [Nat.coprime_comm, Nat.prime_five.coprime_iff_not_dvd]
            intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
          obtain ⟨u, _, hu_mod⟩ := modEq_inv_exists (by decide : 0 < 5) hcop_dℓ (b := z₀ / 5)
          have hu_cop : Nat.Coprime u 5 :=
            (Nat.coprime_mul_iff_left.mp ((coprime_of_modEq Nat.prime_five hu_mod).mpr hz5_cop)).2
          refine ⟨u, hu_cop, ?_,
            fun p hp => by rw [hd_not_mNu 5 hℓd p hp, pow_zero]; exact Nat.modEq_one,
            fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_,
            fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · rw [hvm1, pow_one]
            exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hℓ_dvd_d u)).trans
              (Nat.modEq_zero_iff_dvd.mpr hℓ_dvd_a).symm
          · intro _ hk_even
            exfalso
            have hz14 := (hz0_even hk_even).2.2
            have h5z : 5 ∣ z₀ := Nat.modEq_zero_iff_dvd.mp
              ((hz0_mod.of_dvd hℓ_dvd_m).trans (Nat.modEq_zero_iff_dvd.mpr hℓ_dvd_a))
            omega
          · intro _ _
            have hmod5 : ((d / 5) * u) % 5 = (z₀ / 5) % 5 := hu_mod
            rw [hmod5]; exact hz5_14
        · -- ℓ ≥ 7, v_ℓ(m) = 1: u = 1 works!
          refine ⟨1, Nat.coprime_one_left ℓ, ?_,
            fun p hp => by rw [hd_not_mNu ℓ hℓd p hp, pow_zero]; exact Nat.modEq_one,
            fun h => absurd h hℓ2, fun h => absurd h hℓ3, fun h => absurd h hℓ5',
            fun h => absurd h hℓ5', fun h => absurd h hℓ2, fun h => absurd h hℓ2⟩
          rw [hvm1, pow_one, mul_one]
          exact (Nat.modEq_zero_iff_dvd.mpr hℓ_dvd_d).trans (Nat.modEq_zero_iff_dvd.mpr hℓ_dvd_a).symm
    · -- ℓ ∉ d.primeFactors, so Nat.Coprime d ℓ!
      have hd_copℓ : Nat.Coprime d ℓ := by
        rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
        intro hd'
        exact hℓd (Nat.mem_primeFactors.mpr ⟨hpr, hd', hd_pos.ne'⟩)
      -- Choose target z_ℓ coprime to ℓ
      by_cases hspecial : ℓ = 2 ∧ ν = 1 ∧ d = 1
      · rcases hspecial with ⟨rfl, hν1, hd1⟩
        refine ⟨z₂_min, Nat.coprime_two_right.mpr hz2_odd, ?_, ?_,
          fun _ he => by exfalso; have := (hz0_even he).1; omega,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ _ _ => Nat.ModEq.refl _,
          fun _ _ hdne => absurd hd1 hdne⟩
        · rw [hd1, one_mul]; exact hz2_mod
        · intro p hp; rw [hd1] at hp; simp at hp
      · -- Determine if z₀ is forced to be coprime to ℓ
        have hz0_cop_of_req : (1 ≤ eReq ℓ ∨ (Even k ∧ (ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5))) →
            Nat.Coprime z₀ ℓ := by
          intro hreq
          rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
          intro hℓz
          rcases hreq with h1 | ⟨he, h235⟩
          · by_cases hm1 : 1 ≤ m.factorization ℓ
            · have hℓm : ℓ ∣ m := (dvd_pow_self ℓ (by omega)).trans
                ((hpr.pow_dvd_iff_le_factorization hm.ne').mpr hm1)
              have hℓa : ℓ ∣ a := Nat.modEq_zero_iff_dvd.mp
                ((hz0_mod.of_dvd hℓm).symm.trans (Nat.modEq_zero_iff_dvd.mpr hℓz))
              exact hℓd (Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_gcd hℓa hℓm, hd_pos.ne'⟩)
            · have hsup_pos : 0 < d.primeFactors.sup (fun p => (mNu ν p).factorization ℓ) := by
                dsimp [eReq] at h1; omega
              obtain ⟨p, hp, hp_pos⟩ : ∃ p ∈ d.primeFactors, 0 < (mNu ν p).factorization ℓ := by
                by_contra! hall
                have : d.primeFactors.sup (fun p => (mNu ν p).factorization ℓ) ≤ 0 :=
                  Finset.sup_le fun p hp => Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall p hp))
                omega
              have hℓ_mNu : ℓ ∣ mNu ν p := (dvd_pow_self ℓ (by omega)).trans
                ((hpr.pow_dvd_iff_le_factorization (hmNu_pos p hp).ne').mpr hp_pos)
              have hℓp : ℓ ∣ p := Nat.modEq_zero_iff_dvd.mp
                (((hz0_seed p hp).of_dvd hℓ_mNu).symm.trans (Nat.modEq_zero_iff_dvd.mpr hℓz))
              have hℓ_eq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hp)).mp hℓp
              exact hℓd (hℓ_eq ▸ hp)
          · rcases h235 with rfl | rfl | rfl
            · have : z₀ % 2 = 1 % 2 := (hz0_even he).2.1.of_dvd (by decide : 2 ∣ 24)
              omega
            · have : z₀ % 3 = 1 % 3 := (hz0_even he).2.1.of_dvd (by decide : 3 ∣ 24)
              omega
            · have := (hz0_even he).2.2; omega
        by_cases hreq : 1 ≤ eReq ℓ ∨ (Even k ∧ (ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5))
        · have hz0_cop := hz0_cop_of_req hreq
          obtain ⟨u, _, hu_mod⟩ := modEq_inv_exists (pow_pos hpr.pos (eH ℓ))
            (hd_copℓ.pow_right (eH ℓ)) (b := z₀)
          have hu_cop : Nat.Coprime u ℓ :=
            (Nat.coprime_mul_iff_left.mp
              ((coprime_of_modEq hpr (hu_mod.of_dvd (dvd_pow_self ℓ (by have := heH_pos ℓ hℓ; omega)))).mpr
                hz0_cop)).2
          have hm_le : m.factorization ℓ ≤ eH ℓ := by dsimp [eH, eReq]; split_ifs <;> omega
          have hmNu_le : ∀ p ∈ d.primeFactors, (mNu ν p).factorization ℓ ≤ eH ℓ := fun p hp => by
            have hsup := Finset.le_sup (f := fun q => (mNu ν q).factorization ℓ) hp
            dsimp [eH, eReq]; split_ifs <;> omega
          refine ⟨u, hu_cop, (hu_mod.of_dvd (pow_dvd_pow ℓ hm_le)).trans
              (hz0_mod.of_dvd (Nat.ordProj_dvd m ℓ)),
            fun p hp => (hu_mod.of_dvd (pow_dvd_pow ℓ (hmNu_le p hp))).trans
              ((hz0_seed p hp).of_dvd (Nat.ordProj_dvd (mNu ν p) ℓ)),
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro rfl he
            exact (hu_mod.of_dvd (pow_dvd_pow 2 (by dsimp [eH]; omega : 3 ≤ eH 2))).trans
              ((hz0_even he).2.1.of_dvd (by decide : 8 ∣ 24))
          · rintro rfl he
            exact (hu_mod.of_dvd (pow_dvd_pow 3 (by dsimp [eH]; omega : 1 ≤ eH 3))).trans
              ((hz0_even he).2.1.of_dvd (by decide : 3 ∣ 24))
          · rintro rfl he
            have h5 : (d * u) % 5 = z₀ % 5 := hu_mod.of_dvd (dvd_pow_self 5 (by have := heH_pos 5 hℓ; omega))
            rw [h5]; exact (hz0_even he).2.2
          · rintro rfl h5d
            exfalso; exact hℓd (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5d, hd_pos.ne'⟩)
          · rintro rfl hν1 hd1; exact absurd ⟨rfl, hν1, hd1⟩ hspecial
          · rintro rfl _ _; exact hu_mod
        · -- No requirement on ℓ at all! Just take u = 1!
          have heReq0 : eReq ℓ = 0 := by omega
          have hm0 : m.factorization ℓ = 0 := by dsimp [eReq] at heReq0; omega
          have hmNu0 : ∀ p ∈ d.primeFactors, (mNu ν p).factorization ℓ = 0 := fun p hp => by
            have hsup := Finset.le_sup (f := fun q => (mNu ν q).factorization ℓ) hp
            dsimp [eReq] at heReq0; omega
          refine ⟨1, Nat.coprime_one_left ℓ, by rw [hm0, pow_zero]; exact Nat.modEq_one,
            fun p hp => by rw [hmNu0 p hp, pow_zero]; exact Nat.modEq_one,
            fun h2 he => absurd (Or.inr ⟨he, Or.inl h2⟩) hreq,
            fun h3 he => absurd (Or.inr ⟨he, Or.inr (Or.inl h3)⟩) hreq,
            fun h5 he => absurd (Or.inr ⟨he, Or.inr (Or.inr h5)⟩) hreq,
            fun h5 h5d => absurd (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5d, hd_pos.ne'⟩) (h5 ▸ hℓd),
            fun h2 hν1 hd1 => absurd ⟨h2, hν1, hd1⟩ hspecial,
            fun h2 _ hdne => by
              exfalso
              have hne : d.primeFactors.Nonempty := by
                rcases Nat.eq_or_lt_of_le hd_pos with hd1 | hgt1
                · exact absurd hd1.symm hdne
                · exact Nat.nonempty_primeFactors.mpr hgt1
              obtain ⟨p, hp⟩ := hne
              obtain ⟨hpp, hp2, _, _⟩ := prime_ge5_of_mem_d hd_cop6 hp
              have h4 := dvd_mNu_four hν hpp hp2
              have hv2 : 2 ≤ (mNu ν p).factorization 2 :=
                (Nat.prime_two.pow_dvd_iff_le_factorization (hmNu_pos p hp).ne').mp h4
              have := hmNu0 p hp
              subst h2; omega⟩
  let uLoc (ℓ : ℕ) : ℕ := if hℓ : ℓ ∈ S then (hU_loc_ex ℓ hℓ).choose else 1
  have huLoc_eq (ℓ : ℕ) (hℓ : ℓ ∈ S) : uLoc ℓ = (hU_loc_ex ℓ hℓ).choose := dif_pos hℓ
  have huLoc_spec (ℓ : ℕ) (hℓ : ℓ ∈ S) := (hU_loc_ex ℓ hℓ).choose_spec
  obtain ⟨U, _, hU_crt⟩ := crt_exists_unique hS_prime eH uLoc
  have hU_mod_u : ∀ ℓ ∈ S, U ≡ uLoc ℓ [MOD ℓ ^ eH ℓ] := fun ℓ hℓ => hU_crt ℓ hℓ
  have hU_copH : Nat.Coprime U H := by
    rw [show H = ∏ ℓ ∈ S, ℓ ^ eH ℓ from rfl]
    apply Nat.coprime_prod_right_iff.mpr
    intro ℓ hℓ
    have hcop_u : Nat.Coprime (uLoc ℓ) ℓ := by
      rw [huLoc_eq ℓ hℓ]; exact (huLoc_spec ℓ hℓ).1
    exact ((coprime_of_modEq (hS_prime ℓ hℓ)
      ((hU_mod_u ℓ hℓ).of_dvd (dvd_pow_self ℓ (by have := heH_pos ℓ hℓ; omega)))).mpr
      hcop_u).pow_right _
  have hdU_mod_m : d * U ≡ a [MOD m] := by
    rw [← prod_primeFactors_pow hm.ne',
      modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓS := hmS hℓ
    have hm_le : m.factorization ℓ ≤ eH ℓ := by dsimp [eH, eReq]; split_ifs <;> omega
    have h1 := ((hU_mod_u ℓ hℓS).of_dvd (pow_dvd_pow ℓ hm_le)).mul_left d
    have h2 : d * uLoc ℓ ≡ a [MOD ℓ ^ m.factorization ℓ] := by
      rw [huLoc_eq ℓ hℓS]; exact (huLoc_spec ℓ hℓS).2.1
    exact h1.trans h2
  have hdU_seed : ∀ p ∈ d.primeFactors, d * U ≡ p [MOD mNu ν p] := by
    intro p hp
    rw [← prod_primeFactors_pow (hmNu_pos p hp).ne',
      modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓS := hmNu_S p hp hℓ
    have hsup := Finset.le_sup (f := fun q => (mNu ν q).factorization ℓ) hp
    have hle : (mNu ν p).factorization ℓ ≤ eH ℓ := by dsimp [eH, eReq]; split_ifs <;> omega
    have h1 := ((hU_mod_u ℓ hℓS).of_dvd (pow_dvd_pow ℓ hle)).mul_left d
    have h2 : d * uLoc ℓ ≡ p [MOD ℓ ^ (mNu ν p).factorization ℓ] := by
      rw [huLoc_eq ℓ hℓS]; exact (huLoc_spec ℓ hℓS).2.2.1 p hp
    exact h1.trans h2
  have hdU_even : Even k → ν = 2 ∧ d * U ≡ 1 [MOD 24] ∧ ((d * U) % 5 = 1 ∨ (d * U) % 5 = 4) := by
    intro he
    have hν2 := (hz0_even he).1
    have h8 : d * U ≡ 1 [MOD 8] := by
      have h1 := ((hU_mod_u 2 h2S).of_dvd (pow_dvd_pow 2 (by dsimp [eH]; omega : 3 ≤ eH 2))).mul_left d
      have h2 : d * uLoc 2 ≡ 1 [MOD 8] := by
        rw [huLoc_eq 2 h2S]; exact (huLoc_spec 2 h2S).2.2.2.1 rfl he
      exact h1.trans h2
    have h3 : d * U ≡ 1 [MOD 3] := by
      have h1 := ((hU_mod_u 3 h3S).of_dvd (pow_dvd_pow 3 (by dsimp [eH]; omega : 1 ≤ eH 3))).mul_left d
      have h2 : d * uLoc 3 ≡ 1 [MOD 3] := by
        rw [huLoc_eq 3 h3S]; exact (huLoc_spec 3 h3S).2.2.2.2.1 rfl he
      exact h1.trans h2
    have h24 : d * U ≡ 1 [MOD 24] := by
      change (d * U) % 8 = 1 % 8 at h8
      change (d * U) % 3 = 1 % 3 at h3
      change (d * U) % 24 = 1 % 24; omega
    have h5 : (d * U) % 5 = 1 ∨ (d * U) % 5 = 4 := by
      have h1 : (d * U) % 5 = (d * uLoc 5) % 5 :=
        ((hU_mod_u 5 h5S).of_dvd (dvd_pow_self 5 (by have := heH_pos 5 h5S; omega))).mul_left d
      rw [h1, huLoc_eq 5 h5S]
      exact (huLoc_spec 5 h5S).2.2.2.2.2.1 rfl he
    exact ⟨hν2, h24, h5⟩
  have hdU_five : 5 ∣ d → ((d / 5) * U) % 5 = 1 ∨ ((d / 5) * U) % 5 = 4 := by
    intro h5d
    have h1 : ((d / 5) * U) % 5 = ((d / 5) * uLoc 5) % 5 :=
      ((hU_mod_u 5 h5S).of_dvd (dvd_pow_self 5 (by have := heH_pos 5 h5S; omega))).mul_left (d / 5)
    rw [h1, huLoc_eq 5 h5S]
    exact (huLoc_spec 5 h5S).2.2.2.2.2.2.1 rfl h5d
  -- Check ν = 1 valuation properties for d * U
  have hdU_v2_spec : ν = 1 →
      d * U ≠ 1 ∧
      ((d * U) ^ 2 - 1).factorization 2 ≤ H.factorization 2 ∧
      2 ^ (((d * U) ^ 2 - 1).factorization 2) ≤ 8 * m ∧
      (∀ z : ℕ, Odd z → 1 < z → z ≡ a [MOD m] →
        (∀ p ∈ d.primeFactors, z ≡ p [MOD mNu 1 p]) →
        ((d * U) ^ 2 - 1).factorization 2 ≤ (z ^ 2 - 1).factorization 2) := by
    intro hν1
    have hd_odd : Odd d := Nat.coprime_two_right.mp (hd_cop6.coprime_dvd_right (by decide))
    have hU_odd : Odd U := Nat.coprime_two_right.mp (hU_copH.coprime_dvd_right ((by decide : 2 ∣ 16).trans hH_16))
    have hdU_odd : Odd (d * U) := hd_odd.mul hU_odd
    by_cases hd1 : d = 1
    · have hmod2 : d * U ≡ z₂_min [MOD 2 ^ eH 2] := by
        rw [hd1, one_mul]
        have h1 := hU_mod_u 2 h2S
        have h2 : uLoc 2 ≡ z₂_min [MOD 2 ^ eH 2] := by
          rw [huLoc_eq 2 h2S]
          exact (huLoc_spec 2 h2S).2.2.2.2.2.2.2.1 rfl hν1 hd1
        exact h1.trans h2
      have hsup0 : d.primeFactors.sup (fun p => (mNu ν p).factorization 2) = 0 := by
        rw [hd1]; simp
      have heH2_ge : (z₂_min ^ 2 - 1).factorization 2 ≤ eH 2 := by
        have hreq2 : eReq 2 = m.factorization 2 := by simp [eReq, hsup0]
        dsimp [eH]; rw [if_pos ⟨hν1, hd1⟩, hreq2]; omega
      have hval_eq : ((d * U) ^ 2 - 1).factorization 2 = (z₂_min ^ 2 - 1).factorization 2 :=
        two_val_sq_sub_one_eq hz2_odd hz2_gt1 (hmod2.of_dvd (pow_dvd_pow 2 heH2_ge))
      have hne1 : d * U ≠ 1 := fun h1 => by
        rw [h1] at hval_eq
        have := odd_v2_sq_sub_one_ge3 hz2_odd hz2_gt1
        simp at hval_eq; omega
      have h2_le_8m : 2 ^ (((d * U) ^ 2 - 1).factorization 2) ≤ 8 * m := by
        rw [hval_eq]
        have h2m_le : 2 ^ (m.factorization 2) ≤ m :=
          Nat.le_of_dvd hm (Nat.ordProj_dvd m 2)
        have hpow_le : 2 ^ ((z₂_min ^ 2 - 1).factorization 2) ≤ 2 ^ (max 2 (m.factorization 2) + 1) :=
          Nat.pow_le_pow_right (by decide) hz2_v2
        rcases le_total 2 (m.factorization 2) with hle | hge
        · rw [max_eq_right hle, pow_succ] at hpow_le
          have h1 : 2 ^ (m.factorization 2) * 2 ≤ m * 2 := Nat.mul_le_mul_right 2 h2m_le
          exact hpow_le.trans (h1.trans (by omega))
        · rw [max_eq_left hge] at hpow_le
          have : 2 ^ (2 + 1) = 8 := by decide
          omega
      refine ⟨hne1, by rw [hH_fac 2 h2S, hval_eq]; exact heH2_ge, h2_le_8m, ?_⟩
      intro z hz_odd hz_gt1 hza _
      rw [hval_eq]
      exact hz2_opt z hz_odd hz_gt1 (hza.of_dvd (Nat.ordProj_dvd m 2))
    · have hne : d.primeFactors.Nonempty := by
        rcases Nat.eq_or_lt_of_le hd_pos with hd1' | hgt1
        · exact absurd hd1'.symm hd1
        · exact Nat.nonempty_primeFactors.mpr hgt1
      obtain ⟨p, hp⟩ := hne
      obtain ⟨hpp, hp2, _, hp5⟩ := prime_ge5_of_mem_d hd_cop6 hp
      have hp_odd : Odd p := hpp.odd_of_ne_two hp2
      have hmod_p : d * U ≡ p [MOD 2 ^ ((p ^ 2 - 1).factorization 2)] := by
        have h1 : d * U ≡ p [MOD p ^ 2 - 1] := by
          have := hdU_seed p hp; rw [hν1] at this; simpa [mNu] using this
        exact h1.of_dvd (Nat.ordProj_dvd (p ^ 2 - 1) 2)
      have hval_eq : ((d * U) ^ 2 - 1).factorization 2 = (p ^ 2 - 1).factorization 2 :=
        two_val_sq_sub_one_eq hp_odd hpp.one_lt hmod_p
      have hne1 : d * U ≠ 1 := fun h1 => by
        rw [h1] at hval_eq
        have := odd_v2_sq_sub_one_ge3 hp_odd hpp.one_lt
        simp at hval_eq; omega
      have hle_H : ((d * U) ^ 2 - 1).factorization 2 ≤ H.factorization 2 := by
        rw [hval_eq]
        have hdvd : p ^ 2 - 1 ∣ H := by
          have := hd_mNu_dvd_H p hp; rw [hν1] at this; simpa [mNu] using this
        have hp2_ne : p ^ 2 - 1 ≠ 0 := by
          have : 1 < p ^ 2 := by nlinarith
          omega
        exact ((Nat.factorization_le_iff_dvd hp2_ne hH_pos.ne').mpr hdvd) 2
      have h2_le_8m : 2 ^ (((d * U) ^ 2 - 1).factorization 2) ≤ 8 * m := by
        rw [hval_eq]
        have hp_le_m : p ≤ m := Nat.le_of_dvd hm ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd_m)
        have hnb := Williams.Local.prod_neighbors hpp.one_lt.le
        have hfac := congrArg (fun x => x.factorization 2) hnb
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at hfac
        have hcases : (p - 1).factorization 2 = 1 ∨ (p + 1).factorization 2 = 1 := by
          have h24 : (2 ∣ p - 1 ∧ ¬ 4 ∣ p - 1) ∨ (2 ∣ p + 1 ∧ ¬ 4 ∣ p + 1) := by
            obtain ⟨t, ht⟩ := hp_odd; omega
          rcases h24 with ⟨h2, hn4⟩ | ⟨h2, hn4⟩
          · left
            have hge1 : 1 ≤ (p - 1).factorization 2 :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (show 2 ^ 1 ∣ p - 1 from h2)
            have hlt2 : ¬ 2 ≤ (p - 1).factorization 2 := fun h =>
              hn4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
            omega
          · right
            have hge1 : 1 ≤ (p + 1).factorization 2 :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (show 2 ^ 1 ∣ p + 1 from h2)
            have hlt2 : ¬ 2 ≤ (p + 1).factorization 2 := fun h =>
              hn4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
            omega
        rw [← hfac, pow_add]
        rcases hcases with h1 | h1
        · rw [h1, pow_one]
          have hle := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p + 1) 2)
          omega
        · rw [h1, pow_one]
          have hle := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p - 1) 2)
          omega
      refine ⟨hne1, hle_H, h2_le_8m, ?_⟩
      intro z _ _ _ hz_seed
      have hzp : z ≡ p [MOD 2 ^ ((p ^ 2 - 1).factorization 2)] :=
        (by simpa [mNu] using hz_seed p hp : z ≡ p [MOD p ^ 2 - 1]).of_dvd
          (Nat.ordProj_dvd (p ^ 2 - 1) 2)
      rw [hval_eq, two_val_sq_sub_one_eq hp_odd hpp.one_lt hzp]
  -- Apply Lemma 2.4!
  obtain ⟨lp, hd_lp, hH_lp, _, _, _, hU_lp, _, _, _, _⟩ :=
    lemma_2_4 hν hd_sf hd_cop6 hH_pos hS_H hH_16 hH_9 hH_25 hdS hd_mNu_dvd_H
      hU_copH hdU_seed hdU_even hdU_five
      (fun hν1 => ⟨(hdU_v2_spec hν1).1, (hdU_v2_spec hν1).2.1⟩) hk_large
  -- Bound H ∣ 7200 * m * M_prod and H ≤ 7200 * m * d^2
  have hH_dvd_bound : H ∣ 7200 * m * M_prod := by
    rw [← Nat.factorization_le_iff_dvd hH_pos.ne' (by positivity)]
    intro ℓ
    by_cases hℓ : ℓ ∈ S
    · rw [hH_fac ℓ hℓ, Nat.factorization_mul (by positivity) hM_pos.ne',
        Nat.factorization_mul (by decide) hm.ne', Finsupp.add_apply, Finsupp.add_apply]
      have hsup_le : d.primeFactors.sup (fun p => (mNu ν p).factorization ℓ) ≤
          M_prod.factorization ℓ := by
        rw [show M_prod = ∏ p ∈ d.primeFactors, mNu ν p from rfl,
          Nat.factorization_prod (fun p hp => (hmNu_pos p hp).ne'), Finsupp.finsetSum_apply]
        apply Finset.sup_le
        intro p hp
        exact Finset.single_le_sum (f := fun q => (mNu ν q).factorization ℓ)
          (fun _ _ => Nat.zero_le _) hp
      have h7200_2 : 5 ≤ (7200 : ℕ).factorization 2 := by
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      have h7200_3 : 2 ≤ (7200 : ℕ).factorization 3 := by
        exact (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      have h7200_5 : 2 ≤ (7200 : ℕ).factorization 5 := by
        exact (Nat.prime_five.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      by_cases h2 : ℓ = 2
      · subst h2; dsimp [eH, eReq]; split_ifs <;> omega
      · by_cases h3 : ℓ = 3
        · subst h3; dsimp [eH, eReq]; omega
        · by_cases h5 : ℓ = 5
          · subst h5; dsimp [eH, eReq]; omega
          · have h1_le : 1 ≤ m.factorization ℓ + M_prod.factorization ℓ := by
              have hℓ_dvd : ℓ ∣ 30 * m * M_prod := Nat.dvd_of_mem_primeFactors hℓ
              rcases (hS_prime ℓ hℓ).dvd_mul.mp hℓ_dvd with h30m | hM
              · rcases (hS_prime ℓ hℓ).dvd_mul.mp h30m with h30 | hm'
                · exfalso
                  have hle := Nat.le_of_dvd (by decide : 0 < 30) h30
                  have hpr := hS_prime ℓ hℓ
                  interval_cases ℓ <;>
                    first | exact h2 rfl | exact h3 rfl | exact h5 rfl
                          | exact absurd hpr (by decide) | exact absurd h30 (by decide)
                · have := (hS_prime ℓ hℓ).factorization_pos_of_dvd hm.ne' hm'; omega
              · have := (hS_prime ℓ hℓ).factorization_pos_of_dvd hM_pos.ne' hM; omega
            dsimp [eH, eReq]; simp only [h2, h3, h5, ↓reduceIte]; omega
    · by_cases hpℓ : ℓ.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hℓ (hS_H ▸ Nat.mem_primeFactors.mpr
          ⟨hpℓ, hd, hH_pos.ne'⟩))]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpℓ]; exact Nat.zero_le _
  have hM_le_d2 : M_prod ≤ d ^ 2 := by
    have hd_sf' : Squarefree d := hd_sf
    have hd_sq : d ^ 2 = ∏ p ∈ d.primeFactors, p ^ 2 := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sf']
      rw [Finset.prod_pow]
    rw [hd_sq]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p _
    rcases hν with rfl | rfl
    · simp only [mNu, Nat.div_one]
      exact Nat.sub_le _ 1
    · simp only [mNu]
      exact (Nat.div_le_self _ 2).trans (Nat.sub_le _ 1)
  have hH_le : H ≤ 7200 * m * d ^ 2 :=
    (Nat.le_of_dvd (by positivity) hH_dvd_bound).trans (Nat.mul_le_mul_left _ hM_le_d2)
  refine ⟨lp, hd_lp, hH_lp ▸ hm_dvd_H, ?_, hH_lp ▸ hH_dvd_bound, hH_lp ▸ hH_le, ?_⟩
  · intro b hb
    rw [hd_lp]
    exact (((hU_lp b hb).of_dvd hm_dvd_H).mul_left d).trans hdU_mod_m
  · intro hν1 b hb
    rw [hd_lp]
    have hsp := hdU_v2_spec hν1
    have hd_odd : Odd d := Nat.coprime_two_right.mp (hd_cop6.coprime_dvd_right (by decide))
    have hU_odd : Odd U := Nat.coprime_two_right.mp (hU_copH.coprime_dvd_right ((by decide : 2 ∣ 16).trans hH_16))
    have hdU_odd : Odd (d * U) := hd_odd.mul hU_odd
    have hdU_gt1 : 1 < d * U := by obtain ⟨t, ht⟩ := hdU_odd; have := hsp.1; omega
    have hmod_v2 : d * lp.U b ≡ d * U [MOD 2 ^ (((d * U) ^ 2 - 1).factorization 2)] :=
      ((hU_lp b hb).mul_left d).of_dvd
        ((pow_dvd_pow 2 hsp.2.1).trans (Nat.ordProj_dvd H 2))
    have heq := two_val_sq_sub_one_eq hdU_odd hdU_gt1 hmod_v2
    rw [heq]
    exact ⟨hsp.2.2.1, hsp.2.2.2⟩

/-- Explicit mod-25 examples from Section 2.3:
`5 mod 25` (`z = 5`) and `20 mod 25` (`z = 245`) are admissible for `W*` at any odd length,
whereas `0, 10, 15 mod 25` contain no Williams numbers. -/
theorem nonunits_mod25_examples :
    (∀ k : ℕ, Odd k → AdmissibleNonunit 5 25 k 1 ∧ AdmissibleNonunit 20 25 k 1) ∧
    (∀ n : ℕ, IsWilliams n → n % 25 ≠ 0 ∧ n % 25 ≠ 10 ∧ n % 25 ≠ 15) := by
  constructor
  · intro k hk
    have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    constructor
    · refine ⟨show Squarefree (Nat.gcd 5 25) from Nat.prime_five.squarefree, by decide,
        5, Nat.ModEq.refl 5, ?_, fun he => absurd he hne, fun _ => Or.inl (by decide)⟩
      intro p hp
      have hp5 : p = 5 := by
        have : Nat.gcd 5 25 = 5 := by decide
        rw [this, Nat.prime_five.primeFactors] at hp
        exact mem_singleton.mp hp
      subst hp5; exact Nat.ModEq.refl 5
    · refine ⟨show Squarefree (Nat.gcd 20 25) from Nat.prime_five.squarefree, by decide,
        245, by decide, ?_, fun he => absurd he hne, fun _ => Or.inr (by decide)⟩
      intro p hp
      have hp5 : p = 5 := by
        have : Nat.gcd 20 25 = 5 := by decide
        rw [this, Nat.prime_five.primeFactors] at hp
        exact mem_singleton.mp hp
      subst hp5; decide
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h25 : 5 * 5 ∣ n := Nat.dvd_of_mod_eq_zero h0
      exact absurd (hn.2.1 5 h25) (by decide)
    · intro h10
      have hadm := nonunits_necessity (a := 10) (m := 25) (Or.inr rfl) hn rfl
        (by change n % 25 = 10 % 25; omega)
      have hg : Nat.gcd 10 25 = 5 := by decide
      obtain ⟨_, _, z, hz_mod, _, _, hz5⟩ := hadm
      rw [hg] at hz5
      have hz14 := hz5 dvd_rfl
      change z % 25 = 10 % 25 at hz_mod
      omega
    · intro h15
      have hadm := nonunits_necessity (a := 15) (m := 25) (Or.inr rfl) hn rfl
        (by change n % 25 = 15 % 25; omega)
      have hg : Nat.gcd 15 25 = 5 := by decide
      obtain ⟨_, _, z, hz_mod, _, _, hz5⟩ := hadm
      rw [hg] at hz5
      have hz14 := hz5 dvd_rfl
      change z % 25 = 15 % 25 at hz_mod
      omega

/-- Prime-divisor criterion from Section 2.3:
every prime `p ≥ 5` is admissible as a divisor in `W*` at every odd length;
at even length in `W`, a prime `p` is admissible if and only if `p ≡ 1 (mod 12)`. -/
theorem prime_divisor_criterion {p : ℕ} (hp : p.Prime) :
    (5 ≤ p → ∀ k : ℕ, Odd k → AdmissibleNonunit 0 p k 1) ∧
    (∀ k : ℕ, Even k → (AdmissibleNonunit 0 p k 2 ↔ p % 12 = 1)) := by
  have hg : Nat.gcd 0 p = p := Nat.gcd_zero_left p
  constructor
  · intro hp5 k hk
    have hcop6 : Nat.Coprime p 6 := by
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      simpa using ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right
        ((Nat.coprime_primes hp Nat.prime_three).mpr hp3)
    refine ⟨show Squarefree (Nat.gcd 0 p) by rw [hg]; exact hp.squarefree,
      show Nat.Coprime (Nat.gcd 0 p) 6 by rw [hg]; exact hcop6,
      p, Nat.modEq_zero_iff_dvd.mpr dvd_rfl, ?_,
      fun he => absurd he (Nat.not_even_iff_odd.mpr hk), ?_⟩
    · intro q hq
      rw [hg, hp.primeFactors] at hq
      rw [mem_singleton.mp hq]
    · intro h5
      rw [hg] at h5
      have hp_eq : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5).symm
      subst hp_eq; left; decide
  · intro k hk
    constructor
    · rintro ⟨_, hcop6, z, hz_p, hz_seed, hz_even, _⟩
      have hcop6' : Nat.Coprime p 6 := hg ▸ hcop6
      have hp2 : p ≠ 2 := fun h => by subst h; exact absurd hcop6' (by decide)
      have hp3 : p ≠ 3 := fun h => by subst h; exact absurd hcop6' (by decide)
      have hpm : p ∈ (Nat.gcd 0 p).primeFactors := by rw [hg, hp.primeFactors]; simp
      have hzp := hz_seed p hpm
      have hz24 := (hz_even hk).2.1
      have h4 : z ≡ p [MOD 4] := hzp.of_dvd (dvd_mNu_four (Or.inr rfl) hp hp2)
      have h3 : z ≡ p [MOD 3] := hzp.of_dvd (dvd_mNu_three (Or.inr rfl) hp hp2 hp3)
      have h12_z : z ≡ 1 [MOD 12] := hz24.of_dvd (by decide)
      change z % 4 = p % 4 at h4
      change z % 3 = p % 3 at h3
      change z % 12 = 1 % 12 at h12_z
      omega
    · intro hp12
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      have hp5 : p ≠ 5 := by omega
      have hcop6 : Nat.Coprime p 6 := by
        simpa using ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right
          ((Nat.coprime_primes hp Nat.prime_three).mpr hp3)
      -- Choose z via CRT: z ≡ 0 [MOD p], z ≡ p [MOD m_2(p)], z ≡ 1 [MOD 24], z ≡ ±1 [MOD 5]
      -- Notice: p ∤ m_2(p) and (p, 24) = 1 and (p, 5) = 1.
      -- Check compatibility between z ≡ p [MOD m_2(p)] and z ≡ 1 [MOD 24]:
      -- gcd(m_2(p), 24): v_2(m_2(p)) = v_2(p - 1) ≥ 2; if 8 ∣ m_2(p) then 8 ∣ p - 1 so p ≡ 1 [MOD 8]!
      -- Wait: p ≡ 1 [MOD 12] does NOT force p ≡ 1 [MOD 8] (e.g. p = 13)!
      -- For p = 13: m_2(13) = (169-1)/2 = 84 = 4 * 3 * 7, so v_2(m_2(13)) = 2!
      -- Thus gcd(m_2(13), 24) = 12, and 13 ≡ 1 [MOD 12], so z ≡ 1 [MOD 24] and z ≡ 13 [MOD 84] ARE compatible!
      have hcompat24 : p ≡ 1 [MOD Nat.gcd (mNu 2 p) 24] := by
        have h24 : Nat.gcd (mNu 2 p) 24 ∣ 24 := Nat.gcd_dvd_right _ _
        have h24_m : Nat.gcd (mNu 2 p) 24 ∣ mNu 2 p := Nat.gcd_dvd_left _ _
        have hcop_8_3 : Nat.Coprime 8 3 := by decide
        have h3 : p ≡ 1 [MOD Nat.gcd (mNu 2 p) 3] :=
          (show p ≡ 1 [MOD 3] by change p % 3 = 1; omega).of_dvd (Nat.gcd_dvd_right _ _)
        have h8 : p ≡ 1 [MOD Nat.gcd (mNu 2 p) 8] := by
          by_cases h8m : 8 ∣ mNu 2 p
          · have h16 : 16 ∣ p ^ 2 - 1 := by
              unfold mNu at h8m; obtain ⟨q, hq⟩ := h8m
              have h2 : 2 ∣ p ^ 2 - 1 := by
                obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
                refine ⟨2 * j ^ 2 + 2 * j, ?_⟩; ring_nf; omega
              have := Nat.mul_div_cancel' h2
              exact ⟨q, by omega⟩
            have h8p : 8 ∣ p - 1 := by
              have hp4 : p % 4 = 1 := by omega
              have hcop : Nat.Coprime 8 ((p + 1) / 2) :=
                (Nat.coprime_two_left.mpr (by rw [Nat.odd_iff]; omega)).pow_left 3
              have hmul : (p - 1) * (p + 1) = 2 * ((p - 1) * ((p + 1) / 2)) := by
                have h1 : p + 1 = 2 * ((p + 1) / 2) := by omega
                conv_lhs => rw [h1]
                ring
              rw [← Williams.Local.prod_neighbors hp.one_lt.le, hmul,
                show (16 : ℕ) = 2 * 8 by decide] at h16
              exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h16)
            exact (((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h8p).symm).of_dvd (Nat.gcd_dvd_right _ _)
          · have hd4 : Nat.gcd (mNu 2 p) 8 ∣ 4 := by
              have hdiv8 : Nat.gcd (mNu 2 p) 8 ∣ 8 := Nat.gcd_dvd_right _ _
              have hle := Nat.le_of_dvd (by decide : 0 < 8) hdiv8
              have hne8 : Nat.gcd (mNu 2 p) 8 ≠ 8 := fun h => h8m (h ▸ Nat.gcd_dvd_left _ _)
              interval_cases h : Nat.gcd (mNu 2 p) 8 <;> simp_all
            exact (show p ≡ 1 [MOD 4] by change p % 4 = 1; omega).of_dvd hd4
        have hgcd_eq : Nat.gcd (mNu 2 p) 24 = Nat.gcd (mNu 2 p) 8 * Nat.gcd (mNu 2 p) 3 :=
          Nat.Coprime.gcd_mul (mNu 2 p) hcop_8_3
        rw [hgcd_eq]
        exact (Nat.modEq_and_modEq_iff_modEq_mul
          (hcop_8_3.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _))).mp ⟨h8, h3⟩
      -- First combine z₁ ≡ p [MOD m_2(p)] and z₁ ≡ 1 [MOD 24]
      have hm2_pos : 0 < mNu 2 p := by
        unfold mNu; have : 13 ≤ p := by have := hp.two_le; omega
        have : 169 ≤ p ^ 2 := by nlinarith
        omega
      obtain ⟨z₁, hz1_m, hz1_24⟩ := crt_modEq hm2_pos (by decide : 0 < 24) hcompat24
      -- Next combine with z ≡ ±1 [MOD 5]
      set L₁ := Nat.lcm (mNu 2 p) 24
      have hL1_pos : 0 < L₁ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm2_pos.ne' (by decide))
      have h5_target : ∃ r₅ : ℕ, (r₅ = 1 ∨ r₅ = 4) ∧ z₁ ≡ r₅ [MOD Nat.gcd L₁ 5] := by
        by_cases h5L : 5 ∣ L₁
        · have h5m : 5 ∣ mNu 2 p := by
            rcases Nat.prime_five.dvd_mul.mp (h5L.trans (Nat.lcm_dvd_mul _ _)) with h | h
            · exact h
            · exfalso; exact absurd h (by decide)
          have h5p : 5 ∣ p ^ 2 - 1 := h5m.trans (Nat.div_dvd_of_dvd (by
            obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
            refine ⟨2 * j ^ 2 + 2 * j, ?_⟩; ring_nf; omega))
          have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by
            have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
            have hnz : p % 5 ≠ 0 := fun h0 =>
              hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            have hsq : (p ^ 2) % 5 = (p % 5 * (p % 5)) % 5 := by rw [pow_two, Nat.mul_mod]
            have h0 : (p ^ 2 - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5p
            have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
            rcases (by omega : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) with h | h | h | h
            · exact Or.inl h
            · rw [h] at hsq; omega
            · rw [h] at hsq; omega
            · exact Or.inr h
          have hg5 : Nat.gcd L₁ 5 = 5 := Nat.gcd_eq_right h5L
          refine ⟨p % 5, hp14, ?_⟩
          rw [hg5]
          exact (hz1_m.of_dvd h5m).trans (Nat.mod_modEq p 5).symm
        · have hg1 : Nat.gcd L₁ 5 = 1 :=
            (Nat.prime_five.coprime_iff_not_dvd.mpr h5L).symm.gcd_eq_one
          exact ⟨1, Or.inl rfl, by rw [hg1]; exact Nat.modEq_one⟩
      obtain ⟨r₅, hr₅_14, hcompat5⟩ := h5_target
      obtain ⟨z₂, hz2_L, hz2_5⟩ := crt_modEq hL1_pos (by decide : 0 < 5) hcompat5
      -- Finally combine with z ≡ 0 [MOD p], since gcd(lcm(L₁, 5), p) = 1!
      set L₂ := Nat.lcm L₁ 5
      have hcop_p : Nat.Coprime L₂ p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hdiv
        rcases hp.dvd_mul.mp (hdiv.trans (Nat.lcm_dvd_mul L₁ 5)) with hL1 | h5
        · rcases hp.dvd_mul.mp (hL1.trans (Nat.lcm_dvd_mul (mNu 2 p) 24)) with hm | h24
          · have hsq : p ∣ p ^ 2 - 1 := hm.trans (Nat.div_dvd_of_dvd (by
              obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
              refine ⟨2 * j ^ 2 + 2 * j, ?_⟩; ring_nf; omega))
            have h1 : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self p (by decide)) hsq
            have hp2_ge : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
            rw [show p ^ 2 - (p ^ 2 - 1) = 1 by omega] at h1
            exact hp.not_dvd_one h1
          · have hle := Nat.le_of_dvd (by decide : 0 < 24) h24
            have := hp.two_le
            interval_cases p <;>
              first | exact absurd hp (by decide) | exact absurd h24 (by decide) | omega
        · have hle := Nat.le_of_dvd (by decide : 0 < 5) h5
          have := hp.two_le; omega
      obtain ⟨z, hz_L2, hz_p⟩ := Nat.chineseRemainder hcop_p z₂ 0
      refine ⟨show Squarefree (Nat.gcd 0 p) by rw [hg]; exact hp.squarefree,
        show Nat.Coprime (Nat.gcd 0 p) 6 by rw [hg]; exact hcop6, z, hz_p, ?_, ?_, ?_⟩
      · intro q hq
        rw [hg, hp.primeFactors] at hq
        rw [mem_singleton.mp hq]
        exact ((hz_L2.of_dvd (Nat.dvd_lcm_left L₁ 5)).trans hz2_L).of_dvd
          (Nat.dvd_lcm_left (mNu 2 p) 24) |>.trans hz1_m
      · intro _
        refine ⟨rfl, ?_, ?_⟩
        · exact ((hz_L2.of_dvd (Nat.dvd_lcm_left L₁ 5)).trans hz2_L).of_dvd
            (Nat.dvd_lcm_right (mNu 2 p) 24) |>.trans hz1_24
        · have h5 : z % 5 = r₅ % 5 := (hz_L2.of_dvd (Nat.dvd_lcm_right L₁ 5)).trans hz2_5
          rcases hr₅_14 with rfl | rfl <;> omega
      · intro h5; rw [hg] at h5
        exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5).symm hp5

/-- **Theorem 1.6 (`thm:classification`)**: for a reduced residue class `a mod m` (`gcd(a, m) = 1`)
and even `k`, `AdmissibleNonunit a m k 2` holds if and only if
`a ≡ 1 (mod gcd(m, 24))` and `5 ∣ m → a ≡ ±1 (mod 5)`. -/
theorem classification_even_iff {a m k : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) (hk : Even k) :
    AdmissibleNonunit a m k 2 ↔
      a ≡ 1 [MOD Nat.gcd m 24] ∧ (5 ∣ m → a % 5 = 1 ∨ a % 5 = 4) := by
  have hd1 : Nat.gcd a m = 1 := hcop.gcd_eq_one
  constructor
  · rintro ⟨_, _, z, hza, _, hev, _⟩
    obtain ⟨_, hz24, hz5⟩ := hev hk
    refine ⟨(hza.symm.of_dvd (Nat.gcd_dvd_left m 24)).trans (hz24.of_dvd (Nat.gcd_dvd_right m 24)), ?_⟩
    intro h5m
    have h5 : a % 5 = z % 5 := hza.symm.of_dvd h5m
    rw [h5]; exact hz5
  · rintro ⟨h24, h5m⟩
    obtain ⟨z₁, hz1_m, hz1_24⟩ := crt_modEq hm (by decide : 0 < 24) h24
    set L := Nat.lcm m 24
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' (by decide))
    have h5_target : ∃ r₅ : ℕ, (r₅ = 1 ∨ r₅ = 4) ∧ z₁ ≡ r₅ [MOD Nat.gcd L 5] := by
      by_cases h5L : 5 ∣ L
      · have h5m' : 5 ∣ m := by
          rcases Nat.prime_five.dvd_mul.mp (h5L.trans (Nat.lcm_dvd_mul m 24)) with h | h
          · exact h
          · exact absurd h (by decide)
        refine ⟨a % 5, h5m h5m', ?_⟩
        rw [Nat.gcd_eq_right h5L]
        exact (hz1_m.of_dvd h5m').trans (Nat.mod_modEq a 5).symm
      · have hg1 : Nat.gcd L 5 = 1 :=
          (Nat.prime_five.coprime_iff_not_dvd.mpr h5L).symm.gcd_eq_one
        exact ⟨1, Or.inl rfl, by rw [hg1]; exact Nat.modEq_one⟩
    obtain ⟨r₅, hr₅_14, hcompat5⟩ := h5_target
    obtain ⟨z, hz_L, hz_5⟩ := crt_modEq hL_pos (by decide : 0 < 5) hcompat5
    refine ⟨show Squarefree (Nat.gcd a m) by rw [hd1]; exact squarefree_one,
      show Nat.Coprime (Nat.gcd a m) 6 by rw [hd1]; exact Nat.coprime_one_left 6, z,
      (hz_L.of_dvd (Nat.dvd_lcm_left m 24)).trans hz1_m,
      fun p hp => by rw [hd1] at hp; simp at hp,
      fun _ => ⟨rfl, (hz_L.of_dvd (Nat.dvd_lcm_right m 24)).trans hz1_24, ?_⟩,
      fun h5 => by rw [hd1] at h5; exact absurd h5 (by decide)⟩
    have h5 : z % 5 = r₅ % 5 := hz_5
    rcases hr₅_14 with rfl | rfl <;> omega

/-! ### Section 2.4 / Corollary 2.6: Local attainability of minimum `v_2(φ(n))` -/

private lemma val_sub_one_eq_of_modEq {n p t : ℕ} (hp : p.Prime) (hn1 : 1 < n)
    (hmod : n ≡ 1 + p ^ t [MOD p ^ (t + 1)]) :
    (n - 1).factorization p = t := by
  have hsub : n - 1 ≡ p ^ t [MOD p ^ (t + 1)] := by
    rw [Nat.modEq_iff_dvd] at hmod ⊢
    rw [Int.ofNat_sub hn1.le]
    have hring : ((p ^ t : ℕ) : ℤ) - ((n : ℤ) - ((1 : ℕ) : ℤ)) =
        ((1 + p ^ t : ℕ) : ℤ) - (n : ℤ) := by
      push_cast; ring
    rw [hring]
    exact hmod
  have hdiv_t : p ^ t ∣ n - 1 :=
    Nat.modEq_zero_iff_dvd.mp ((hsub.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ t))).trans
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hge : t ≤ (n - 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hdiv_t
  have hlt : ¬ t + 1 ≤ (n - 1).factorization p := fun h => by
    have hd : p ^ (t + 1) ∣ n - 1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h
    have hpt : p ^ (t + 1) ∣ p ^ t :=
      Nat.modEq_zero_iff_dvd.mp (hsub.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    have hle := Nat.le_of_dvd (pow_pos hp.pos t) hpt
    rw [pow_succ] at hle
    have := hp.two_le
    nlinarith [pow_pos hp.pos t]
  omega

/-- **Corollary 2.6 (local attainability for even `k`)**: for every `t ≥ 3`, `v ≥ 1`, and even
`k ≥ 4`, constructs a `LocalPrescription 2 k` with `d = 1`, `H = 2^(t+1) * 3^(v+1) * 25`,
`U ≡ 1 + 2^t (mod 2^(t+1))`, `U ≡ 1 + 3^v (mod 3^(v+1))`, such that every prime in any of
the four prescribed classes `b, c₀, a₁, a₂` has `v_2(p - 1) = 2` and `v_3(p - 1) = 1`.
Consequently every squarefree `n ≡ U (mod H)` formed from `k` such primes satisfies
`v_2(n - 1) = t`, `v_3(n - 1) = v`, `v_2(φ(n)) = 2k`, and `v_3(φ(n)) = k`. -/
theorem cor_minimum_local_even {t v k : ℕ} (ht : 3 ≤ t) (hv : 1 ≤ v) (hk_even : Even k) (hk4 : 4 ≤ k) :
    ∃ lp : LocalPrescription 2 k,
      lp.d = 1 ∧
      lp.H = 2 ^ (t + 1) * 3 ^ (max 2 (v + 1)) * 25 ∧
      (∀ b ∈ lp.Ω,
        (∀ n : ℕ, 1 < n → n ≡ lp.U b [MOD lp.H] →
          (n - 1).factorization 2 = t ∧ (n - 1).factorization 3 = v) ∧
        (∀ p : ℕ, p.Prime →
          (p ≡ b [MOD lp.B] ∨ p ≡ lp.a₁ b [MOD lp.B] ∨ p ≡ lp.a₂ b [MOD lp.B] ∨
            p ≡ lp.c₀ b [MOD lp.H]) →
          (p - 1).factorization 2 = 2 ∧ (p - 1).factorization 3 = 1)) := by
  classical
  set w3 := max 2 (v + 1)
  set H := 2 ^ (t + 1) * 3 ^ w3 * 25
  have hH_pos : 0 < H := by positivity
  have hS_H : ({2, 3, 5} : Finset ℕ) = H.primeFactors := by
    have hprod : H = ∏ ℓ ∈ ({2, 3, 5} : Finset ℕ),
        ℓ ^ (if ℓ = 2 then t + 1 else if ℓ = 3 then w3 else 2) := by
      simp [H, pow_two]; ring
    rw [hprod]
    exact (primeFactors_prod_prime_pow
      (fun ℓ hℓ => by simp only [mem_insert, mem_singleton] at hℓ; rcases hℓ with rfl | rfl | rfl <;> decide)
      (fun ℓ hℓ => by
        simp only [mem_insert, mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · simp
        · simp; omega
        · simp)).symm
  have hcop23 : Nat.Coprime (2 ^ (t + 1)) (3 ^ w3) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hcop235 : Nat.Coprime (2 ^ (t + 1) * 3 ^ w3) 25 :=
    (((by decide : Nat.Coprime 2 5).pow_left _).mul_left
      ((by decide : Nat.Coprime 3 5).pow_left _)).pow_right 2
  obtain ⟨u1, hu1_2, hu1_3⟩ := Nat.chineseRemainder hcop23 (1 + 2 ^ t) (1 + 3 ^ v)
  obtain ⟨U, hU_23, hU_5⟩ := Nat.chineseRemainder hcop235 u1 1
  have hU_2 : U ≡ 1 + 2 ^ t [MOD 2 ^ (t + 1)] :=
    (hU_23.of_dvd (dvd_mul_right _ _)).trans hu1_2
  have hU_3 : U ≡ 1 + 3 ^ v [MOD 3 ^ w3] :=
    (hU_23.of_dvd (dvd_mul_left _ _)).trans hu1_3
  have hU_8 : U ≡ 1 [MOD 8] := by
    have h1 := hU_2.of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ t + 1))
    have h2 : 1 + 2 ^ t ≡ 1 [MOD 8] := by
      have h8t : 8 ∣ 2 ^ t := by
        simpa [show (2 : ℕ) ^ 3 = 8 by decide] using Nat.pow_dvd_pow 2 ht
      obtain ⟨q, hq⟩ := h8t; rw [hq]; simp [Nat.ModEq]
    exact h1.trans h2
  have hU_3m : U ≡ 1 [MOD 3] := by
    have h1 := hU_3.of_dvd (pow_dvd_pow 3 (by omega : 1 ≤ w3))
    have h2 : 1 + 3 ^ v ≡ 1 [MOD 3] := by
      have : 3 ∣ 3 ^ v := dvd_pow_self 3 (by omega)
      obtain ⟨q, hq⟩ := this; rw [hq]; simp [Nat.ModEq]
    exact h1.trans h2
  have hU_copH : Nat.Coprime U H := by
    have h2 : Nat.Coprime U 2 :=
      (coprime_of_modEq Nat.prime_two (hU_8.of_dvd (by decide))).mpr (by decide)
    have h3 : Nat.Coprime U 3 := (coprime_of_modEq Nat.prime_three hU_3m).mpr (by decide)
    have h5 : Nat.Coprime U 5 :=
      (coprime_of_modEq Nat.prime_five (hU_5.of_dvd (by decide))).mpr (by decide)
    exact ((h2.pow_right _).mul_right (h3.pow_right _)).mul_right (h5.pow_right 2)
  have hH_16 : 16 ∣ H :=
    (show 2 ^ 4 ∣ 2 ^ (t + 1) from pow_dvd_pow 2 (by omega)).trans
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hH_9 : 9 ∣ H :=
    (show 3 ^ 2 ∣ 3 ^ w3 from pow_dvd_pow 3 (le_max_left _ _)).trans
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hH_25 : 25 ∣ H := dvd_mul_left _ _
  have hU24 : 1 * U ≡ 1 [MOD 24] := by
    rw [one_mul]; change U % 8 = 1 % 8 at hU_8; change U % 3 = 1 % 3 at hU_3m
    change U % 24 = 1 % 24; omega
  have hU5_1 : (1 * U) % 5 = 1 := by
    rw [one_mul]; exact hU_5.of_dvd (by decide)
  obtain ⟨lp, hd1, hH_lp, _, hB_lp, _, hU_lp, h2_spec, h3_spec, _, _⟩ :=
    lemma_2_4 (d := 1) (H := H) (U := U) (ν := 2) (k := k) (S := {2, 3, 5})
      (Or.inr rfl) squarefree_one (Nat.coprime_one_left 6) hH_pos hS_H
      hH_16 hH_9 hH_25 (by simp) (by simp) hU_copH (by simp)
      (fun _ => ⟨rfl, hU24, Or.inl hU5_1⟩) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (by simpa using (by omega : 3 ≤ k))
  have hB16 : 16 ∣ lp.B := by rw [hB_lp]; simp
  have hB9 : 9 ∣ lp.B := by rw [hB_lp]; simp
  refine ⟨lp, hd1, hH_lp, fun b hb => ⟨?_, ?_⟩⟩
  · intro n hn1 hnU
    have hnU_H : n ≡ U [MOD H] := by
      rw [hH_lp] at hnU; exact hnU.trans (hU_lp b hb)
    have hn_2 : n ≡ 1 + 2 ^ t [MOD 2 ^ (t + 1)] :=
      (hnU_H.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hU_2
    have hn_3 : n ≡ 1 + 3 ^ v [MOD 3 ^ (v + 1)] :=
      ((hnU_H.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans hU_3).of_dvd
        (Nat.pow_dvd_pow 3 (le_max_right _ _))
    exact ⟨val_sub_one_eq_of_modEq Nat.prime_two hn1 hn_2,
      val_sub_one_eq_of_modEq Nat.prime_three hn1 hn_3⟩
  · intro p hp hcl
    have h1U4 : (1 * U) % 4 = 1 := by
      rw [one_mul]; change U % 8 = 1 % 8 at hU_8; omega
    have h1U3 : (1 * U) % 3 = 1 := by rw [one_mul]; exact hU_3m
    have h5k8 : 5 ^ (k - (1 : ℕ).primeFactors.card) ≡ U [MOD 8] := by
      simp only [Nat.primeFactors_one, card_empty, Nat.sub_zero]
      obtain ⟨j, hj⟩ := hk_even
      rw [hj, show j + j = 2 * j by omega, pow_mul]
      exact (show (5 ^ 2) ^ j ≡ 1 [MOD 8] by
        simpa using (show 5 ^ 2 ≡ 1 [MOD 8] by decide).pow j).trans hU_8.symm
    obtain ⟨hb16, hc016, ha18, ha216⟩ := h2_spec rfl b hb
    simp only [h1U4, ↓reduceIte, h5k8] at hb16 hc016 ha18 ha216
    have hp8 : p % 8 = 5 := by
      rcases hcl with h | h | h | h
      · have h16 : p % 16 = b % 16 := h.of_dvd hB16
        omega
      · have h8 : p % 8 = lp.a₁ b % 8 := h.of_dvd ((by decide : 8 ∣ 16).trans hB16)
        omega
      · have h16 : p % 16 = lp.a₂ b % 16 := h.of_dvd hB16
        omega
      · have h16 : p % 16 = lp.c₀ b % 16 := h.of_dvd (hH_lp ▸ hH_16)
        omega
    have hp9 : p % 9 = 4 ∨ p % 9 = 7 := by
      rcases hcl with h | h | h | h
      · have h9 : p % 9 = b % 9 := h.of_dvd hB9
        rw [h9]; exact (h3_spec b hb b (Or.inl rfl)).1 h1U3
      · have h9 : p % 9 = lp.a₁ b % 9 := h.of_dvd hB9
        rw [h9]; exact (h3_spec b hb _ (Or.inr (Or.inr (Or.inl rfl)))).1 h1U3
      · have h9 : p % 9 = lp.a₂ b % 9 := h.of_dvd hB9
        rw [h9]; exact (h3_spec b hb _ (Or.inr (Or.inr (Or.inr rfl)))).1 h1U3
      · have h9 : p % 9 = lp.c₀ b % 9 := h.of_dvd (hH_lp ▸ hH_9)
        rw [h9]; exact (h3_spec b hb _ (Or.inr (Or.inl rfl))).1 h1U3
    have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    constructor
    · have hge2 : 2 ≤ (p - 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hp1_ne).mp (show 2 ^ 2 ∣ p - 1 by omega)
      have hlt3 : ¬ 3 ≤ (p - 1).factorization 2 := fun h => by
        have : 8 ∣ p - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hp1_ne).mpr h
        omega
      omega
    · have hge1 : 1 ≤ (p - 1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization hp1_ne).mp (show 3 ^ 1 ∣ p - 1 by omega)
      have hlt2 : ¬ 2 ≤ (p - 1).factorization 3 := fun h => by
        have : 9 ∣ p - 1 := (Nat.prime_three.pow_dvd_iff_le_factorization hp1_ne).mpr h
        omega
      omega

private lemma v2_sub_one_of_mod8_eq5 {p : ℕ} (hp : p.Prime) (h : p % 8 = 5) :
    (p - 1).factorization 2 = 2 := by
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hge2 : 2 ≤ (p - 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1_ne).mp (show 2 ^ 2 ∣ p - 1 by omega)
  have hlt3 : ¬ 3 ≤ (p - 1).factorization 2 := fun h3 => by
    have : 8 ∣ p - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hp1_ne).mpr h3
    omega
  omega

private lemma v2_sub_one_of_mod16_eq9 {p : ℕ} (hp : p.Prime) (h : p % 16 = 9) :
    (p - 1).factorization 2 = 3 := by
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hge3 : 3 ≤ (p - 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1_ne).mp (show 2 ^ 3 ∣ p - 1 by omega)
  have hlt4 : ¬ 4 ≤ (p - 1).factorization 2 := fun h4 => by
    have : 16 ∣ p - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hp1_ne).mpr h4
    omega
  omega

private lemma prime_ge7_of_ne {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5) :
    7 ≤ q := by
  have := hq.two_le
  have h4 : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
  have h6 : q ≠ 6 := fun h => by subst h; exact absurd hq (by decide)
  omega

/-- **Corollary 2.6 (local attainability for odd `k` with odd-prime exclusion)**:
for every `t ≥ 3`, odd `k ≥ 3`, and any finite set `E` of odd primes, constructs a
`LocalPrescription 2 k` with `d = 1`, `2^(t+1) ∣ lp.H`, `U ≡ 1 + 2^t (mod 2^(t+1))`, such that:
* any `n > 1` with `n ≡ U (mod H)` has `v_2(n - 1) = t`;
* primes in `b, a₁, c₀` have `v_2(p - 1) = 2`, while primes in `a₂` have `v_2(p - 1) = 3`
  (giving `v_2(φ(n)) = 2k + 1` for a product with one prime in each of `c₀, a₁, a₂` and `k - 3` in `b`);
* for EVERY `q ∈ E`, no prime in any of the four classes satisfies `q ∣ p - 1` (so `q ∤ φ(n)`). -/
theorem cor_minimum_local_odd {t k : ℕ} {E : Finset ℕ} (ht : 3 ≤ t) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2) :
    ∃ lp : LocalPrescription 2 k,
      lp.d = 1 ∧
      lp.H = 2 ^ (t + 1) * 9 * 25 * (∏ q ∈ E.filter (7 ≤ ·), q) ∧
      (∀ b ∈ lp.Ω,
        (∀ n : ℕ, 1 < n → n ≡ lp.U b [MOD lp.H] → (n - 1).factorization 2 = t) ∧
        (∀ p : ℕ, p.Prime →
          (p ≡ b [MOD lp.B] ∨ p ≡ lp.a₁ b [MOD lp.B] ∨ p ≡ lp.c₀ b [MOD lp.H]) →
          (p - 1).factorization 2 = 2) ∧
        (∀ p : ℕ, p.Prime → p ≡ lp.a₂ b [MOD lp.B] → (p - 1).factorization 2 = 3) ∧
        (∀ q ∈ E, ∀ p : ℕ, p.Prime →
          (p ≡ b [MOD lp.B] ∨ p ≡ lp.a₁ b [MOD lp.B] ∨ p ≡ lp.a₂ b [MOD lp.B] ∨
            p ≡ lp.c₀ b [MOD lp.H]) →
          ¬ q ∣ p - 1)) := by
  classical
  set E7 := E.filter (7 ≤ ·)
  set S := insert 2 (insert 3 (insert 5 E7))
  have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => by
    simp only [S, mem_insert, mem_filter, E7] at hℓ
    rcases hℓ with rfl | rfl | rfl | ⟨hq, _⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
    · exact (hE ℓ hq).1
  let eH (ℓ : ℕ) : ℕ := if ℓ = 2 then t + 1 else if ℓ = 3 then 2 else if ℓ = 5 then 2 else 1
  set H := ∏ ℓ ∈ S, ℓ ^ eH ℓ
  have hH_eq : H = 2 ^ (t + 1) * 9 * 25 * ∏ q ∈ E7, q := by
    simp only [H, S]
    rw [prod_insert (by simp [E7]), prod_insert (by simp [E7]), prod_insert (by simp [E7])]
    have hrest : (∏ q ∈ E7, q ^ eH q) = ∏ q ∈ E7, q := by
      apply Finset.prod_congr rfl
      intro q hq
      have h7 := (mem_filter.mp hq).2
      have h2 : q ≠ 2 := by omega
      have h3 : q ≠ 3 := by omega
      have h5 : q ≠ 5 := by omega
      simp [eH, h2, h3, h5]
    rw [hrest]; simp [eH]; ring
  have hH_pos : 0 < H := prod_pos fun ℓ hℓ => pow_pos (hS_prime ℓ hℓ).pos _
  have hS_H : S = H.primeFactors :=
    (primeFactors_prod_prime_pow hS_prime (fun ℓ _ => by dsimp [eH]; split_ifs <;> omega)).symm
  have hH_fac : ∀ ℓ ∈ S, H.factorization ℓ = eH ℓ := fun ℓ hℓ =>
    factorization_prod_prime_pow hS_prime hℓ
  -- Choose U ≡ 1 + 2^t [MOD 2^(t+1)], U ≡ 2 [MOD 9], U ≡ 2 [MOD 25], U ≡ 1 [MOD q] for q ∈ E7
  let uLoc (ℓ : ℕ) : ℕ := if ℓ = 2 then 1 + 2 ^ t else if ℓ = 3 then 2 else if ℓ = 5 then 2 else 1
  obtain ⟨U, _, hU_crt⟩ := crt_exists_unique hS_prime eH uLoc
  have h2S : 2 ∈ S := by simp [S]
  have h3S : 3 ∈ S := by simp [S]
  have h5S : 5 ∈ S := by simp [S]
  have hU_2 : U ≡ 1 + 2 ^ t [MOD 2 ^ (t + 1)] := by simpa [eH, uLoc] using hU_crt 2 h2S
  have hU_8 : U ≡ 1 [MOD 8] := by
    have h1 := hU_2.of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ t + 1))
    have h2 : 1 + 2 ^ t ≡ 1 [MOD 8] := by
      have h8t : 8 ∣ 2 ^ t := by
        simpa [show (2 : ℕ) ^ 3 = 8 by decide] using Nat.pow_dvd_pow 2 ht
      obtain ⟨q, hq⟩ := h8t; rw [hq]; simp [Nat.ModEq]
    exact h1.trans h2
  have hU_3 : U ≡ 2 [MOD 9] := by simpa [eH, uLoc] using hU_crt 3 h3S
  have hU_5 : U ≡ 2 [MOD 25] := by simpa [eH, uLoc] using hU_crt 5 h5S
  have hU_copH : Nat.Coprime U H := by
    rw [show H = ∏ ℓ ∈ S, ℓ ^ eH ℓ from rfl]
    apply Nat.coprime_prod_right_iff.mpr
    intro ℓ hℓ
    have hcop_u : Nat.Coprime (uLoc ℓ) ℓ := by
      dsimp [uLoc]; split_ifs with h2 h3 h5
      · subst h2
        exact Nat.coprime_two_right.mpr (by obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : t ≠ 0); exact ⟨s, by omega⟩)
      · subst h3; decide
      · subst h5; decide
      · exact Nat.coprime_one_left ℓ
    have heH_ne : eH ℓ ≠ 0 := by
      simp only [eH]
      split_ifs
      · exact Nat.succ_ne_zero t
      · decide
      · decide
      · decide
    exact ((coprime_of_modEq (hS_prime ℓ hℓ)
      ((hU_crt ℓ hℓ).of_dvd (dvd_pow_self ℓ heH_ne))).mpr
      hcop_u).pow_right _
  have hH_16 : 16 ∣ H := by
    rw [hH_eq]
    exact (show 2 ^ 4 ∣ 2 ^ (t + 1) from pow_dvd_pow 2 (by omega)).trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hH_9 : 9 ∣ H := by
    rw [hH_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left 9 _) _) _
  have hH_25 : 25 ∣ H := by
    rw [hH_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left 25 _) _
  obtain ⟨lp, hd1, hH_lp, _, hB_lp, _, hU_lp, h2_spec, h3_spec, h5_spec, hlarge_spec⟩ :=
    lemma_2_4 (d := 1) (H := H) (U := U) (ν := 2) (k := k) (S := S)
      (Or.inr rfl) squarefree_one (Nat.coprime_one_left 6) hH_pos hS_H
      hH_16 hH_9 hH_25 (by simp) (by simp) hU_copH (by simp)
      (fun he => absurd he (Nat.not_even_iff_odd.mpr hk_odd))
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (by simpa using hk3)
  have hB16 : 16 ∣ lp.B := by rw [hB_lp]; simp; exact dvd_mul_of_dvd_left (by decide : 16 ∣ 3600) _
  have hB9 : 9 ∣ lp.B := by rw [hB_lp]; simp; exact dvd_mul_of_dvd_left (by decide : 9 ∣ 3600) _
  have hB25 : 25 ∣ lp.B := by rw [hB_lp]; simp; exact dvd_mul_of_dvd_left (by decide : 25 ∣ 3600) _
  have hS_f7 : S.filter (7 ≤ ·) = E7 := by
    ext q; simp only [S, E7, mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | rfl | rfl | ⟨hq, h7⟩, h7'⟩
      · omega
      · omega
      · omega
      · exact ⟨hq, h7⟩
    · rintro ⟨hq, h7⟩; exact ⟨Or.inr (Or.inr (Or.inr ⟨hq, h7⟩)), h7⟩
  have hB_q : ∀ q ∈ E7, q ∣ lp.B := fun q hq => by
    rw [hB_lp, hS_f7]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _
  have hH_q : ∀ q ∈ E7, q ∣ lp.H := fun q hq => by
    rw [hH_lp, hH_eq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _
  refine ⟨lp, hd1, hH_lp.trans hH_eq, fun b hb => ?_⟩
  have h1U4 : (1 * U) % 4 = 1 := by
    rw [one_mul]; change U % 8 = 1 % 8 at hU_8; omega
  have h1U3 : (1 * U) % 3 = 2 := by
    rw [one_mul]; exact hU_3.of_dvd (by decide : 3 ∣ 9)
  have hU5 : U % 5 = 2 := hU_5.of_dvd (by decide : 5 ∣ 25)
  have h5k8 : ¬ (5 ^ (k - (1 : ℕ).primeFactors.card) ≡ U [MOD 8]) := by
    simp only [Nat.primeFactors_one, card_empty, Nat.sub_zero]
    have h5k : 5 ^ k ≡ 5 [MOD 8] := pow_odd_modEq_self hk_odd (by decide)
    intro heq
    have := h5k.symm.trans (heq.trans hU_8)
    change 5 % 8 = 1 % 8 at this; omega
  obtain ⟨hb16, hc016, ha18, ha216⟩ := h2_spec rfl b hb
  simp only [h1U4, ↓reduceIte, h5k8] at hb16 hc016 ha18 ha216
  obtain ⟨hb25, ha1_25, ha2_5, hc0_25⟩ := h5_spec b hb
  have hcond5 : ((U % 5 = 1 ∨ U % 5 = 4) ↔ Even (k - (1 : ℕ).primeFactors.card)) := by
    simp only [Nat.primeFactors_one, card_empty, Nat.sub_zero, hU5]
    exact ⟨fun h => by omega, fun h => absurd h (Nat.not_even_iff_odd.mpr hk_odd)⟩
  simp only [hcond5, ↓reduceIte] at hc0_25
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn1 hnU
    have hn_2 : n ≡ 1 + 2 ^ t [MOD 2 ^ (t + 1)] := by
      have hnU_H : n ≡ U [MOD H] := by rw [hH_lp] at hnU; exact hnU.trans (hU_lp b hb)
      have hd : 2 ^ (t + 1) ∣ H := by
        rw [hH_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      exact (hnU_H.of_dvd hd).trans hU_2
    exact val_sub_one_eq_of_modEq Nat.prime_two hn1 hn_2
  · intro p hp hcl
    have hp8 : p % 8 = 5 := by
      rcases hcl with h | h | h
      · have h16 : p % 16 = b % 16 := h.of_dvd hB16
        rw [← Nat.mod_mod_of_dvd p (by decide : 8 ∣ 16), h16, hb16]
      · have h8 : p % 8 = lp.a₁ b % 8 := h.of_dvd ((by decide : 8 ∣ 16).trans hB16)
        rw [h8, ha18]
      · have h16 : p % 16 = lp.c₀ b % 16 := h.of_dvd (hH_lp ▸ hH_16)
        rw [← Nat.mod_mod_of_dvd p (by decide : 8 ∣ 16), h16, hc016]
    exact v2_sub_one_of_mod8_eq5 hp hp8
  · intro p hp hpa2
    have hp16 : p % 16 = 9 := by
      have h16 : p % 16 = lp.a₂ b % 16 := hpa2.of_dvd hB16
      rw [h16, ha216]
    exact v2_sub_one_of_mod16_eq9 hp hp16
  · intro q hq p hp hcl hdvd
    obtain ⟨hq_pr, hq2⟩ := hE q hq
    have hp1_mod : p % q = 1 := by
      have hq1 : 1 < q := hq_pr.one_lt
      have hmod := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hdvd).symm
      change p % q = 1 % q at hmod
      rwa [Nat.mod_eq_of_lt hq1] at hmod
    by_cases hq3 : q = 3
    · subst hq3
      have hp9 : p % 9 = 2 ∨ p % 9 = 5 := by
        rcases hcl with h | h | h | h
        · rw [show p % 9 = b % 9 from h.of_dvd hB9]
          exact (h3_spec b hb b (Or.inl rfl)).2 h1U3
        · rw [show p % 9 = lp.a₁ b % 9 from h.of_dvd hB9]
          exact (h3_spec b hb _ (Or.inr (Or.inr (Or.inl rfl)))).2 h1U3
        · rw [show p % 9 = lp.a₂ b % 9 from h.of_dvd hB9]
          exact (h3_spec b hb _ (Or.inr (Or.inr (Or.inr rfl)))).2 h1U3
        · rw [show p % 9 = lp.c₀ b % 9 from h.of_dvd (hH_lp ▸ hH_9)]
          exact (h3_spec b hb _ (Or.inr (Or.inl rfl))).2 h1U3
      have hp3 : p % 3 = (p % 9) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 9)).symm
      rcases hp9 with h | h <;> (rw [h] at hp3; rw [hp1_mod] at hp3; exact absurd hp3 (by decide))
    · by_cases hq5 : q = 5
      · subst hq5
        have hp5 : p % 5 = 2 ∨ p % 5 = 3 := by
          rcases hcl with h | h | h | h
          · left
            have h25 : p % 25 = b % 25 := h.of_dvd hB25
            rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 25), h25, hb25]
          · left
            have h25 : p % 25 = lp.a₁ b % 25 := h.of_dvd hB25
            rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 25), h25, ha1_25]
          · have h5 : p % 5 = lp.a₂ b % 5 := h.of_dvd ((by decide : 5 ∣ 25).trans hB25)
            rwa [h5]
          · left
            have h25 : p % 25 = lp.c₀ b % 25 := h.of_dvd (hH_lp ▸ hH_25)
            rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 25), h25, hc0_25]
        rcases hp5 with h | h <;> (rw [hp1_mod] at h; exact absurd h (by decide))
      · have hq7 : 7 ≤ q := prime_ge7_of_ne hq_pr hq2 hq3 hq5
        have hqE7 : q ∈ E7 := mem_filter.mpr ⟨hq, hq7⟩
        have hqS : q ∈ S := by simp [S, hqE7]
        have hbounds : 2 ≤ p % q ∧ p % q ≤ q - 2 := by
          rcases hcl with h | h | h | h
          · rw [show p % q = b % q from h.of_dvd (hB_q q hqE7)]
            exact hlarge_spec q hqS hq7 b hb b (Or.inl rfl)
          · rw [show p % q = lp.a₁ b % q from h.of_dvd (hB_q q hqE7)]
            exact hlarge_spec q hqS hq7 b hb _ (Or.inr (Or.inr (Or.inl rfl)))
          · rw [show p % q = lp.a₂ b % q from h.of_dvd (hB_q q hqE7)]
            exact hlarge_spec q hqS hq7 b hb _ (Or.inr (Or.inr (Or.inr rfl)))
          · rw [show p % q = lp.c₀ b % q from h.of_dvd (hH_q q hqE7)]
            exact hlarge_spec q hqS hq7 b hb _ (Or.inr (Or.inl rfl))
        exact Nat.not_le.mpr (show p % q < 2 by rw [hp1_mod]; decide) hbounds.1

/-- In the minimum `v_2(φ(n))` cases of Corollary 2.6, whenever `v_2(n - 1) ≥ 4`,
NO prime factor `p ∣ n` satisfies the full congruence `p^2 - 1 ∣ n - p` (by `(2.11)`). -/
theorem cor_minimum_no_full_of_ge4 {n : ℕ} (h : IsWilliams n)
    (ht4 : 4 ≤ (n - 1).factorization 2)
    (hmin : (Nat.totient n).factorization 2 ≤ 2 * n.primeFactors.card + 1) :
    ∀ p ∈ n.primeFactors, ¬ (p ^ 2 - 1 ∣ n - p) := by
  have hn1_pos : 0 < n - 1 := by have := h.2.2.1; omega
  have h16 : 16 ∣ n - 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mpr ht4
  have hn4 : n % 4 = 1 := by omega
  have htot_eq : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    have htot_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
        Nat.totient (∏ q ∈ s, q) = ∏ q ∈ s, (q - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert q s hq ih =>
        intro hpr
        have hqp := hpr q (mem_insert_self q s)
        have hs : ∀ r ∈ s, r.Prime := fun r hr => hpr r (mem_insert_of_mem hr)
        have hcop : Nat.Coprime q (∏ r ∈ s, r) :=
          Nat.coprime_prod_right_iff.mpr fun r hr =>
            (Nat.coprime_primes hqp (hs r hr)).mpr (fun he => hq (he ▸ hr))
        rw [prod_insert hq, prod_insert hq, Nat.totient_mul hcop, Nat.totient_prime hqp, ih hs]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h.2.1]
    exact htot_prod n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsum : (Nat.totient n).factorization 2 = ∑ p ∈ n.primeFactors, (p - 1).factorization 2 := by
    rw [htot_eq, Nat.factorization_prod
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega),
      Finsupp.finsetSum_apply]
  intro p hp hfull
  have hpt : (p - 1).factorization 2 = (n - 1).factorization 2 := (full_iff_two_val h hn4 hp).mp hfull
  rw [← Finset.add_sum_erase _ _ hp, hpt] at hsum
  have hrest : 2 * (n.primeFactors.card - 1) ≤ ∑ q ∈ n.primeFactors.erase p, (q - 1).factorization 2 := by
    calc 2 * (n.primeFactors.card - 1) = ∑ _q ∈ n.primeFactors.erase p, 2 := by
          rw [sum_const, card_erase_of_mem hp, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q hq => by
          have hq' := (mem_erase.mp hq).2
          have hq12 : q % 12 = n % 12 := h.toOrdinary.mod_twelve q hq'
          have hne : q - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hq').two_le; omega
          exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (show 2 ^ 2 ∣ q - 1 by omega)
  have hcard1 : 1 ≤ n.primeFactors.card := card_pos.mpr ⟨p, hp⟩
  omega

end Williams.Progressions
