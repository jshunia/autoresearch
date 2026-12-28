/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
Portions of the `GaloisField p 4` Frobenius evaluation and polynomial patching
machinery in `prop_reciprocal` (`castHom_separate`, `dvd_of_forall_castHom_dvd`,
`dvd_of_forall_roots_eval_zero`, `eval₂_pow_card`) are adapted from V. Mele's
Apache-2.0 Prove2Me formalization (`ShuniaWilliams.reciprocal_congruence`,
December 2026).
-/
import WilliamsCommon
import WilliamsLifts
import WilliamsCongruences
import WilliamsResults

/-!
# Reciprocal, binomial, and Popovych polynomial congruences (Sections 10–11.2)

This module formalizes the polynomial-congruence and primality-test results of
Sections 10, 11.1, and 11.2 of *Infinitely many Williams numbers*:

* **Proposition 10.1** (`prop_reciprocal`): for odd `m > 1` with `m ∣ t^2 + 1` and
  `n ∈ W*` whose prime factors all satisfy `p ≡ 35 (mod 48)` and `p ≡ t (mod m)`,
  we have `m ∣ n^2 + 1` and `f(X)^n ≡ f(X^n) (mod n, X^(2m) - 1)` for every
  reciprocal or anti-reciprocal `f ∈ ℤ[X]`.
* **Corollary 10.2 & Theorems 1.4–1.5 deductions** (`cor_fixedagrawal_local`,
  `thm_growing_from_frob`): simultaneous Agrawal congruences for any finite set of
  primes `r ≡ 1 (mod 4)` (together with `r = 5`, `p ≡ 2483 (mod 5520)`, and the
  strong and enhanced Baillie--PSW and Fibonacci--Miller--Rabin tests), plus the
  growing-modulus deduction for Theorem 1.5.
* **Lemma 11.1** (`lem_universal`): universal binomial congruence
  `f(X)^n ≡ f(X^n) (mod n, X^d - b)` for any `d ≥ 1`, `b ∈ ℤ`, `f ∈ ℤ[X]` whenever
  `n ∈ W*` and every `p ∣ n` satisfies `p > d` and `d ∣ p + 1`.
* **Corollary 11.2** (`cor_missing_fixed`, `cor_missing_three`, `cor_missing_local_lift`):
  realization of every odd prime and `4` as the least non-divisor `r(n)` of `n(n - 1)`
  with Shunia's fixed-base test, and the general `LocalPrescription 1 k` construction
  realizing any nonempty subset `R` of primes in `(y/2, y]` as `{1 ≤ d ≤ y : d ∤ n(n - 1)}`.
* **Proposition 11.3 computation** (`tau_83_5_eq_689`): kernel-checked verification
  (without `native_decide`) that `τ_{83, 5} = 689 = 13 · 53`.
-/

namespace Williams.Reciprocal

open Williams.Algebra Williams.Progressions
open AstraShunia Polynomial Finset

/-! ### General polynomial patching and Frobenius utilities -/

/-- An element of `ZMod n` for squarefree `n` vanishes if its reduction modulo
every prime factor `p ∣ n` vanishes. -/
theorem castHom_separate {n : ℕ} (hsq : Squarefree n) (r : ZMod n)
    (h : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r = 0) :
    r = 0 := by
  classical
  haveI : NeZero n := ⟨hsq.ne_zero⟩
  by_cases hr0 : r = 0
  · exact hr0
  have hval0 : r.val ≠ 0 := fun hv => hr0 ((ZMod.val_eq_zero r).mp hv)
  have hdivp : ∀ p ∈ n.primeFactors, p ∣ r.val := by
    intro p hp
    have hφ := h p hp
    have hφ' : ((r.val : ℕ) : ZMod p) = 0 := by
      have h1 : ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
          (r.val : ZMod n) = 0 := by
        rw [ZMod.natCast_zmod_val]
        exact hφ
      simpa using h1
    exact (ZMod.natCast_eq_zero_iff r.val p).1 hφ'
  have hle : n.factorization ≤ r.val.factorization := by
    intro p
    by_cases hpp : p.Prime
    · by_cases hpn : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hsq.ne_zero⟩
        have hfacn : n.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hsq hpp hpn
        have hfacr : 0 < r.val.factorization p := hpp.factorization_pos_of_dvd hval0 (hdivp p hmem)
        rw [hfacn]
        exact hfacr
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime n hpp]
      exact Nat.zero_le _
  have hdvd : n ∣ r.val := (Nat.factorization_le_iff_dvd hsq.ne_zero hval0).mp hle
  have hzero : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt r)
  exact (ZMod.val_eq_zero r).mp hzero

/-- Monic polynomial divisibility over `ZMod n` for squarefree `n` follows from
divisibility modulo every prime factor `p ∣ n`. -/
theorem dvd_of_forall_castHom_dvd {n : ℕ} (hsq : Squarefree n) (Q A : (ZMod n)[X])
    (hQ : Q.Monic)
    (h : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      Q.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) ∣
        A.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p))) :
    Q ∣ A := by
  classical
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mp
  apply Polynomial.ext
  intro k
  apply castHom_separate hsq
  intro p hp
  let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
  have hmap := Polynomial.map_modByMonic (p := A) (q := Q) φ hQ
  have h1 : ((A %ₘ Q).map φ).coeff k = φ ((A %ₘ Q).coeff k) :=
    Polynomial.coeff_map (p := A %ₘ Q) (f := φ) k
  rw [hmap] at h1
  rw [← h1]
  have hzero : A.map φ %ₘ Q.map φ = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hQ.map φ)).mpr (h p hp)
  rw [hzero]
  simp

/-- Divisibility of a polynomial by a monic separable splitting polynomial `Q`
follows from vanishing at every root of `Q` in a field extension `K`. -/
theorem dvd_of_forall_roots_eval_zero {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (Q A : R[X])
    (hQmonic : Q.Monic) (hQ0 : Q ≠ 0)
    (hQsplits : (Q.map (algebraMap R K)).Splits)
    (hQsep : (Q.map (algebraMap R K)).Separable)
    (h : ∀ ζ : K, (Q.map (algebraMap R K)).IsRoot ζ → (A.map (algebraMap R K)).IsRoot ζ) :
    Q ∣ A := by
  classical
  let α := algebraMap R K
  have hQK0 : Q.map α ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hQ0
  by_cases hA0 : A = 0
  · subst hA0; exact dvd_zero Q
  have hAK0 : A.map α ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hA0
  have hnodup : (Q.map α).roots.Nodup := nodup_roots hQsep
  have hroots_le : (Q.map α).roots ≤ (A.map α).roots := by
    rw [Multiset.le_iff_count]
    intro ζ
    by_cases hζ : ζ ∈ (Q.map α).roots
    · have hcQ : (Q.map α).roots.count ζ = 1 := Multiset.count_eq_one_of_mem hnodup hζ
      have hroot : (Q.map α).IsRoot ζ := (mem_roots hQK0).mp hζ
      have hrootA : (A.map α).IsRoot ζ := h ζ hroot
      have hcA : 1 ≤ (A.map α).roots.count ζ := by
        rw [Polynomial.count_roots]
        exact (rootMultiplicity_pos hAK0).mpr hrootA
      rw [hcQ]
      exact hcA
    · have h0 : (Q.map α).roots.count ζ = 0 := Multiset.count_eq_zero.mpr hζ
      rw [h0]
      exact Nat.zero_le _
  have hdivK : (Q.map α) ∣ (A.map α) := hQsplits.dvd_of_roots_le_roots hQK0 hroots_le
  exact (Polynomial.map_dvd_map α hinj hQmonic).mp hdivK

/-- Frobenius power on polynomial evaluation over `ZMod p`. -/
theorem eval₂_pow_card {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [CharP K p] (F : (ZMod p)[X]) (ζ : K) :
    (eval₂ (algebraMap (ZMod p) K) ζ F) ^ p =
      eval₂ (algebraMap (ZMod p) K) (ζ ^ p) F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
      rw [eval₂_add, eval₂_add, add_pow_char, hf, hg]
  | monomial n a =>
      simp only [eval₂_monomial]
      have ha : (algebraMap (ZMod p) K a) ^ p = algebraMap (ZMod p) K a := by
        rw [← map_pow, ZMod.pow_card]
      rw [mul_pow, ha, ← pow_mul]
      ring_nf

/-- Iterated Frobenius power on polynomial evaluation over `ZMod p`. -/
theorem eval₂_pow_pow_card {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [CharP K p] (F : (ZMod p)[X]) (ζ : K) (k : ℕ) :
    (eval₂ (algebraMap (ZMod p) K) ζ F) ^ (p ^ k) =
      eval₂ (algebraMap (ZMod p) K) (ζ ^ (p ^ k)) F := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp : p ^ (k + 1) = p ^ k * p := pow_succ p k
      rw [hp, pow_mul, ih, eval₂_pow_card, pow_mul]

/-! ### Proposition 10.1: Reciprocal polynomials -/

private lemma two_m_dvd_p_sq_add_one {m t p : ℕ} (hmo : Odd m) (hp48 : p % 48 = 35)
    (hpm : p ≡ t [MOD m]) (ht : m ∣ t ^ 2 + 1) :
    2 * m ∣ p ^ 2 + 1 := by
  have hm_dvd : m ∣ p ^ 2 + 1 :=
    (((hpm.pow 2).add_right 1).dvd_iff dvd_rfl).mpr ht
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have h2dvd : 2 ∣ p ^ 2 + 1 := by
    obtain ⟨a, ha⟩ := hpodd
    exact ⟨2 * a ^ 2 + 2 * a + 1, by subst ha; ring⟩
  exact hmo.coprime_two_left.mul_dvd_of_dvd_of_dvd h2dvd hm_dvd

private lemma coprime_m_p2_sub_one {m t p : ℕ} (hmo : Odd m) (hp48 : p % 48 = 35)
    (hpm : p ≡ t [MOD m]) (ht : m ∣ t ^ 2 + 1) :
    Nat.Coprime m (p ^ 2 - 1) := by
  have hmdvd : m ∣ p ^ 2 + 1 :=
    (show m ∣ 2 * m from ⟨2, by ring⟩).trans (two_m_dvd_p_sq_add_one hmo hp48 hpm ht)
  have hpge : 35 ≤ p := by omega
  have hp2ge : 1 ≤ p ^ 2 := by nlinarith
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd m (p ^ 2 - 1)
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgB : g ∣ p ^ 2 - 1 := Nat.gcd_dvd_right _ _
  have hgp : g ∣ p ^ 2 + 1 := hgm.trans hmdvd
  have heq : p ^ 2 + 1 = (p ^ 2 - 1) + 2 := by omega
  rw [heq] at hgp
  have hg2 : g ∣ 2 := (Nat.dvd_add_iff_right hgB).mpr hgp
  have hgodd : Odd g := Odd.of_dvd_nat hmo hgm
  rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with h | h
  · exact h
  · exact absurd (by rw [h]) hgodd.not_two_dvd_nat

private lemma gcd_16m_p2_sub_one_dvd_8 {m t p : ℕ} (hmo : Odd m) (hp48 : p % 48 = 35)
    (hpm : p ≡ t [MOD m]) (ht : m ∣ t ^ 2 + 1) :
    Nat.gcd (16 * m) (p ^ 2 - 1) ∣ 8 := by
  have hcop_m := coprime_m_p2_sub_one hmo hp48 hpm ht
  obtain ⟨k, hk⟩ : ∃ k, p = 16 * k + 3 := ⟨p / 16, by omega⟩
  have hB_eq : p ^ 2 - 1 = 8 + (16 * k ^ 2 + 6 * k) * 16 := by
    subst hk; ring_nf; omega
  have hgcd16 : Nat.gcd 16 (p ^ 2 - 1) = 8 := by
    rw [hB_eq]; simp
  set g := Nat.gcd (16 * m) (p ^ 2 - 1)
  have hg16m : g ∣ 16 * m := Nat.gcd_dvd_left _ _
  have hgB : g ∣ p ^ 2 - 1 := Nat.gcd_dvd_right _ _
  have hgmB : Nat.gcd m (p ^ 2 - 1) = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop_m
  have hcop_gm : Nat.Coprime g m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd g m ∣ m := Nat.gcd_dvd_right _ _
    have hdB : Nat.gcd g m ∣ p ^ 2 - 1 := (Nat.gcd_dvd_left _ _).trans hgB
    have hdmB : Nat.gcd g m ∣ Nat.gcd m (p ^ 2 - 1) := Nat.dvd_gcd hd1 hdB
    rw [hgmB] at hdmB
    exact Nat.dvd_one.mp hdmB
  have hg16 : g ∣ 16 := hcop_gm.dvd_of_dvd_mul_right hg16m
  have hgdvd : g ∣ Nat.gcd 16 (p ^ 2 - 1) := Nat.dvd_gcd hg16 hgB
  rwa [hgcd16] at hgdvd

private lemma modEq_2m_p2_sub_one {m t n p : ℕ} (hm : 1 < m) (hmo : Odd m)
    (ht : m ∣ t ^ 2 + 1) (hn : IsFullWilliams n) (hpmem : p ∈ n.primeFactors)
    (hcl : ∀ q ∈ n.primeFactors, q % 48 = 35 ∧ q ≡ t [MOD m]) :
    n ≡ p ^ n.primeFactors.card [MOD 2 * m * (p ^ 2 - 1)] := by
  have hp48 : p % 48 = 35 := (hcl p hpmem).1
  have hpm : p ≡ t [MOD m] := (hcl p hpmem).2
  have hpge : 35 ≤ p := by omega
  have hnpos : 0 < n := hn.1.pos
  have hp2ge1 : 1 ≤ p ^ 2 := by nlinarith
  have hcop16 : Nat.Coprime 16 m := by
    simpa using (Nat.coprime_pow_left_iff (n := 4) (by norm_num) 2 m).2 hmo.coprime_two_left
  have hqmod : ∀ q ∈ n.primeFactors, q ≡ p [MOD 16 * m] := by
    intro q hq
    have hq48 := (hcl q hq).1
    have h16 : q ≡ p [MOD 16] := by change q % 16 = p % 16; omega
    have hm' : q ≡ p [MOD m] := (hcl q hq).2.trans hpm.symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop16).1 ⟨h16, hm'⟩
  have hmod16 : n ≡ p ^ n.primeFactors.card [MOD 16 * m] := by
    have he := Nat.ModEq.prod hqmod
    rwa [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at he
  have hpdvd : p ^ 2 - 1 ∣ n - p := hn.2 p hpmem
  have hple : p ≤ n := Nat.le_of_dvd hnpos (Nat.dvd_of_mem_primeFactors hpmem)
  have hnp : n ≡ p [MOD p ^ 2 - 1] := ((Nat.modEq_iff_dvd' hple).2 hpdvd).symm
  have hp2eq1 : p ^ 2 ≡ 1 [MOD p ^ 2 - 1] :=
    ((Nat.modEq_iff_dvd' (a := 1) (b := p ^ 2) (n := p ^ 2 - 1) hp2ge1).2 dvd_rfl).symm
  obtain ⟨j, hj⟩ := hn.odd_card
  have hpk : p ^ n.primeFactors.card ≡ p [MOD p ^ 2 - 1] := by
    rw [hj, show p ^ (2 * j + 1) = p * (p ^ 2) ^ j by rw [pow_succ', pow_mul]]
    simpa using (hp2eq1.pow j).mul_left p
  have hmodB : n ≡ p ^ n.primeFactors.card [MOD p ^ 2 - 1] := hnp.trans hpk.symm
  have hmodL := Nat.mod_lcm hmod16 hmodB
  obtain ⟨c, hc⟩ := gcd_16m_p2_sub_one_dvd_8 hmo hp48 hpm ht
  have hgpos : 0 < Nat.gcd (16 * m) (p ^ 2 - 1) :=
    Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) (by omega)
  have hg_eq : Nat.gcd (16 * m) (p ^ 2 - 1) * Nat.lcm (16 * m) (p ^ 2 - 1) =
      Nat.gcd (16 * m) (p ^ 2 - 1) * ((2 * m * (p ^ 2 - 1)) * c) := by
    calc Nat.gcd (16 * m) (p ^ 2 - 1) * Nat.lcm (16 * m) (p ^ 2 - 1)
        = 16 * m * (p ^ 2 - 1) := Nat.gcd_mul_lcm _ _
      _ = (2 * m * (p ^ 2 - 1)) * 8 := by ring
      _ = (2 * m * (p ^ 2 - 1)) * (Nat.gcd (16 * m) (p ^ 2 - 1) * c) := by rw [hc]
      _ = Nat.gcd (16 * m) (p ^ 2 - 1) * ((2 * m * (p ^ 2 - 1)) * c) := by ring
  have hL : Nat.lcm (16 * m) (p ^ 2 - 1) = (2 * m * (p ^ 2 - 1)) * c :=
    Nat.eq_of_mul_eq_mul_left hgpos hg_eq
  exact hmodL.of_dvd ⟨c, hL⟩

private lemma reciprocal_local_eval_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [CharP K p] {m t n : ℕ} (hm : 1 < m) (hmo : Odd m)
    (ht : m ∣ t ^ 2 + 1) (hnpos : 0 < n) (hp48 : p % 48 = 35) (hpm : p ≡ t [MOD m])
    (F : (ZMod p)[X]) (e : ℕ) (hdeg : F.natDegree ≤ e)
    (hrefl : reflect e F = F ∨ reflect e F = -F)
    (hmodL : n ≡ p ^ n.primeFactors.card [MOD 2 * m * (p ^ 2 - 1)])
    (ζ : K) (hζ2m : ζ ^ (2 * m) = 1) :
    eval₂ (algebraMap (ZMod p) K) ζ (F ^ n - expand (ZMod p) n F) = 0 := by
  classical
  let i := algebraMap (ZMod p) K
  let a := eval₂ i ζ F
  have hp2m_pos : 0 < 2 * m := by omega
  letI : Invertible ζ := invertibleOfPowEqOne ζ (2 * m) hζ2m hp2m_pos.ne'
  obtain ⟨q, hq⟩ := two_m_dvd_p_sq_add_one hmo hp48 hpm ht
  have hζp2 : ζ ^ (p ^ 2) = ⅟ζ := by
    have hmul : ζ * ζ ^ (p ^ 2) = 1 := by
      rw [mul_comm, ← pow_succ, hq, pow_mul, hζ2m, one_pow]
    exact (invOf_eq_right_inv hmul).symm
  have hζinv2m : (⅟ζ) ^ (2 * m) = 1 := by
    have h := congrArg (fun x : K => x ^ (2 * m)) (mul_invOf_self ζ)
    rw [mul_pow, hζ2m, one_mul] at h
    simpa using h
  have hmul_e : ζ ^ e * (⅟ζ) ^ e = 1 := by
    rw [← mul_pow, mul_invOf_self, one_pow]
  have hrec := Polynomial.eval₂_reflect_mul_pow (i := i) (x := ζ) (N := e) (f := F) hdeg
  have ha_p2 : a ^ (p ^ 2) = eval₂ i (⅟ζ) F := by
    rw [show a = eval₂ i ζ F from rfl, eval₂_pow_pow_card F ζ 2, hζp2]
  have hrecA : ∃ s : K, (s = 1 ∨ s = -1) ∧ a ^ (p ^ 2) = s * (⅟ζ) ^ e * a := by
    rcases hrefl with hrefl | hrefl
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hrec' : eval₂ i (⅟ζ) F * ζ ^ e = a := by simpa [hrefl, a] using hrec
      have hinv : eval₂ i (⅟ζ) F = a * (⅟ζ) ^ e := by
        calc eval₂ i (⅟ζ) F
            = eval₂ i (⅟ζ) F * (ζ ^ e * (⅟ζ) ^ e) := by rw [hmul_e, mul_one]
          _ = (eval₂ i (⅟ζ) F * ζ ^ e) * (⅟ζ) ^ e := by ring
          _ = a * (⅟ζ) ^ e := by rw [hrec']
      rw [ha_p2, hinv]; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hrec' : -(eval₂ i (⅟ζ) F) * ζ ^ e = a := by simpa [hrefl, a] using hrec
      have hneg : -(eval₂ i (⅟ζ) F) = a * (⅟ζ) ^ e := by
        calc -(eval₂ i (⅟ζ) F)
            = -(eval₂ i (⅟ζ) F) * (ζ ^ e * (⅟ζ) ^ e) := by rw [hmul_e, mul_one]
          _ = (-(eval₂ i (⅟ζ) F) * ζ ^ e) * (⅟ζ) ^ e := by ring
          _ = a * (⅟ζ) ^ e := by rw [hrec']
      have hinv : eval₂ i (⅟ζ) F = -1 * (⅟ζ) ^ e * a := by
        calc eval₂ i (⅟ζ) F = -(-(eval₂ i (⅟ζ) F)) := by ring
          _ = -(a * (⅟ζ) ^ e) := by rw [hneg]
          _ = -1 * (⅟ζ) ^ e * a := by ring
      rw [ha_p2, hinv]
  obtain ⟨s, hs, hrecA⟩ := hrecA
  have hpkpos : 0 < p ^ n.primeFactors.card := pow_pos (Fact.out : Nat.Prime p).pos _
  have hmod2m : n ≡ p ^ n.primeFactors.card [MOD 2 * m] :=
    hmodL.of_dvd ⟨p ^ 2 - 1, by ring⟩
  have hpow_eq : a ^ n = a ^ (p ^ n.primeFactors.card) := by
    by_cases ha0 : a = 0
    · rw [ha0, zero_pow hnpos.ne', zero_pow hpkpos.ne']
    · have hp2pos : 0 < p ^ 2 := pow_pos (Fact.out : Nat.Prime p).pos 2
      have hmulsub : a ^ (p ^ 2 - 1) * a = a ^ (p ^ 2) := by
        rw [← pow_succ, Nat.sub_add_cancel hp2pos]
      have hpow_sub : a ^ (p ^ 2 - 1) = s * (⅟ζ) ^ e := by
        apply mul_right_cancel₀ ha0
        rw [hmulsub, hrecA]
      have hraise := congrArg (fun x : K => x ^ (2 * m)) hpow_sub
      rw [mul_pow] at hraise
      have hs2m : s ^ (2 * m) = 1 := by
        rcases hs with rfl | rfl <;> simp [pow_mul]
      have hinv2m : ((⅟ζ) ^ e) ^ (2 * m) = 1 := by
        rw [← pow_mul, mul_comm e (2 * m), pow_mul, hζinv2m, one_pow]
      rw [hs2m, hinv2m, mul_one, ← pow_mul, mul_comm (p ^ 2 - 1) (2 * m)] at hraise
      exact pow_eq_pow_of_modEq hmodL hraise
  have hζn : ζ ^ n = ζ ^ (p ^ n.primeFactors.card) := pow_eq_pow_of_modEq hmod2m hζ2m
  have hFval : eval₂ i (ζ ^ n) F = a ^ (p ^ n.primeFactors.card) := by
    rw [hζn]
    exact (eval₂_pow_pow_card F ζ n.primeFactors.card).symm
  have hevalF : eval₂ i ζ (F ^ n) = a ^ n := by rw [eval₂_pow]
  have hevalE : eval₂ i ζ (expand (ZMod p) n F) = eval₂ i (ζ ^ n) F := by
    simpa [Polynomial.aeval_def] using (Polynomial.expand_aeval (R := ZMod p) n F ζ)
  rw [eval₂_sub, hevalF, hevalE, hFval, hpow_eq, sub_self]

private lemma reciprocal_local_dvd (p m t n : ℕ) [Fact p.Prime] (hm : 1 < m) (hmo : Odd m)
    (ht : m ∣ t ^ 2 + 1) (hnpos : 0 < n) (hp48 : p % 48 = 35) (hpm : p ≡ t [MOD m])
    (F : (ZMod p)[X]) (e : ℕ) (hdeg : F.natDegree ≤ e)
    (hrefl : reflect e F = F ∨ reflect e F = -F)
    (hmodL : n ≡ p ^ n.primeFactors.card [MOD 2 * m * (p ^ 2 - 1)]) :
    (X ^ (2 * m) - 1 : (ZMod p)[X]) ∣ F ^ n - expand (ZMod p) n F := by
  classical
  let Q : (ZMod p)[X] := X ^ (2 * m) - 1
  let A : (ZMod p)[X] := F ^ n - expand (ZMod p) n F
  let K := GaloisField p 4
  let α : ZMod p →+* K := algebraMap (ZMod p) K
  have hQmonic : Q.Monic := by
    dsimp [Q]; simpa using (monic_X_pow_sub_C (1 : ZMod p) (by omega : 2 * m ≠ 0))
  have h2m := two_m_dvd_p_sq_add_one hmo hp48 hpm ht
  have hmdvd : m ∣ p ^ 2 + 1 := (show m ∣ 2 * m from ⟨2, by ring⟩).trans h2m
  have hpge : 35 ≤ p := by omega
  have hp_not_dvd_2m : ¬ p ∣ 2 * m := by
    intro h
    rcases (Fact.out : Nat.Prime p).dvd_mul.mp h with h2 | hm'
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have hp_dvd : p ∣ p ^ 2 + 1 := hm'.trans hmdvd
      have hp1 : p ∣ 1 := by
        simpa using Nat.dvd_sub hp_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
      have := Nat.le_of_dvd (by decide) hp1; omega
  have hQmap_eq : Q.map α = (X : K[X]) ^ (2 * m) - 1 := by dsimp [Q, α]; simp
  have hbig_ne0 : (X ^ (p ^ 4) - X : K[X]) ≠ 0 := by
    simpa using (FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := K) (n := 4)
      (by decide) (Fact.out : Nat.Prime p).one_lt)
  have hfac4 : p ^ 4 - 1 = (p ^ 2 - 1) * (p ^ 2 + 1) := by
    have h1 : p ^ 4 = (p ^ 2) ^ 2 := by ring
    rw [h1]
    have h2 := sq_tsub_sq (p ^ 2) 1
    rw [one_pow, mul_comm] at h2
    exact h2
  have h2m_dvd_p4 : 2 * m ∣ p ^ 4 - 1 := by
    rw [hfac4]; exact dvd_mul_of_dvd_right h2m (p ^ 2 - 1)
  have hbase_dvd : ((X : K[X]) ^ (2 * m) - 1) ∣ (X ^ (p ^ 4 - 1) - 1) := by
    obtain ⟨q, hq⟩ := h2m_dvd_p4
    have h := (Commute.all ((X : K[X]) ^ (2 * m)) (1 : K[X])).sub_dvd_pow_sub_pow q
    rw [one_pow] at h
    simpa [pow_mul, hq] using h
  have hp4ge : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p (by omega)
  have hbig_eq : (X : K[X]) ^ (p ^ 4) - X = (X ^ (p ^ 4 - 1) - 1) * X := by
    rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp4ge]
  have hbigdiv : ((X : K[X]) ^ (2 * m) - 1) ∣ (X ^ (p ^ 4) - X) := by
    rw [hbig_eq]; exact dvd_mul_of_dvd_left hbase_dvd X
  have hcard : Nat.card K = p ^ 4 := GaloisField.card (p := p) (n := 4) (by decide)
  have hbigsplits : (X ^ (p ^ 4) - X : K[X]).Splits := by
    simpa [hcard] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
  have hQsplits : (Q.map α).Splits := by
    rw [hQmap_eq]; exact hbigsplits.of_dvd hbig_ne0 hbigdiv
  have hQsep : (Q.map α).Separable := by
    rw [hQmap_eq]
    exact separable_X_pow_sub_C' p (2 * m) (1 : K) hp_not_dvd_2m one_ne_zero
  refine dvd_of_forall_roots_eval_zero (algebraMap (ZMod p) K).injective Q A hQmonic
    hQmonic.ne_zero hQsplits hQsep (fun ζ hζ => ?_)
  rw [hQmap_eq] at hζ
  have hζ2m : ζ ^ (2 * m) = 1 := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hζ
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact reciprocal_local_eval_zero hm hmo ht hnpos hp48 hpm F e hdeg hrefl hmodL ζ hζ2m

/-- **Proposition 10.1**: For odd `m > 1` with `m ∣ t^2 + 1` and `n ∈ W*` whose prime
factors satisfy `p ≡ 35 (mod 48)` and `p ≡ t (mod m)`, we have `m ∣ n^2 + 1` and
`f(X)^n ≡ f(X^n) (mod n, X^(2m) - 1)` for every reciprocal or anti-reciprocal `f ∈ ℤ[X]`. -/
theorem prop_reciprocal {m t n : ℕ} (hm : 1 < m) (hmo : Odd m) (ht : m ∣ t ^ 2 + 1)
    (hn : IsFullWilliams n)
    (hcl : ∀ p ∈ n.primeFactors, p % 48 = 35 ∧ p ≡ t [MOD m]) :
    m ∣ n ^ 2 + 1 ∧
      ∀ (f : ℤ[X]) (e : ℕ), f.natDegree ≤ e → (reflect e f = f ∨ reflect e f = -f) →
        ((X : (ZMod n)[X]) ^ (2 * m) - 1) ∣
          (f.map (Int.castRingHom (ZMod n))) ^ n -
            expand (ZMod n) n (f.map (Int.castRingHom (ZMod n))) := by
  refine ⟨?_, ?_⟩
  · have hmod := Nat.ModEq.prod (fun p hp => (hcl p hp).2)
    rw [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at hmod
    have hsq := hmod.pow 2
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    have htZ : (t : ZMod m) ^ 2 = -1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
      push_cast at h0
      linear_combination h0
    have hsqZ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hsq
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm _ 2, pow_mul,
      htZ, hn.odd_card.neg_one_pow] at hsqZ
    rw [hsqZ, neg_add_cancel]
  · intro f e hdeg hrefl
    let Q : (ZMod n)[X] := (X : (ZMod n)[X]) ^ (2 * m) - 1
    let Fn : (ZMod n)[X] := f.map (Int.castRingHom (ZMod n))
    let A : (ZMod n)[X] := Fn ^ n - expand (ZMod n) n Fn
    haveI : Fact (1 < n) := ⟨hn.1.2.2.1⟩
    have hQmonic : Q.Monic := by
      dsimp [Q]; simpa using (monic_X_pow_sub_C (1 : ZMod n) (by omega : 2 * m ≠ 0))
    refine dvd_of_forall_castHom_dvd hn.1.2.1 Q A hQmonic (fun p hp => ?_)
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    let φ : ZMod n →+* ZMod p := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
    let Fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
    have hφcomp : φ.comp (Int.castRingHom (ZMod n)) = Int.castRingHom (ZMod p) :=
      RingHom.ext_int _ _
    have hFnmap : Fn.map φ = Fp := by dsimp [Fn, Fp]; rw [Polynomial.map_map, hφcomp]
    have hQmap : Q.map φ = (X : (ZMod p)[X]) ^ (2 * m) - 1 := by dsimp [Q, φ]; simp
    have hAmap : A.map φ = Fp ^ n - expand (ZMod p) n Fp := by
      dsimp [A]; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_expand, hFnmap]
    have hdegFp : Fp.natDegree ≤ e :=
      (Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := f)).trans hdeg
    have hreflFp : reflect e Fp = Fp ∨ reflect e Fp = -Fp := by
      rcases hrefl with hrefl | hrefl
      · left; dsimp [Fp]; rw [Polynomial.reflect_map, hrefl]
      · right; dsimp [Fp]; rw [Polynomial.reflect_map, hrefl]; simp
    rw [hQmap, hAmap]
    exact reciprocal_local_dvd p m t n hm hmo ht hn.1.pos (hcl p hp).1 (hcl p hp).2
      Fp e hdegFp hreflFp (modEq_2m_p2_sub_one hm hmo ht hn hp hcl)

/-- Specialization of Proposition 10.1 to `f(X) = X - 1` and any positive divisor `r ∣ m`. -/
theorem agrawal_of_prop_reciprocal {m t n r : ℕ} (hm : 1 < m) (hmo : Odd m)
    (ht : m ∣ t ^ 2 + 1) (hn : IsFullWilliams n)
    (hcl : ∀ p ∈ n.primeFactors, p % 48 = 35 ∧ p ≡ t [MOD m])
    (hr : r ∣ m) :
    r ∣ n ^ 2 + 1 ∧
      ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) := by
  obtain ⟨hmn, hpoly⟩ := prop_reciprocal hm hmo ht hn hcl
  refine ⟨hr.trans hmn, ?_⟩
  have hrefl : reflect 1 (X - 1 : ℤ[X]) = -(X - 1 : ℤ[X]) := by
    ext k
    rcases k with _ | _ | k <;> simp
  have hdeg : (X - 1 : ℤ[X]).natDegree ≤ 1 := by
    calc (X - 1 : ℤ[X]).natDegree ≤ max (X : ℤ[X]).natDegree (1 : ℤ[X]).natDegree :=
          natDegree_sub_le _ _
      _ = 1 := by simp
  have h2m := hpoly (X - 1) 1 hdeg (Or.inr hrefl)
  have hmap : (X - 1 : ℤ[X]).map (Int.castRingHom (ZMod n)) = (X - 1 : (ZMod n)[X]) := by
    simp
  have hexp : expand (ZMod n) n (X - 1 : (ZMod n)[X]) = (X ^ n - 1 : (ZMod n)[X]) := by
    simp
  rw [hmap, hexp] at h2m
  have hdvd : ((X : (ZMod n)[X]) ^ r - 1) ∣ ((X : (ZMod n)[X]) ^ (2 * m) - 1) := by
    obtain ⟨q, hq⟩ := hr.trans (show m ∣ 2 * m from ⟨2, by ring⟩)
    rw [hq, pow_mul]
    simpa [one_pow] using sub_dvd_pow_sub_pow ((X : (ZMod n)[X]) ^ r) 1 q
  exact hdvd.trans h2m

/-! ### Corollary 10.2 and Theorems 1.4–1.5 deductions -/

/-- Construct the combined progression `a mod M` for Corollary 10.2 given any finite
set `R` of primes `r ≡ 1 (mod 4)`, combining `2483 mod 5520` with a square root of
`-1` modulo `m = ∏_{r ∈ R ∪ {5}} r`. -/
theorem cor_fixedagrawal_local (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r % 4 = 1) :
    let m := ∏ r ∈ insert 5 R, r
    ∃ (M a t : ℕ), 0 < M ∧ Nat.Coprime a M ∧ m ∣ t ^ 2 + 1 ∧ 5520 ∣ M ∧ m ∣ M ∧
      a ≡ 2483 [MOD 5520] ∧ a ≡ t [MOD m] ∧
      ∀ n : ℕ, IsFullWilliams n → (∀ p ∈ n.primeFactors, p ≡ a [MOD M]) →
        (∀ p ∈ n.primeFactors, p % 5520 = 2483 ∧ p % 240 = 83 ∧ p % 48 = 35 ∧ p % 23 = 22) ∧
        AstraShunia.Condition12 n ∧
        AstraShunia.PassesStrongEnhanced n ∧
        AstraShunia.FibonacciMR n ∧
        m ∣ n ^ 2 + 1 ∧
        (∀ r ∈ insert 5 R, r ∣ n ^ 2 + 1 ∧
          ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) := by
  classical
  intro m
  set S := insert 5 R
  have hS_prime : ∀ r ∈ S, r.Prime := fun r hr => by
    rcases mem_insert.mp hr with rfl | hrR
    · exact Nat.prime_five
    · exact (hR r hrR).1
  have hS_mod4 : ∀ r ∈ S, r % 4 = 1 := fun r hr => by
    rcases mem_insert.mp hr with rfl | hrR
    · decide
    · exact (hR r hrR).2
  have hex_root : ∀ r ∈ S, ∃ x : ℕ, r ∣ x ^ 2 + 1 ∧ (r = 5 → x = 3) := by
    intro r hr
    by_cases h5 : r = 5
    · subst h5; exact ⟨3, by decide, fun _ => rfl⟩
    · haveI : Fact r.Prime := ⟨hS_prime r hr⟩
      have hne3 : r % 4 ≠ 3 := by have := hS_mod4 r hr; omega
      obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mpr hne3
      refine ⟨z.val, ?_, fun h => absurd h h5⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hz, neg_add_cancel]
  let tLoc (r : ℕ) : ℕ := if hr : r ∈ S then (hex_root r hr).choose else 1
  obtain ⟨t, _, ht_crt⟩ := crt_exists_unique hS_prime (fun _ => 1) tLoc
  have hm_eq : m = ∏ r ∈ S, r ^ (1 : ℕ) := by
    dsimp [m, S]; simp
  have ht_dvd : m ∣ t ^ 2 + 1 := by
    have hprod_dvd : ∀ r ∈ S, r ∣ t ^ 2 + 1 := by
      intro r hr
      have htr : t ≡ tLoc r [MOD r] := by simpa using ht_crt r hr
      have hroot : r ∣ (tLoc r) ^ 2 + 1 := by
        simp only [tLoc, dif_pos hr]
        exact (hex_root r hr).choose_spec.1
      exact (((htr.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hroot
    exact prod_primes_dvd (s := S) (t ^ 2 + 1)
      (fun r hr => (hS_prime r hr).prime) hprod_dvd
  have ht5 : t ≡ 3 [MOD 5] := by
    have h5S : 5 ∈ S := mem_insert_self 5 R
    have h1 : t ≡ tLoc 5 [MOD 5] := by simpa using ht_crt 5 h5S
    have h2 : tLoc 5 = 3 := by
      dsimp only [tLoc]
      rw [dif_pos h5S]
      exact (hex_root 5 h5S).choose_spec.2 rfl
    rwa [h2] at h1
  set S' := S.erase 5
  set m' := ∏ r ∈ S', r
  have hm_split : m = 5 * m' := by
    dsimp [m, m', S']
    exact (Finset.mul_prod_erase S id (mem_insert_self 5 R)).symm
  have hcop_m'_5520 : Nat.Coprime m' 5520 := by
    dsimp [m']
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨hr5, hrS⟩ := mem_erase.mp hr
    have hpr := hS_prime r hrS
    have hmod4 := hS_mod4 r hrS
    rw [hpr.coprime_iff_not_dvd]
    intro hd
    have hle : r ≤ 5520 := Nat.le_of_dvd (by decide) hd
    -- 5520 = 2^4 * 3 * 5 * 23, none of 2, 3, 23 is ≡ 1 (mod 4), and r ≠ 5
    have hfac : 5520 = 2 ^ 4 * 3 * 5 * 23 := by decide
    rw [hfac] at hd
    rcases hpr.dvd_mul.mp hd with h1 | h23
    · rcases hpr.dvd_mul.mp h1 with h2 | h5'
      · rcases hpr.dvd_mul.mp h2 with h2' | h3'
        · have := hpr.dvd_of_dvd_pow h2'
          have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp this
          omega
        · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3'
          omega
      · exact hr5 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_five).mp h5')
    · have := (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 23)).mp h23
      omega
  have hcop_5_m' : Nat.Coprime 5 m' :=
    (hcop_m'_5520.coprime_dvd_right (by decide : 5 ∣ 5520)).symm
  set M := 5520 * m'
  obtain ⟨a, ha5520, ham'⟩ := Nat.chineseRemainder hcop_m'_5520.symm 2483 t
  have ha_m : a ≡ t [MOD m] := by
    rw [hm_split]
    have ha5 : a ≡ t [MOD 5] :=
      (ha5520.of_dvd (by decide : 5 ∣ 5520)).trans ((by decide : 2483 ≡ 3 [MOD 5]).trans ht5.symm)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_5_m').mp ⟨ha5, ham'⟩
  have hM_pos : 0 < M := Nat.mul_pos (by decide) (prod_pos fun r hr => (hS_prime r (mem_erase.mp hr).2).pos)
  have hm_dvd_M : m ∣ M := by
    rw [hm_split]
    exact Nat.mul_dvd_mul (by decide : 5 ∣ 5520) dvd_rfl
  have ha_cop : Nat.Coprime a M := by
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.coprime_dvd_left dvd_rfl (by
        have h1 : Nat.gcd a 5520 = Nat.gcd 2483 5520 := ha5520.gcd_eq
        rw [Nat.coprime_iff_gcd_eq_one, h1]; decide)
    · dsimp [m']
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      have hpr := hS_prime r (mem_erase.mp hr).2
      have har : a ≡ t [MOD r] := ham'.of_dvd (dvd_prod_of_mem id hr)
      rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
      intro hd
      have hrt : r ∣ t := Nat.modEq_zero_iff_dvd.mp (har.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      have hrm : r ∣ m := dvd_prod_of_mem id (mem_erase.mp hr).2
      have hr1 : r ∣ 1 := by
        have hsq := hrm.trans ht_dvd
        simpa using Nat.dvd_sub hsq (dvd_pow hrt (by decide : 2 ≠ 0))
      exact hpr.not_dvd_one hr1
  have hm_gt1 : 1 < m := by
    have h5m : 5 ∣ m := hm_split ▸ dvd_mul_right 5 m'
    have hpos : 0 < m := prod_pos fun r hr => (hS_prime r hr).pos
    have := Nat.le_of_dvd hpos h5m
    omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    have hnd : ¬ 2 ∣ m := fun hd => by
      obtain ⟨r, hrS, h2r⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS_prime r hrS)).mp h2r
      have := hS_mod4 r hrS; omega
    omega
  refine ⟨M, a, t, hM_pos, ha_cop, ht_dvd, dvd_mul_right 5520 m', hm_dvd_M, ha5520, ha_m, ?_⟩
  intro n hn hall
  have h5520 : ∀ p ∈ n.primeFactors, p % 5520 = 2483 := fun p hp => by
    have h1 := ((hall p hp).of_dvd (dvd_mul_right 5520 m')).trans ha5520
    change p % 5520 = 2483 % 5520 at h1
    simpa using h1
  have hmods : ∀ p ∈ n.primeFactors,
      p % 5520 = 2483 ∧ p % 240 = 83 ∧ p % 48 = 35 ∧ p % 23 = 22 := fun p hp => by
    have h := h5520 p hp
    exact ⟨h, by omega, by omega, by omega⟩
  have hcond12 : AstraShunia.Condition12 n := by
    refine ⟨hn.1.2.1, hn.1.2.2.1, hn.1.2.2.2.1, fun p hp => ?_⟩
    have h := h5520 p hp
    exact ⟨by omega, hn.2 p hp⟩
  have h83 : ∀ p ∈ n.primeFactors, p % 240 = 83 := fun p hp => (hmods p hp).2.1
  have hcl : ∀ p ∈ n.primeFactors, p % 48 = 35 ∧ p ≡ t [MOD m] := fun p hp =>
    ⟨(hmods p hp).2.2.1, ((hall p hp).of_dvd hm_dvd_M).trans ha_m⟩
  have hrec := prop_reciprocal hm_gt1 hm_odd ht_dvd hn hcl
  refine ⟨hmods, hcond12, AstraShunia.strong_enhanced_of_83 hcond12 h83,
    AstraShunia.fibonacci_mr_of_83 hcond12 h83, hrec.1, fun r hr => ?_⟩
  exact agrawal_of_prop_reciprocal hm_gt1 hm_odd ht_dvd hn hcl (dvd_prod_of_mem id hr)

/-- **Theorem 1.5 deduction (per-member)**: every `n ∈ W*` produced by Theorem 9.1(ii)
for a prime `r ≥ 5` with `r ∣ t^2 + 1` and `n < 2^(θ r^(1/K))` (`K ≥ 1`, `0 < θ ≤ 1`)
satisfies Agrawal's congruence at `r`, `r ∣ n^2 + 1`, `(log₂ n)^K < r`, and both
the strong/enhanced Baillie--PSW and Fibonacci--Miller--Rabin tests. -/
theorem thm_growing_from_frob {K θ : ℝ} (hK : 1 ≤ K) (hθ : θ ≤ 1)
    {r t n : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (ht : r ∣ t ^ 2 + 1)
    (hn : IsFullWilliams n)
    (hfac : ∀ p ∈ n.primeFactors, p % 240 = 83 ∧ p ≡ t [MOD r])
    (hbound : (n : ℝ) < (2 : ℝ) ^ (θ * (r : ℝ) ^ K⁻¹)) :
    r ∣ n ^ 2 + 1 ∧
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) ∧
    (Real.logb 2 n) ^ K < (r : ℝ) ∧
    AstraShunia.PassesStrongEnhanced n ∧
    AstraShunia.FibonacciMR n := by
  have hcond12 : AstraShunia.Condition12 n :=
    ⟨hn.1.2.1, hn.1.2.2.1, hn.1.2.2.2.1, fun p hp => ⟨by have := (hfac p hp).1; omega, hn.2 p hp⟩⟩
  have hres : AstraShunia.Residues n r t :=
    ⟨hcond12, hr, hr5, ht, hfac⟩
  have hKpos : 0 < K := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) ^ K⁻¹ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr.pos) _
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1.pos
  have hlog_lt : Real.logb 2 n < θ * (r : ℝ) ^ K⁻¹ := by
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have hlog := Real.log_lt_log hnpos hbound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    exact hlog
  have hlog_nonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn.1.pos)
  have hlt1 : Real.logb 2 n < (r : ℝ) ^ K⁻¹ :=
    hlog_lt.trans_le (mul_le_of_le_one_left hrpos.le hθ)
  have hpow := Real.rpow_lt_rpow hlog_nonneg hlt1 hKpos
  rw [Real.rpow_inv_rpow (Nat.cast_nonneg _) hKpos.ne'] at hpow
  exact ⟨hres.square, hres.agrawal, hpow,
    AstraShunia.strong_enhanced_of_83 hcond12 (fun p hp => (hfac p hp).1),
    AstraShunia.fibonacci_mr_of_83 hcond12 (fun p hp => (hfac p hp).1)⟩

/-! ### Lemma 11.1: Universal binomial congruence -/

private lemma pow_eq_pow_prime_of_galois2 {p n : ℕ} [Fact p.Prime]
    (hple : p ≤ n) (hfull : p ^ 2 - 1 ∣ n - p) (y : GaloisField p 2) :
    y ^ n = y ^ p := by
  have hp : p.Prime := Fact.out
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by have := hp.pos; omega), zero_pow hp.ne_zero]
  · letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
      have h := GaloisField.card (p := p) (n := 2) (by decide)
      rwa [Nat.card_eq_fintype_card] at h
    have hyp2 : y ^ (p ^ 2) = y := by
      rw [← hcard]; exact FiniteField.pow_card y
    have hp2ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hyp2m1 : y ^ (p ^ 2 - 1) = 1 := by
      apply mul_right_cancel₀ hy
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp2ge, hyp2]
    obtain ⟨k, hk⟩ := hfull
    rw [← Nat.sub_add_cancel hple, hk, pow_add, pow_mul, hyp2m1, one_pow, one_mul]

private lemma local_universal_nonzero {p d n : ℕ} [Fact p.Prime]
    (hd : 0 < d) (hdp : d < p) (hdpp : d ∣ p + 1)
    (hple : p ≤ n) (hfull : p ^ 2 - 1 ∣ n - p)
    (b : ZMod p) (hb0 : b ≠ 0) (F : (ZMod p)[X]) :
    ((X : (ZMod p)[X]) ^ d - C b) ∣ F ^ n - expand (ZMod p) n F := by
  classical
  have hp : p.Prime := Fact.out
  let Q : (ZMod p)[X] := X ^ d - C b
  let A : (ZMod p)[X] := F ^ n - expand (ZMod p) n F
  let K := GaloisField p 2
  let α : ZMod p →+* K := algebraMap (ZMod p) K
  have hQmonic : Q.Monic := monic_X_pow_sub_C b hd.ne'
  have hp_ndvd_d : ¬ p ∣ d := fun h => by
    have := Nat.le_of_dvd hd h; omega
  have hQmap : Q.map α = (X : K[X]) ^ d - C (α b) := by
    dsimp [Q]; simp
  have hαb0 : α b ≠ 0 := by
    intro h; exact hb0 (α.injective (by simpa using h))
  have hQsep : (Q.map α).Separable := by
    rw [hQmap]
    exact separable_X_pow_sub_C' p d (α b) hp_ndvd_d hαb0
  -- Show X^d - C (α b) divides X^(p^2 - 1) - 1, hence divides X^(p^2) - X and splits in K
  have hq_mul : d * ((p - 1) * ((p + 1) / d)) = p ^ 2 - 1 := by
    have h1 := Williams.Local.prod_neighbors hp.one_le
    calc d * ((p - 1) * ((p + 1) / d))
        = (p - 1) * (d * ((p + 1) / d)) := by ring
      _ = (p - 1) * (p + 1) := by rw [Nat.mul_div_cancel' hdpp]
      _ = p ^ 2 - 1 := h1
  set q := (p - 1) * ((p + 1) / d)
  have hbq : (α b) ^ q = 1 := by
    dsimp [q]
    rw [pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one hb0, map_one, one_pow]
  have hbase_dvd : ((X : K[X]) ^ d - C (α b)) ∣ (X ^ (p ^ 2 - 1) - 1) := by
    have h := (Commute.all ((X : K[X]) ^ d) (C (α b))).sub_dvd_pow_sub_pow q
    rw [← pow_mul, hq_mul, ← C_pow, hbq, map_one] at h
    exact h
  have hp2ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hbig_eq : (X : K[X]) ^ (p ^ 2) - X = (X ^ (p ^ 2 - 1) - 1) * X := by
    rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp2ge]
  have hbig_ne0 : (X ^ (p ^ 2) - X : K[X]) ≠ 0 := by
    simpa using (FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := K) (n := 2)
      (by decide) hp.one_lt)
  have hcard : Nat.card K = p ^ 2 := GaloisField.card (p := p) (n := 2) (by decide)
  have hbigsplits : (X ^ (p ^ 2) - X : K[X]).Splits := by
    simpa [hcard] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
  have hQsplits : (Q.map α).Splits := by
    rw [hQmap]
    exact hbigsplits.of_dvd hbig_ne0 (by rw [hbig_eq]; exact dvd_mul_of_dvd_left hbase_dvd X)
  refine dvd_of_forall_roots_eval_zero α.injective Q A hQmonic hQmonic.ne_zero hQsplits hQsep
    (fun z _ => ?_)
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  dsimp [A]
  rw [eval₂_sub, eval₂_pow,
    show eval₂ α z (expand (ZMod p) n F) = eval₂ α (z ^ n) F by
      simpa [Polynomial.aeval_def] using (Polynomial.expand_aeval (R := ZMod p) n F z),
    pow_eq_pow_prime_of_galois2 hple hfull (eval₂ α z F),
    pow_eq_pow_prime_of_galois2 hple hfull z,
    eval₂_pow_card, sub_self]

private lemma zmod_poly_pow_prime {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X]) :
    F ^ p = expand (ZMod p) p F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
      rw [add_pow_char, map_add, hf, hg]
  | monomial k a =>
      rw [monomial_pow, ZMod.pow_card, expand_monomial, mul_comm]

private lemma local_universal_zero {p d n : ℕ} [Fact p.Prime]
    (hdp : d < p) (hpdiv : p ∣ n) (hpm1 : p - 1 ∣ n - 1) (hnpos : 0 < n) (F : (ZMod p)[X]) :
    ((X : (ZMod p)[X]) ^ d) ∣ F ^ n - expand (ZMod p) n F := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hpdiv
  let a : ZMod p := F.coeff 0
  have hFp_dvd : (X : (ZMod p)[X]) ^ d ∣ F ^ p - C a := by
    rw [zmod_poly_pow_prime, Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, coeff_C, Polynomial.coeff_expand hp.pos]
    by_cases hi0 : i = 0
    · subst hi0; simp [a]
    · have hnd : ¬ p ∣ i := fun hdvd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd; omega
      simp [hi0, hnd]
  have hFn_dvd : (X : (ZMod p)[X]) ^ d ∣ F ^ n - C (a ^ m) := by
    rw [hm, pow_mul, C_pow]
    exact hFp_dvd.trans (sub_dvd_pow_sub_pow (F ^ p) (C a) m)
  have ham : a ^ m = a := by
    have h1 : a ^ m = a ^ n := by
      rw [hm, pow_mul, ZMod.pow_card]
    rw [h1]
    by_cases ha : a = 0
    · rw [ha, zero_pow hnpos.ne']
    · obtain ⟨k, hk⟩ := hpm1
      rw [show n = (n - 1) + 1 by omega, pow_succ, hk, pow_mul,
        ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]
  rw [ham] at hFn_dvd
  have hExp_dvd : (X : (ZMod p)[X]) ^ d ∣ expand (ZMod p) n F - C a := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, coeff_C, Polynomial.coeff_expand hnpos]
    by_cases hi0 : i = 0
    · subst hi0; simp [a]
    · have hle : p ≤ n := Nat.le_of_dvd hnpos ⟨m, hm⟩
      have hnd : ¬ n ∣ i := fun hdvd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd; omega
      simp [hi0, hnd]
  have hsub : F ^ n - expand (ZMod p) n F = (F ^ n - C a) - (expand (ZMod p) n F - C a) := by
    ring
  rw [hsub]
  exact dvd_sub hFn_dvd hExp_dvd

/-- **Lemma 11.1**: For any positive integer `d`, `n ∈ W*` whose prime factors all
satisfy `p > d` and `d ∣ p + 1`, and any `b ∈ ℤ`, `f ∈ ℤ[X]`, we have
`f(X)^n ≡ f(X^n) (mod n, X^d - b)`. -/
theorem lem_universal {d n : ℕ} (hd : 0 < d) (hn : IsFullWilliams n)
    (hfac : ∀ p ∈ n.primeFactors, d < p ∧ d ∣ p + 1)
    (b : ℤ) (f : ℤ[X]) :
    ((X : (ZMod n)[X]) ^ d - C (b : ZMod n)) ∣
      (f.map (Int.castRingHom (ZMod n))) ^ n -
        expand (ZMod n) n (f.map (Int.castRingHom (ZMod n))) := by
  let Q : (ZMod n)[X] := (X : (ZMod n)[X]) ^ d - C (b : ZMod n)
  let Fn : (ZMod n)[X] := f.map (Int.castRingHom (ZMod n))
  let A : (ZMod n)[X] := Fn ^ n - expand (ZMod n) n Fn
  have hQmonic : Q.Monic := monic_X_pow_sub_C (b : ZMod n) hd.ne'
  refine dvd_of_forall_castHom_dvd hn.1.2.1 Q A hQmonic (fun p hp => ?_)
  haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let φ : ZMod n →+* ZMod p := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
  let Fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hφcomp : φ.comp (Int.castRingHom (ZMod n)) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hFnmap : Fn.map φ = Fp := by dsimp [Fn, Fp]; rw [Polynomial.map_map, hφcomp]
  have hQmap : Q.map φ = (X : (ZMod p)[X]) ^ d - C (b : ZMod p) := by
    dsimp [Q, φ]; simp
  have hAmap : A.map φ = Fp ^ n - expand (ZMod p) n Fp := by
    dsimp [A]; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_expand, hFnmap]
  rw [hQmap, hAmap]
  have hple : p ≤ n := Nat.le_of_dvd hn.1.pos (Nat.dvd_of_mem_primeFactors hp)
  by_cases hb0 : (b : ZMod p) = 0
  · rw [hb0, map_zero, sub_zero]
    exact local_universal_zero (hfac p hp).1 (Nat.dvd_of_mem_primeFactors hp)
      (hn.1.2.2.2.2 p hp).1 hn.1.pos Fp
  · exact local_universal_nonzero hd (hfac p hp).1 (hfac p hp).2 hple (hn.2 p hp)
      (b : ZMod p) hb0 Fp

/-! ### Corollary 11.2: Least missing divisor `r(n)` and Shunia's fixed-base test -/

/-- `r` is the least positive integer not dividing `n * (n - 1)`, i.e. `r = r(n)`. -/
def IsLeastMissing (r n : ℕ) : Prop :=
  1 ≤ r ∧ ¬ r ∣ n * (n - 1) ∧ ∀ j : ℕ, 1 ≤ j → j < r → j ∣ n * (n - 1)

/-- Every Williams number `n ∈ W` satisfies Fermat's congruence `2^(n - 1) ≡ 1 (mod n)`. -/
theorem pow_two_pred_mod_of_williams {n : ℕ} (hn : IsWilliams n) :
    2 ^ (n - 1) ≡ 1 [MOD n] := by
  have hc := hn.carmichael 2
  have h2n : (2 : ℤ) ^ n - 2 = 2 * ((2 : ℤ) ^ (n - 1) - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by have := hn.pos; omega]
    rw [pow_succ]; ring
  rw [h2n] at hc
  have hcop : IsCoprime (n : ℤ) 2 := by
    exact Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_two_right.mpr hn.1)
  have hdvd : (n : ℤ) ∣ (2 : ℤ) ^ (n - 1) - 1 := hcop.dvd_of_dvd_mul_left hc
  rw [Nat.modEq_iff_dvd]
  push_cast
  simpa using dvd_neg.mpr hdvd

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ s.lcm f ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    constructor
    · intro hd
      have hmul : p ∣ f a * s.lcm f :=
        hd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · exact ⟨a, mem_insert_self a s, h1⟩
      · obtain ⟨x, hx, hpx⟩ := ih.mp h2
        exact ⟨x, mem_insert_of_mem hx, hpx⟩
    · rintro ⟨x, hx, hpx⟩
      rcases mem_insert.mp hx with rfl | hxs
      · exact hpx.trans (Nat.dvd_lcm_left _ _)
      · exact (ih.mpr ⟨x, hxs, hpx⟩).trans (Nat.dvd_lcm_right _ _)

/-- **Corollary 11.2 (fixed odd prime `r`)**: for any odd prime `r`, construct a reduced
class `a mod m` (`m = r · lcm(1, ..., r - 1)`) such that every `n ∈ W*` whose prime factors
all exceed `r` and satisfy `p ≡ a (mod m)` satisfies `r(n) = r`, `2^(n - 1) ≡ 1 (mod n)`,
and Shunia's fixed-base congruence `(1 + X)^n ≡ 1 + X^n (mod n, X^r - 2)` (and in fact
Lemma 11.1 for every `b ∈ ℤ`, `f ∈ ℤ[X]`). -/
theorem cor_missing_fixed_odd_prime {r : ℕ} (hr : r.Prime) (hr_odd : Odd r) :
    let m := r * (Finset.Icc 1 (r - 1)).lcm id
    ∃ a : ℕ, 0 < m ∧ Nat.Coprime a m ∧
      ∀ n : ℕ, IsFullWilliams n →
        (∀ p ∈ n.primeFactors, r < p ∧ p ≡ a [MOD m]) →
        IsLeastMissing r n ∧
        2 ^ (n - 1) ≡ 1 [MOD n] ∧
        ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n) := by
  intro m
  set L := (Finset.Icc 1 (r - 1)).lcm id
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    obtain ⟨t, ht⟩ := hr_odd
    omega
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h0
    have h1 : 1 ∣ L := Finset.dvd_lcm (show 1 ∈ Finset.Icc 1 (r - 1) by simp; omega)
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, hj, hj0⟩ := h0
    simp only [mem_Icc, id_eq] at hj hj0
    omega
  have hm_pos : 0 < m := Nat.mul_pos hr.pos hL_pos
  have hcop : Nat.Coprime r L := by
    rw [hr.coprime_iff_not_dvd]
    intro hd
    obtain ⟨j, hj, hrj⟩ := (prime_dvd_finset_lcm_iff hr _ _).mp hd
    simp only [mem_Icc, id_eq] at hj hrj
    have := Nat.le_of_dvd (by omega) hrj
    omega
  obtain ⟨a, ha_r, ha_L⟩ := Nat.chineseRemainder hcop (r - 1) 1
  have ha_cop : Nat.Coprime a m := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
      intro hd
      have h1 := ha_r.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
      have h2 : r ∣ r - 1 := Nat.modEq_zero_iff_dvd.mp h1
      have := Nat.le_of_dvd (by omega) h2
      omega
    · have h1 : Nat.gcd a L = Nat.gcd 1 L := ha_L.gcd_eq
      rw [Nat.coprime_iff_gcd_eq_one, h1, Nat.gcd_one_left]
  have ha_sq : a ^ 2 ≡ 1 [MOD m] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    refine ⟨?_, ?_⟩
    · have h1 := ha_r.pow 2
      have h2 : (r - 1) ^ 2 ≡ 1 [MOD r] := by
        rw [Nat.modEq_iff_dvd]
        have hr1 : 1 ≤ r := hr.one_le
        refine ⟨2 - (r : ℤ), ?_⟩
        have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr1
        push_cast [hcast]; ring
      exact h1.trans h2
    · simpa using ha_L.pow 2
  refine ⟨a, hm_pos, ha_cop, fun n hn hall => ?_⟩
  have hn_mod_m : n ≡ a [MOD m] := by
    have hprod := Nat.ModEq.prod (fun p hp => (hall p hp).2)
    rw [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at hprod
    exact hprod.trans (pow_odd_modEq_self hn.odd_card ha_sq)
  have hn_L : n ≡ 1 [MOD L] := (hn_mod_m.of_dvd (dvd_mul_left L r)).trans ha_L
  have hn_r : n ≡ r - 1 [MOD r] := (hn_mod_m.of_dvd (dvd_mul_right r L)).trans ha_r
  have hmiss : IsLeastMissing r n := by
    refine ⟨hr.one_le, ?_, ?_⟩
    · intro hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have hmod := hn_r.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1)
        have := Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp hmod)
        omega
      · have hn1 : n - 1 ≡ r - 2 [MOD r] := by
          have hn_mod : n % r = r - 1 := by
            have h := hn_r
            change n % r = (r - 1) % r at h
            rw [Nat.mod_eq_of_lt (show r - 1 < r by omega)] at h
            exact h
          have hdiv := Nat.div_add_mod n r
          have hsub : n - 1 = r * (n / r) + (r - 2) := by omega
          change (n - 1) % r = (r - 2) % r
          rw [hsub, Nat.mul_add_mod]
        have hmod := hn1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2)
        have := Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp hmod)
        omega
    · intro j hj1 hjr
      have hjL : j ∣ L := Finset.dvd_lcm (show j ∈ Finset.Icc 1 (r - 1) by simp; omega)
      have hj_n1 : j ∣ n - 1 := by
        have h1 := hn_L.of_dvd hjL
        exact (Nat.modEq_iff_dvd' hn.1.pos).mp h1.symm
      exact dvd_mul_of_dvd_right hj_n1 n
  have hfac_u : ∀ p ∈ n.primeFactors, r < p ∧ r ∣ p + 1 := fun p hp => by
    refine ⟨(hall p hp).1, ?_⟩
    have hpr : p ≡ r - 1 [MOD r] := ((hall p hp).2.of_dvd (dvd_mul_right r L)).trans ha_r
    have h1 := hpr.add_right 1
    rw [Nat.sub_add_cancel hr.one_le] at h1
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have huniv := lem_universal hr.pos hn hfac_u 2 (1 + X)
  have hmap : (1 + X : ℤ[X]).map (Int.castRingHom (ZMod n)) = (1 + X : (ZMod n)[X]) := by simp
  have hexp : expand (ZMod n) n (1 + X : (ZMod n)[X]) = (1 + X ^ n : (ZMod n)[X]) := by simp
  rw [hmap, hexp] at huniv
  exact ⟨hmiss, pow_two_pred_mod_of_williams hn.1, by simpa using huniv⟩

/-- **Corollary 11.2 (`r = 4`)**: every `n ∈ W*` whose prime factors all satisfy
`p ≡ 7 (mod 12)` satisfies `r(n) = 4`, `2^(n - 1) ≡ 1 (mod n)`, and
`(1 + X)^n ≡ 1 + X^n (mod n, X^4 - 2)`. -/
theorem cor_missing_four {n : ℕ} (hn : IsFullWilliams n)
    (h12 : ∀ p ∈ n.primeFactors, p % 12 = 7) :
    IsLeastMissing 4 n ∧
    2 ^ (n - 1) ≡ 1 [MOD n] ∧
    ((X : (ZMod n)[X]) ^ 4 - C 2) ∣ (1 + X) ^ n - (1 + X ^ n) := by
  have hn12 : n ≡ 7 [MOD 12] := by
    have hprod := Nat.ModEq.prod (fun p hp => show p ≡ 7 [MOD 12] from h12 p hp)
    rw [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at hprod
    exact hprod.trans (pow_odd_modEq_self hn.odd_card (by decide : 7 ^ 2 ≡ 1 [MOD 12]))
  have hn12' : n % 12 = 7 := by simpa [Nat.ModEq] using hn12
  have hmiss : IsLeastMissing 4 n := by
    refine ⟨by decide, ?_, ?_⟩
    · intro hd
      have hmod := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.mul_mod] at hmod
      have h1 : n % 4 = 3 := by omega
      have h2 : (n - 1) % 4 = 2 := by omega
      rw [h1, h2] at hmod
      omega
    · intro j hj1 hj4
      interval_cases j
      · exact one_dvd _
      · exact even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
      · exact dvd_mul_of_dvd_right (show 3 ∣ n - 1 by omega) n
  have hfac_u : ∀ p ∈ n.primeFactors, 4 < p ∧ 4 ∣ p + 1 := fun p hp => by
    have := h12 p hp
    exact ⟨by omega, by omega⟩
  have huniv := lem_universal (by decide : 0 < 4) hn hfac_u 2 (1 + X)
  have hmap : (1 + X : ℤ[X]).map (Int.castRingHom (ZMod n)) = (1 + X : (ZMod n)[X]) := by simp
  have hexp : expand (ZMod n) n (1 + X : (ZMod n)[X]) = (1 + X ^ n : (ZMod n)[X]) := by simp
  rw [hmap, hexp] at huniv
  exact ⟨hmiss, pow_two_pred_mod_of_williams hn.1, by simpa using huniv⟩

/-- **Corollary 11.2 (`r = 3` via `11 mod 24`)**: every `n ∈ W*` whose prime factors all
satisfy `p ≡ 11 (mod 24)` satisfies `r(n) = 3`, `2^(n - 1) ≡ 1 (mod n)`, and
`(1 + X)^n ≡ 1 + X^n (mod n, X^3 - 2)`. -/
theorem cor_missing_three {n : ℕ} (hn : IsFullWilliams n)
    (h24 : ∀ p ∈ n.primeFactors, p % 24 = 11) :
    IsLeastMissing 3 n ∧
    2 ^ (n - 1) ≡ 1 [MOD n] ∧
    ((X : (ZMod n)[X]) ^ 3 - C 2) ∣ (1 + X) ^ n - (1 + X ^ n) := by
  have hn24 : n ≡ 11 [MOD 24] := by
    have hprod := Nat.ModEq.prod (fun p hp => show p ≡ 11 [MOD 24] from h24 p hp)
    rw [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at hprod
    exact hprod.trans (pow_odd_modEq_self hn.odd_card (by decide : 11 ^ 2 ≡ 1 [MOD 24]))
  have hn24' : n % 24 = 11 := by simpa [Nat.ModEq] using hn24
  have hmiss : IsLeastMissing 3 n := by
    refine ⟨by decide, ?_, ?_⟩
    · intro hd
      rcases Nat.prime_three.dvd_mul.mp hd with h1 | h2 <;> omega
    · intro j hj1 hj3
      interval_cases j
      · exact one_dvd _
      · exact even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have hfac_u : ∀ p ∈ n.primeFactors, 3 < p ∧ 3 ∣ p + 1 := fun p hp => by
    have := h24 p hp
    exact ⟨by omega, by omega⟩
  have huniv := lem_universal (by decide : 0 < 3) hn hfac_u 2 (1 + X)
  have hmap : (1 + X : ℤ[X]).map (Int.castRingHom (ZMod n)) = (1 + X : (ZMod n)[X]) := by simp
  have hexp : expand (ZMod n) n (1 + X : (ZMod n)[X]) = (1 + X ^ n : (ZMod n)[X]) := by simp
  rw [hmap, hexp] at huniv
  exact ⟨hmiss, pow_two_pred_mod_of_williams hn.1, by simpa using huniv⟩

/-! #### General local-lift construction for Corollary 11.2 (part 2) -/

private lemma modEq_inv_exists {m a b : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ t < m, a * t ≡ b [MOD m] := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime a hcop
  let x : ZMod m := (u⁻¹ : (ZMod m)ˣ) * (b : ZMod m)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp only [x]
  rw [← mul_assoc]
  have hu : (a : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
    have : (a : ZMod m) = (u : ZMod m) := by simp [u]
    rw [this, Units.mul_inv]
  rw [hu, one_mul]

private lemma local_missing_pair {r s : ℕ} (_hr : r.Prime) (hr7 : 7 ≤ r) (hs : s < r) :
    ∃ j₁ j₂ : ℕ, 1 ≤ j₁ ∧ j₁ < r ∧ 1 ≤ j₂ ∧ j₂ < r ∧
      (j₁ * r - 1) * (j₂ * r - 1) ≡ 1 + s * r [MOD r ^ 2] := by
  have hmul : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → 1 ≤ j₂ → r ∣ j₁ + j₂ + s →
      (j₁ * r - 1) * (j₂ * r - 1) ≡ 1 + s * r [MOD r ^ 2] := by
    intro j₁ j₂ hj₁ hj₂ hd
    obtain ⟨q, hq⟩ := hd
    rw [Nat.modEq_iff_dvd]
    have h1 : 1 ≤ j₁ * r := by nlinarith
    have h2 : 1 ≤ j₂ * r := by nlinarith
    refine ⟨((q : ℤ) - (j₁ : ℤ) * (j₂ : ℤ)), ?_⟩
    have hc1 : ((j₁ * r - 1 : ℕ) : ℤ) = (j₁ : ℤ) * r - 1 := by
      rw [Int.ofNat_sub h1]; push_cast; ring
    have hc2 : ((j₂ * r - 1 : ℕ) : ℤ) = (j₂ : ℤ) * r - 1 := by
      rw [Int.ofNat_sub h2]; push_cast; ring
    have hqZ : (j₁ : ℤ) + j₂ + s = r * q := by exact_mod_cast hq
    push_cast [hc1, hc2]
    linear_combination (r : ℤ) * hqZ
  by_cases hs0 : s = 0
  · subst hs0
    exact ⟨1, r - 1, by omega, by omega, by omega, by omega,
      hmul 1 (r - 1) (by omega) (by omega) ⟨1, by omega⟩⟩
  · by_cases hs1 : s = r - 1
    · subst hs1
      exact ⟨2, r - 1, by omega, by omega, by omega, by omega,
        hmul 2 (r - 1) (by omega) (by omega) ⟨2, by omega⟩⟩
    · exact ⟨1, r - 1 - s, by omega, by omega, by omega, by omega,
        hmul 1 (r - 1 - s) (by omega) (by omega) ⟨1, by omega⟩⟩

private lemma prime_sq_not_dvd_finset_lcm {r y : ℕ} (hr : r.Prime) (hry : y / 2 < r) :
    ¬ r ^ 2 ∣ (Finset.Icc 1 y).lcm id := by
  classical
  have h1 : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j ∧ j ≤ y) → ¬ r ^ 2 ∣ s.lcm id := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ hd
      rw [Finset.lcm_empty] at hd
      have := Nat.le_of_dvd (by decide) hd
      nlinarith [hr.two_le]
    | @insert a s ha ih =>
      intro hbounds hd
      rw [Finset.lcm_insert] at hd
      change r ^ 2 ∣ Nat.lcm a (s.lcm id) at hd
      have ha_pos : a ≠ 0 := by have := hbounds a (mem_insert_self a s); omega
      have hs_pos : s.lcm id ≠ 0 := by
        intro hs0
        rw [Finset.lcm_eq_zero_iff] at hs0
        obtain ⟨j, hj, hj0⟩ := hs0
        have := hbounds j (mem_insert_of_mem hj)
        simp only [id_eq] at hj0; omega
      have hlcm_pos : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha_pos hs_pos
      have hfac := (hr.pow_dvd_iff_le_factorization hlcm_pos).mp hd
      rw [Nat.factorization_lcm ha_pos hs_pos, Finsupp.sup_apply] at hfac
      rcases le_max_iff.mp hfac with ha2 | hs2
      · have hra : r ^ 2 ∣ a := (hr.pow_dvd_iff_le_factorization ha_pos).mpr ha2
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha_pos) hra
        have hay := (hbounds a (mem_insert_self a s)).2
        have hr2 : 2 ≤ r := hr.two_le
        have h2r : y < 2 * r := by omega
        nlinarith
      · exact ih (fun j hj => hbounds j (mem_insert_of_mem hj))
          ((hr.pow_dvd_iff_le_factorization hs_pos).mpr hs2)
  exact h1 _ (fun j hj => mem_Icc.mp hj)

private structure MissingLocalData (r k : ℕ) where
  a₁ : ℕ → ℕ
  a₂ : ℕ → ℕ
  Lr_nonempty : ((Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r)).Nonempty
  Lr_card : ((Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r)).card = r - 1
  Lr_props : ∀ b ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r),
    b < r ^ 2 ∧ Nat.Coprime b r ∧ b % r = r - 1 ∧ b % r ^ 2 ≠ r ^ 2 - 1
  Lr_iff : ∀ b < r ^ 2,
    b ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r) ↔
      b % r = r - 1 ∧ b ≠ r ^ 2 - 1
  pair_spec : ∀ b ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r),
    Nat.Coprime (a₁ b) r ∧ Nat.Coprime (a₂ b) r ∧
    a₁ b % r = r - 1 ∧ a₁ b % r ^ 2 ≠ r ^ 2 - 1 ∧
    a₂ b % r = r - 1 ∧ a₂ b % r ^ 2 ≠ r ^ 2 - 1 ∧
    r ^ 2 - 1 ≡ (r - 1) * a₁ b * a₂ b * b ^ (k - 3) [MOD r ^ 2]

private lemma missing_prime_local_data {r k : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    Nonempty (MissingLocalData r k) := by
  classical
  let Lr := (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r)
  have hLr_lt : ∀ b ∈ Lr, b < r ^ 2 := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [mem_Ico] at hj
    have hmul : (j + 1) * r ≤ (r - 1) * r := Nat.mul_le_mul_right r (by omega)
    have hsq : (r - 1) * r + r = r ^ 2 := by zify [hr.one_le]; ring
    nlinarith
  have hLr_iff : ∀ b < r ^ 2, b ∈ Lr ↔ b % r = r - 1 ∧ b ≠ r ^ 2 - 1 := by
    intro b hb
    constructor
    · intro hmem
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
      rw [mem_Ico] at hj
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · have hmul : (j + 1) * r ≤ (r - 1) * r := Nat.mul_le_mul_right r (by omega)
        have hsq : (r - 1) * r + (r - 1) = r ^ 2 - 1 := by
          zify [hr.one_le, show 1 ≤ r ^ 2 by nlinarith]; ring
        have hjlt : j * r < (r - 1) * r := Nat.mul_lt_mul_of_pos_right (by omega) hr.pos
        omega
    · rintro ⟨hmod, hne⟩
      refine mem_image.mpr ⟨b / r, mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
      · have hdiv := Nat.div_add_mod b r
        have hlt : b / r < r := (Nat.div_lt_iff_lt_mul hr.pos).mpr (by simpa [sq] using hb)
        by_contra hge
        have heq : b / r = r - 1 := by omega
        have hb_eq : b = r ^ 2 - 1 := by
          have hsq : r * (r - 1) + (r - 1) = r ^ 2 - 1 := by
            zify [hr.one_le, show 1 ≤ r ^ 2 by nlinarith]; ring
          rw [heq, hmod] at hdiv
          omega
        exact hne hb_eq
      · have hdiv := Nat.div_add_mod b r
        rw [hmod, mul_comm] at hdiv
        omega
  have hLr_card : Lr.card = r - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h; nlinarith
  have hLr_ne : Lr.Nonempty := Finset.card_pos.mp (by omega)
  have hLr_props : ∀ b ∈ Lr, b < r ^ 2 ∧ Nat.Coprime b r ∧ b % r = r - 1 ∧ b % r ^ 2 ≠ r ^ 2 - 1 := by
    intro b hb
    have hlt := hLr_lt b hb
    obtain ⟨hmod, hne⟩ := (hLr_iff b hlt).mp hb
    refine ⟨hlt, ?_, hmod, by rwa [Nat.mod_eq_of_lt hlt]⟩
    rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
    intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hex_pair : ∀ b ∈ Lr, ∃ a₁ a₂ : ℕ, Nat.Coprime a₁ r ∧ Nat.Coprime a₂ r ∧
      a₁ % r = r - 1 ∧ a₁ % r ^ 2 ≠ r ^ 2 - 1 ∧
      a₂ % r = r - 1 ∧ a₂ % r ^ 2 ≠ r ^ 2 - 1 ∧
      r ^ 2 - 1 ≡ (r - 1) * a₁ * a₂ * b ^ (k - 3) [MOD r ^ 2] := by
    intro b hb
    obtain ⟨_, hb_cop, hb_mod, _⟩ := hLr_props b hb
    have hrm1_cop : Nat.Coprime (r - 1) r := by
      rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hbase_cop : Nat.Coprime ((r - 1) * b ^ (k - 3)) (r ^ 2) :=
      (hrm1_cop.mul_left (hb_cop.pow_left _)).pow_right 2
    obtain ⟨t, ht_lt, ht_mod⟩ :=
      modEq_inv_exists (pow_pos hr.pos 2) hbase_cop (b := r ^ 2 - 1)
    -- Show t ≡ 1 [MOD r]
    have ht_mod_r : t % r = 1 := by
      have hk3_even : Even (k - 3) := by obtain ⟨m, hm⟩ := hk_odd; exact ⟨m - 1, by omega⟩
      have hb_pow : b ^ (k - 3) ≡ 1 [MOD r] := by
        obtain ⟨m, hm⟩ := hk3_even
        rw [hm, show m + m = 2 * m by omega, pow_mul]
        have hsq : b ^ 2 ≡ 1 [MOD r] := by
          have h1 : b ≡ r - 1 [MOD r] := by
            change b % r = (r - 1) % r; rw [hb_mod, Nat.mod_eq_of_lt (by omega)]
          have h2 : (r - 1) ^ 2 ≡ 1 [MOD r] := by
            rw [Nat.modEq_iff_dvd]
            refine ⟨2 - (r : ℤ), ?_⟩
            have hc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr.one_le
            push_cast [hc]; ring
          exact (h1.pow 2).trans h2
        simpa using hsq.pow m
      have hrm1_r2 : r ^ 2 - 1 ≡ r - 1 [MOD r] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨1 - (r : ℤ), ?_⟩
        have hc1 : ((r ^ 2 - 1 : ℕ) : ℤ) = (r : ℤ) ^ 2 - 1 := Int.ofNat_sub (by nlinarith)
        have hc2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr.one_le
        rw [hc1, hc2]; ring
      have h1 : (r - 1) * b ^ (k - 3) * t ≡ (r - 1) * b ^ (k - 3) * 1 [MOD r] := by
        have htr := (ht_mod.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))).trans hrm1_r2
        have h2 : (r - 1) * b ^ (k - 3) * 1 ≡ r - 1 [MOD r] := by
          simpa using hb_pow.mul_left (r - 1)
        exact htr.trans h2.symm
      have h2 := Nat.ModEq.cancel_left_of_coprime
        (hbase_cop.coprime_dvd_right (dvd_pow_self r (by decide : 2 ≠ 0))).symm h1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr.one_lt] using h2
    set s := t / r
    have hs_lt : s < r := (Nat.div_lt_iff_lt_mul hr.pos).mpr (by simpa [sq] using ht_lt)
    have ht_eq : t = 1 + s * r := by
      have hdiv := Nat.div_add_mod t r
      dsimp [s]
      rw [ht_mod_r] at hdiv
      linarith
    obtain ⟨j₁, j₂, hj₁1, hj₁r, hj₂1, hj₂r, hprod⟩ := local_missing_pair hr hr7 hs_lt
    have hsq_r : (r - 1) * r + r = r ^ 2 := by zify [hr.one_le]; ring
    have hj₁_le : j₁ * r ≤ (r - 1) * r := Nat.mul_le_mul_right r (by omega)
    have hj₂_le : j₂ * r ≤ (r - 1) * r := Nat.mul_le_mul_right r (by omega)
    refine ⟨j₁ * r - 1, j₂ * r - 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
      intro hd
      have h1 : r ∣ j₁ * r - (j₁ * r - 1) := Nat.dvd_sub (dvd_mul_left r j₁) hd
      have : 1 ≤ j₁ * r := by nlinarith
      rw [show j₁ * r - (j₁ * r - 1) = 1 by omega] at h1
      exact hr.not_dvd_one h1
    · rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
      intro hd
      have h1 : r ∣ j₂ * r - (j₂ * r - 1) := Nat.dvd_sub (dvd_mul_left r j₂) hd
      have : 1 ≤ j₂ * r := by nlinarith
      rw [show j₂ * r - (j₂ * r - 1) = 1 by omega] at h1
      exact hr.not_dvd_one h1
    · have : j₁ * r - 1 = (r - 1) + (j₁ - 1) * r := by
        zify [hj₁1, hr.one_le, show 1 ≤ j₁ * r by nlinarith]; ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : j₂ * r - 1 = (r - 1) + (j₂ - 1) * r := by
        zify [hj₂1, hr.one_le, show 1 ≤ j₂ * r by nlinarith]; ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hrearr : (r - 1) * (j₁ * r - 1) * (j₂ * r - 1) * b ^ (k - 3) =
          (r - 1) * b ^ (k - 3) * ((j₁ * r - 1) * (j₂ * r - 1)) := by ring
      rw [hrearr]
      exact ht_mod.symm.trans ((Nat.ModEq.refl _).mul (ht_eq ▸ hprod.symm))
  exact ⟨{
    a₁ := fun b => if hb : b ∈ Lr then (hex_pair b hb).choose else 1
    a₂ := fun b => if hb : b ∈ Lr then (hex_pair b hb).choose_spec.choose else 1
    Lr_nonempty := hLr_ne
    Lr_card := hLr_card
    Lr_props := hLr_props
    Lr_iff := hLr_iff
    pair_spec := fun b hb => by
      rw [dif_pos hb, dif_pos hb]
      exact (hex_pair b hb).choose_spec.choose_spec
  }⟩

private lemma coprime_of_modEq_gen {a b m : ℕ} (h : a ≡ b [MOD m]) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, h.gcd_eq]

private lemma val_sq_sub_one_eq_one_of_mod_neg_one {r p : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hp : p.Prime) (hmod1 : p % r = r - 1) (hmod2 : p % r ^ 2 ≠ r ^ 2 - 1) :
    (p ^ 2 - 1).factorization r = 1 := by
  have hp2_gt : 1 < p ^ 2 := by nlinarith [hp.two_le]
  have hp2_ne : p ^ 2 - 1 ≠ 0 := by omega
  have h1 : r ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod, hmod1, Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self])
  have hge1 : 1 ≤ (p ^ 2 - 1).factorization r :=
    (hr.pow_dvd_iff_le_factorization hp2_ne).mp
      (by rw [pow_one, ← Williams.Local.prod_neighbors hp.one_le]; exact dvd_mul_of_dvd_right h1 _)
  have hlt2 : ¬ 2 ≤ (p ^ 2 - 1).factorization r := fun h2 => by
    have hd2 : r ^ 2 ∣ (p - 1) * (p + 1) := by
      rw [Williams.Local.prod_neighbors hp.one_le]
      exact (hr.pow_dvd_iff_le_factorization hp2_ne).mpr h2
    have hcop_pm1 : Nat.Coprime (r ^ 2) (p - 1) := by
      apply Nat.Coprime.pow_left
      rw [hr.coprime_iff_not_dvd]
      intro hd
      have h0 := Nat.mod_eq_zero_of_dvd hd
      have hdiv := Nat.div_add_mod p r
      have he : p - 1 = r * (p / r) + (r - 2) := by omega
      have hpm1 : (p - 1) % r = r - 2 := by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have hd_pp1 : r ^ 2 ∣ p + 1 := hcop_pm1.dvd_of_dvd_mul_left hd2
    have hmod0 := Nat.mod_eq_zero_of_dvd hd_pp1
    have hr2 : 49 ≤ r ^ 2 := by nlinarith
    have hdiv := Nat.div_add_mod (p + 1) (r ^ 2)
    rw [hmod0, add_zero] at hdiv
    have hqpos : 1 ≤ (p + 1) / r ^ 2 := by
      rcases Nat.eq_zero_or_pos ((p + 1) / r ^ 2) with h0 | hpos
      · rw [h0, mul_zero] at hdiv; omega
      · exact hpos
    have he : p = r ^ 2 * ((p + 1) / r ^ 2 - 1) + (r ^ 2 - 1) := by
      zify [hqpos, show 1 ≤ r ^ 2 by omega] at hdiv ⊢
      linarith
    have hp_r2 : p % r ^ 2 = r ^ 2 - 1 := by
      rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact hmod2 hp_r2
  omega

private lemma mod_sub_one_of_mod_eq {b M r : ℕ} (hr : 7 ≤ r) (hbr : b % r = r - 1)
    (hMr : r ∣ M) (hpos : 1 ≤ b + M) : (b + M - 1) % r = r - 2 := by
  have hM0 := Nat.mod_eq_zero_of_dvd hMr
  have h1 : (b + M) % r = r - 1 := by
    rw [Nat.add_mod, hbr, hM0, add_zero, Nat.mod_eq_of_lt (by omega)]
  have hdiv := Nat.div_add_mod (b + M) r
  have he : b + M - 1 = r * ((b + M) / r) + (r - 2) := by omega
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma mod_eq_sub_one_of_add_sub_one_mod {b q : ℕ} (hq : 7 ≤ q)
    (h : (b + q - 1) % q = q - 2) : b % q = q - 1 := by
  have hdiv := Nat.div_add_mod b q
  have hlt := Nat.mod_lt b (by omega : 0 < q)
  have he : b + q - 1 = (b % q + q - 1) + q * (b / q) := by omega
  rw [he, Nat.add_mul_mod_self_left] at h
  by_cases hb0 : b % q = 0
  · rw [hb0] at h
    rw [Nat.mod_eq_of_lt (by omega : 0 + q - 1 < q)] at h
    omega
  · have he' : b % q + q - 1 = (b % q - 1) + q := by omega
    rw [he', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b % q - 1 < q)] at h
    omega

private lemma val_sub_one_eq_of_modEq_two {n t : ℕ} (_ht : 1 ≤ t) (hn1 : 1 < n)
    (hmod : n ≡ 1 + 2 ^ t [MOD 2 ^ (t + 1)]) : (n - 1).factorization 2 = t := by
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hsub : n - 1 ≡ 2 ^ t [MOD 2 ^ (t + 1)] := by
    rw [Nat.modEq_iff_dvd] at hmod ⊢
    rw [Int.ofNat_sub hn1.le]
    convert hmod using 1
    push_cast; ring
  have hge : t ≤ (n - 1).factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hn1_ne).mp
    exact Nat.modEq_zero_iff_dvd.mp ((hsub.of_dvd (pow_dvd_pow 2 (Nat.le_succ t))).trans
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hlt : ¬ t + 1 ≤ (n - 1).factorization 2 := fun h => by
    have hd : 2 ^ (t + 1) ∣ n - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hn1_ne).mpr h
    have hd2 : 2 ^ (t + 1) ∣ 2 ^ t :=
      Nat.modEq_zero_iff_dvd.mp (hsub.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    have hle := Nat.le_of_dvd (pow_pos (by decide) t) hd2
    have hlt' : 2 ^ t < 2 ^ (t + 1) := by rw [pow_succ]; have := pow_pos (by decide : 0 < 2) t; omega
    omega
  omega

private lemma pred_modEq_pred_of_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : b ∣ a) :
    a - 1 ≡ b - 1 [MOD b] := by
  obtain ⟨q, hq⟩ := h
  rw [Nat.modEq_iff_dvd]
  refine ⟨1 - (q : ℤ), ?_⟩
  rw [Int.ofNat_sub ha, Int.ofNat_sub hb]
  have hqZ : (a : ℤ) = (b : ℤ) * q := by exact_mod_cast hq
  rw [hqZ]; ring

private lemma not_dvd_mul_pred_of_mod_neg_one {d n : ℕ} (hd : d.Prime) (hd7 : 7 ≤ d)
    (hn : 0 < n) (hmod : n % d = d - 1) : ¬ d ∣ n * (n - 1) := by
  intro hdvd
  rcases hd.dvd_mul.mp hdvd with h1 | h2
  · have := Nat.mod_eq_zero_of_dvd h1; omega
  · have h0 := Nat.mod_eq_zero_of_dvd h2
    have hdiv := Nat.div_add_mod n d
    have he : n - 1 = d * (n / d) + (d - 2) := by omega
    have : (n - 1) % d = d - 2 := by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma omegaR_card {R : Finset ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_ge7 : ∀ r ∈ R, 7 ≤ r) :
    ((Finset.range ((∏ r ∈ R, r) ^ 2)).filter
      (fun x => ∀ r ∈ R, x % r = r - 1 ∧ x % r ^ 2 ≠ r ^ 2 - 1)).card =
      ∏ r ∈ R, (r - 1) := by
  classical
  set Rprod := ∏ r ∈ R, r
  have hR2_eq : Rprod ^ 2 = ∏ r ∈ R, r ^ 2 := by dsimp [Rprod]; rw [Finset.prod_pow]
  have hloc := fun (r : ℕ) (hr : r ∈ R) =>
    Classical.choice (missing_prime_local_data (hR_prime r hr) (hR_ge7 r hr) (by decide : Odd 3) le_rfl)
  let Lr (r : ℕ) : Finset ℕ := (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r)
  let box := Fintype.piFinset (fun r : R => Lr r.1)
  have hbox_card : box.card = ∏ r ∈ R, (r - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_coe_sort R (fun r => (Lr r).card)]
    exact Finset.prod_congr rfl fun r hr => (hloc r hr).Lr_card
  have hbij : ((Finset.range (Rprod ^ 2)).filter
      (fun x => ∀ r ∈ R, x % r = r - 1 ∧ x % r ^ 2 ≠ r ^ 2 - 1)).card = box.card := by
    refine Finset.card_bij (fun x _ => fun r : R => x % r.1 ^ 2) ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset]
      intro r
      obtain ⟨_, hx_cond⟩ := mem_filter.mp hx
      have hlt : x % r.1 ^ 2 < r.1 ^ 2 := Nat.mod_lt x (pow_pos (hR_prime r.1 r.2).pos 2)
      refine ((hloc r.1 r.2).Lr_iff _ hlt).mpr ⟨?_, (hx_cond r.1 r.2).2⟩
      rw [Nat.mod_mod_of_dvd x (dvd_pow_self r.1 (by decide : 2 ≠ 0))]
      exact (hx_cond r.1 r.2).1
    · intro x hx y hy hxy
      have hx_lt := mem_range.mp (mem_filter.mp hx).1
      have hy_lt := mem_range.mp (mem_filter.mp hy).1
      have hmod : ∀ r ∈ R, x ≡ y [MOD r ^ 2] := fun r hr => congrFun hxy ⟨r, hr⟩
      have hmod_prod : x ≡ y [MOD Rprod ^ 2] := by
        rw [hR2_eq, Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
        have hd_nat : ∀ r ∈ R, r ^ 2 ∣ ((y : ℤ) - (x : ℤ)).natAbs := fun r hr =>
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp (hmod r hr)))
        have hprod_dvd : ∀ s : Finset ℕ, s ⊆ R → (∏ r ∈ s, r ^ 2) ∣ ((y : ℤ) - (x : ℤ)).natAbs := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hs
            rw [Finset.prod_insert ha]
            have haR := hs (mem_insert_self a s)
            have hsR := (subset_insert a s).trans hs
            have hcop_as : Nat.Coprime (a ^ 2) (∏ r ∈ s, r ^ 2) := by
              apply Nat.coprime_prod_right_iff.mpr
              intro r hr
              exact ((Nat.coprime_primes (hR_prime a haR) (hR_prime r (hsR hr))).mpr
                (fun h => ha (h ▸ hr))).pow 2 2
            exact hcop_as.mul_dvd_of_dvd_of_dvd (hd_nat a haR) (ih hsR)
        exact hprod_dvd R Subset.rfl
      change x % Rprod ^ 2 = y % Rprod ^ 2 at hmod_prod
      rwa [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hmod_prod
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      let f' (r : ℕ) : ℕ := if hr : r ∈ R then f ⟨r, hr⟩ else 0
      obtain ⟨x, hx_lt, hx_crt⟩ := crt_exists_unique hR_prime (fun _ => 2) f'
      have hx_lt' : x < Rprod ^ 2 := by rwa [hR2_eq]
      refine ⟨x, mem_filter.mpr ⟨mem_range.mpr hx_lt', fun r hr => ?_⟩, ?_⟩
      · have hfp := (hloc r hr).Lr_props _ (hf ⟨r, hr⟩)
        have hxr : x % r ^ 2 = f ⟨r, hr⟩ := by
          have h1 := hx_crt r hr
          simp only [f', dif_pos hr] at h1
          change x % r ^ 2 = f ⟨r, hr⟩ % r ^ 2 at h1
          rwa [Nat.mod_eq_of_lt hfp.1] at h1
        refine ⟨?_, ?_⟩
        · rw [← Nat.mod_mod_of_dvd x (dvd_pow_self r (by decide : 2 ≠ 0)), hxr]
          exact hfp.2.2.1
        · rw [hxr]; exact (Nat.mod_eq_of_lt hfp.1) ▸ hfp.2.2.2
      · ext r
        have hfp := (hloc r.1 r.2).Lr_props _ (hf r)
        have h1 := hx_crt r.1 r.2
        simp only [f', dif_pos r.2] at h1
        change x % r.1 ^ 2 = f r % r.1 ^ 2 at h1
        rwa [Nat.mod_eq_of_lt hfp.1] at h1
  exact hbij.trans hbox_card

set_option maxHeartbeats 400000 in
/-- Extend a `d = 1` full-Williams `LocalPrescription 1 k` by a disjoint finite set `R`
of primes `r ≥ 7`, imposing `U ≡ -1 (mod r^2)` and the `r - 1` lifts `-1 + j r (mod r^2)`
(`1 ≤ j < r`) at each `r ∈ R`. -/
private lemma extend_prescription_minus1 {k : ℕ} (hk_odd : Odd k)
    (lp₀ : LocalPrescription 1 k) (hd₀ : lp₀.d = 1)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ 7 ≤ r ∧ ¬ r ∣ lp₀.H) :
    let Rprod := ∏ r ∈ R, r
    ∃ lp : LocalPrescription 1 k,
      lp.d = 1 ∧
      lp.H = lp₀.H * Rprod ^ 2 ∧
      lp.B = lp₀.B * Rprod ^ 2 ∧
      lp.Ω.card = lp₀.Ω.card * ∏ r ∈ R, (r - 1) ∧
      (∀ b ∈ lp.Ω,
        b % lp₀.B ∈ lp₀.Ω ∧
        lp.U b ≡ lp₀.U (b % lp₀.B) [MOD lp₀.H] ∧
        lp.U b ≡ Rprod ^ 2 - 1 [MOD Rprod ^ 2] ∧
        ∀ r ∈ R,
          b % r = r - 1 ∧ lp.c₀ b % r = r - 1 ∧ lp.a₁ b % r = r - 1 ∧ lp.a₂ b % r = r - 1) := by
  classical
  intro Rprod
  have hR_prime : ∀ r ∈ R, r.Prime := fun r hr => (hR r hr).1
  have hR_ge7 : ∀ r ∈ R, 7 ≤ r := fun r hr => (hR r hr).2.1
  have hR_pos : 0 < Rprod := prod_pos fun r hr => (hR_prime r hr).pos
  have hR2_eq : Rprod ^ 2 = ∏ r ∈ R, r ^ 2 := by
    dsimp [Rprod]; rw [Finset.prod_pow]
  have hR2_pos : 0 < Rprod ^ 2 := pow_pos hR_pos 2
  have hcop_H_R : Nat.Coprime lp₀.H Rprod := by
    dsimp [Rprod]
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    exact ((hR_prime r hr).coprime_iff_not_dvd.mpr (hR r hr).2.2).symm
  have hcop_H_R2 : Nat.Coprime lp₀.H (Rprod ^ 2) := hcop_H_R.pow_right 2
  have hcop_B_R2 : Nat.Coprime lp₀.B (Rprod ^ 2) := hcop_H_R2.coprime_dvd_left lp₀.B_dvd_H
  have hcop_g_R2 : Nat.Coprime lp₀.g (Rprod ^ 2) := hcop_B_R2.coprime_dvd_left lp₀.g_dvd_B
  have hdisj : Disjoint lp₀.S R := by
    rw [Finset.disjoint_left]
    intro r hrS hrR
    rw [lp₀.S_eq_H] at hrS
    exact (hR r hrR).2.2 (Nat.dvd_of_mem_primeFactors hrS)
  have hR2_pf : (Rprod ^ 2).primeFactors = R := by
    rw [hR2_eq]; exact primeFactors_prod_prime_pow hR_prime (fun _ _ => by decide)
  have hR2_fac : ∀ r ∈ R, (Rprod ^ 2).factorization r = 2 := by
    intro r hr; rw [hR2_eq]; exact factorization_prod_prime_pow hR_prime hr
  -- Set up local data at each r ∈ R via Classical.choice on MissingLocalData
  let loc (r : ℕ) (hr : r ∈ R) : MissingLocalData r k :=
    Classical.choice (missing_prime_local_data (hR_prime r hr) (hR_ge7 r hr) hk_odd (by
      have := lp₀.k_large; rw [hd₀] at this; simpa using this))
  let a₁R (r : ℕ) (b : ℕ) : ℕ := if hr : r ∈ R then (loc r hr).a₁ (b % r ^ 2) else 1
  let a₂R (r : ℕ) (b : ℕ) : ℕ := if hr : r ∈ R then (loc r hr).a₂ (b % r ^ 2) else 1
  -- ΩR = {x < Rprod^2 : ∀ r ∈ R, x % r = r - 1 ∧ x % r^2 ≠ r^2 - 1}
  set ΩR : Finset ℕ :=
    (Finset.range (Rprod ^ 2)).filter (fun x => ∀ r ∈ R, x % r = r - 1 ∧ x % r ^ 2 ≠ r ^ 2 - 1)
  have hΩR_card : ΩR.card = ∏ r ∈ R, (r - 1) := omegaR_card hR_prime hR_ge7
  have hΩR_ne : ΩR.Nonempty := Finset.card_pos.mp (by
    rw [hΩR_card]; exact prod_pos fun r hr => by have := hR_ge7 r hr; omega)
  -- CRT helper for combining mod lp₀.B and mod Rprod^2
  let H := lp₀.H * Rprod ^ 2
  let B := lp₀.B * Rprod ^ 2
  have hH_pos : 0 < H := Nat.mul_pos lp₀.H_pos hR2_pos
  have hB_pos : 0 < B := Nat.mul_pos lp₀.B_pos hR2_pos
  let crtB (x₀ xR : ℕ) : ℕ := (Nat.chineseRemainder hcop_B_R2 x₀ xR).val % B
  have hcrtB_lt : ∀ x₀ xR, crtB x₀ xR < B := fun x₀ xR => Nat.mod_lt _ hB_pos
  have hcrtB_0 : ∀ x₀ xR, crtB x₀ xR ≡ x₀ [MOD lp₀.B] := fun x₀ xR =>
    ((Nat.mod_modEq _ B).of_dvd (dvd_mul_right lp₀.B (Rprod ^ 2))).trans
      (Nat.chineseRemainder hcop_B_R2 x₀ xR).property.1
  have hcrtB_R : ∀ x₀ xR, crtB x₀ xR ≡ xR [MOD Rprod ^ 2] := fun x₀ xR =>
    ((Nat.mod_modEq _ B).of_dvd (dvd_mul_left (Rprod ^ 2) lp₀.B)).trans
      (Nat.chineseRemainder hcop_B_R2 x₀ xR).property.2
  let crtH (x₀ xR : ℕ) : ℕ := (Nat.chineseRemainder hcop_H_R2 x₀ xR).val % H
  have hcrtH_0 : ∀ x₀ xR, crtH x₀ xR ≡ x₀ [MOD lp₀.H] := fun x₀ xR =>
    ((Nat.mod_modEq _ H).of_dvd (dvd_mul_right lp₀.H (Rprod ^ 2))).trans
      (Nat.chineseRemainder hcop_H_R2 x₀ xR).property.1
  have hcrtH_R : ∀ x₀ xR, crtH x₀ xR ≡ xR [MOD Rprod ^ 2] := fun x₀ xR =>
    ((Nat.mod_modEq _ H).of_dvd (dvd_mul_left (Rprod ^ 2) lp₀.H)).trans
      (Nat.chineseRemainder hcop_H_R2 x₀ xR).property.2
  -- Define Ω, U, c₀, a₁, a₂
  set Ω : Finset ℕ := (lp₀.Ω ×ˢ ΩR).image (fun p => crtB p.1 p.2)
  have hΩ_mem_iff : ∀ b < B, b ∈ Ω ↔ b % lp₀.B ∈ lp₀.Ω ∧ b % Rprod ^ 2 ∈ ΩR := by
    intro b hb
    constructor
    · intro hmem
      obtain ⟨⟨b₀, bR⟩, hp, rfl⟩ := mem_image.mp hmem
      obtain ⟨hb₀, hbR⟩ := mem_product.mp hp
      have h1 : crtB b₀ bR % lp₀.B = b₀ := by
        have h := hcrtB_0 b₀ bR
        change crtB b₀ bR % lp₀.B = b₀ % lp₀.B at h
        rwa [Nat.mod_eq_of_lt (lp₀.Ω_lt_B b₀ hb₀)] at h
      have h2 : crtB b₀ bR % Rprod ^ 2 = bR := by
        have h := hcrtB_R b₀ bR
        change crtB b₀ bR % Rprod ^ 2 = bR % Rprod ^ 2 at h
        rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hbR).1)] at h
      rw [h1, h2]
      exact ⟨hb₀, hbR⟩
    · rintro ⟨hb₀, hbR⟩
      refine mem_image.mpr ⟨(b % lp₀.B, b % Rprod ^ 2), mem_product.mpr ⟨hb₀, hbR⟩, ?_⟩
      have hmod0 : crtB (b % lp₀.B) (b % Rprod ^ 2) ≡ b [MOD lp₀.B] :=
        (hcrtB_0 _ _).trans (Nat.mod_modEq b lp₀.B)
      have hmodR : crtB (b % lp₀.B) (b % Rprod ^ 2) ≡ b [MOD Rprod ^ 2] :=
        (hcrtB_R _ _).trans (Nat.mod_modEq b (Rprod ^ 2))
      have hmodB := (Nat.modEq_and_modEq_iff_modEq_mul hcop_B_R2).mp ⟨hmod0, hmodR⟩
      change crtB (b % lp₀.B) (b % Rprod ^ 2) % B = b % B at hmodB
      rwa [Nat.mod_eq_of_lt (hcrtB_lt _ _), Nat.mod_eq_of_lt hb] at hmodB
  have hΩ_card : Ω.card = lp₀.Ω.card * ∏ r ∈ R, (r - 1) := by
    rw [← hΩR_card, ← Finset.card_product]
    rw [Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hp1a, hp1b⟩ := mem_product.mp hp₁
    obtain ⟨hp2a, hp2b⟩ := mem_product.mp hp₂
    dsimp only at heq
    have h0 := (hcrtB_0 p₁.1 p₁.2).symm.trans (heq ▸ hcrtB_0 p₂.1 p₂.2)
    have hR' := (hcrtB_R p₁.1 p₁.2).symm.trans (heq ▸ hcrtB_R p₂.1 p₂.2)
    change p₁.1 % lp₀.B = p₂.1 % lp₀.B at h0
    change p₁.2 % Rprod ^ 2 = p₂.2 % Rprod ^ 2 at hR'
    rw [Nat.mod_eq_of_lt (lp₀.Ω_lt_B _ hp1a), Nat.mod_eq_of_lt (lp₀.Ω_lt_B _ hp2a)] at h0
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hp1b).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hp2b).1)] at hR'
    exact Prod.ext h0 hR'
  -- CRT assembly of c₀, a₁, a₂ on R
  obtain ⟨c₀R, _, hc₀R_crt⟩ := crt_exists_unique hR_prime (fun _ => 2) (fun r => r - 1)
  let a₁R_crt (b : ℕ) : ℕ :=
    (crt_exists_unique hR_prime (fun _ => 2) (fun r => a₁R r b)).choose
  have ha₁R_spec : ∀ b, ∀ r ∈ R, a₁R_crt b ≡ a₁R r b [MOD r ^ 2] := fun b r hr =>
    (crt_exists_unique hR_prime (fun _ => 2) (fun r => a₁R r b)).choose_spec.2 r hr
  let a₂R_crt (b : ℕ) : ℕ :=
    (crt_exists_unique hR_prime (fun _ => 2) (fun r => a₂R r b)).choose
  have ha₂R_spec : ∀ b, ∀ r ∈ R, a₂R_crt b ≡ a₂R r b [MOD r ^ 2] := fun b r hr =>
    (crt_exists_unique hR_prime (fun _ => 2) (fun r => a₂R r b)).choose_spec.2 r hr
  let Ufn (b : ℕ) : ℕ := crtH (lp₀.U (b % lp₀.B)) (Rprod ^ 2 - 1)
  let c₀fn (b : ℕ) : ℕ := crtH (lp₀.c₀ (b % lp₀.B)) c₀R
  let a₁fn (b : ℕ) : ℕ := crtB (lp₀.a₁ (b % lp₀.B)) (a₁R_crt b)
  let a₂fn (b : ℕ) : ℕ := crtB (lp₀.a₂ (b % lp₀.B)) (a₂R_crt b)
  have hr2_dvd_R2 : ∀ r ∈ R, r ^ 2 ∣ Rprod ^ 2 := fun r hr => by
    rw [hR2_eq]; exact dvd_prod_of_mem (fun q => q ^ 2) hr
  have hS_B : lp₀.S ∪ R = B.primeFactors := by
    rw [Nat.primeFactors_mul lp₀.B_pos.ne' hR2_pos.ne', ← lp₀.S_eq_B, hR2_pf]
  have hS_H : lp₀.S ∪ R = H.primeFactors := by
    rw [Nat.primeFactors_mul lp₀.H_pos.ne' hR2_pos.ne', ← lp₀.S_eq_H, hR2_pf]
  have hB_dvd_H : B ∣ H := mul_dvd_mul lp₀.B_dvd_H dvd_rfl
  have hg_const : ∀ b ∈ Ω, Nat.gcd (b + B - 1) B = lp₀.g := by
    intro b hb
    obtain ⟨hb_lt, hb₀, hbR⟩ : b < B ∧ b % lp₀.B ∈ lp₀.Ω ∧ b % Rprod ^ 2 ∈ ΩR := by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      exact ⟨hlt, (hΩ_mem_iff b hlt).mp hb⟩
    have hcop_R2 : Nat.Coprime (b + B - 1) (Rprod ^ 2) := by
      rw [hR2_eq]
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (hR_prime r hr).coprime_iff_not_dvd]
      intro hd
      have hbr : b % r = r - 1 := by
        have h1 := (mem_filter.mp hbR).2 r hr
        rw [← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
        exact h1.1
      have hBr : r ∣ B :=
        ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr)).trans (dvd_mul_left _ _)
      have hmod := Nat.mod_eq_zero_of_dvd hd
      have hsub := mod_sub_one_of_mod_eq (hR_ge7 r hr) hbr hBr (by omega)
      have := hR_ge7 r hr; omega
    have hgcd_split : Nat.gcd (b + B - 1) B = Nat.gcd (b + B - 1) lp₀.B := by
      dsimp [B]
      rw [Nat.gcd_comm, hcop_R2.symm.gcd_mul_right_cancel lp₀.B, Nat.gcd_comm]
    rw [hgcd_split]
    have hmod_b0 : b + B - 1 ≡ (b % lp₀.B) + lp₀.B - 1 [MOD lp₀.B] := by
      have h1 : b + B ≡ (b % lp₀.B) + lp₀.B [MOD lp₀.B] := by
        have hba : b ≡ b % lp₀.B [MOD lp₀.B] := (Nat.mod_modEq b lp₀.B).symm
        have hBa : B ≡ lp₀.B [MOD lp₀.B] := by
          dsimp [B]; rw [Nat.ModEq, Nat.mul_mod_right, Nat.mod_self]
        exact hba.add hBa
      rw [Nat.modEq_iff_dvd] at h1 ⊢
      have hge1 : 1 ≤ b + B := by omega
      have hge2 : 1 ≤ b % lp₀.B + lp₀.B := by have := lp₀.B_pos; omega
      rw [Int.ofNat_sub hge1, Int.ofNat_sub hge2]
      simpa [sub_sub_sub_cancel_right] using h1
    rw [hmod_b0.gcd_eq]
    exact lp₀.g_const (b % lp₀.B) hb₀
  have hD_eq : B / lp₀.g = (lp₀.B / lp₀.g) * Rprod ^ 2 := by
    dsimp [B]; exact Nat.mul_div_right_comm lp₀.g_dvd_B (Rprod ^ 2)
  have hD_pf : (B / lp₀.g).primeFactors = B.primeFactors := by
    rw [hD_eq, Nat.primeFactors_mul (Nat.div_pos (Nat.le_of_dvd lp₀.B_pos lp₀.g_dvd_B) lp₀.g_pos).ne'
      hR2_pos.ne', lp₀.rad_D_eq, ← Nat.primeFactors_mul lp₀.B_pos.ne' hR2_pos.ne']
  -- Build cartesian_local data
  obtain ⟨d₀, r₀, excl₀, hspec₀, hiff₀⟩ := lp₀.cartesian_local
  have hD₀_cop_R2 : Nat.Coprime (lp₀.B / lp₀.g) (Rprod ^ 2) :=
    hcop_B_R2.coprime_dvd_left (Nat.div_dvd_of_dvd lp₀.g_dvd_B)
  have hD_fac_0 : ∀ ℓ ∈ (lp₀.B / lp₀.g).primeFactors,
      (B / lp₀.g).factorization ℓ = (lp₀.B / lp₀.g).factorization ℓ := by
    intro ℓ hℓ
    rw [hD_eq, Nat.factorization_mul
      (Nat.div_pos (Nat.le_of_dvd lp₀.B_pos lp₀.g_dvd_B) lp₀.g_pos).ne' hR2_pos.ne',
      Finsupp.add_apply]
    have hnd : ¬ ℓ ∣ Rprod ^ 2 := fun hd => by
      have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hℓ) hd
      rw [hD₀_cop_R2.gcd_eq_one] at h1
      exact (Nat.prime_of_mem_primeFactors hℓ).not_dvd_one h1
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hD_fac_R : ∀ r ∈ R, (B / lp₀.g).factorization r = 2 := by
    intro r hr
    rw [hD_eq, Nat.factorization_mul
      (Nat.div_pos (Nat.le_of_dvd lp₀.B_pos lp₀.g_dvd_B) lp₀.g_pos).ne' hR2_pos.ne',
      Finsupp.add_apply, hR2_fac r hr]
    have hnd : ¬ r ∣ lp₀.B / lp₀.g := fun hd =>
      (hR r hr).2.2 ((hd.trans (Nat.div_dvd_of_dvd lp₀.g_dvd_B)).trans lp₀.B_dvd_H)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
  have hgInv_ex : ∀ r ∈ R, ∃ inv : ℕ, lp₀.g * inv ≡ 1 [MOD r ^ 2] := fun r hr =>
    let h := modEq_inv_exists (pow_pos (hR_prime r hr).pos 2)
      (hcop_g_R2.coprime_dvd_right (hr2_dvd_R2 r hr)) (b := 1)
    ⟨h.choose, h.choose_spec.2⟩
  let gInv (r : ℕ) : ℕ := if hr : r ∈ R then (hgInv_ex r hr).choose else 1
  have hgInv_spec : ∀ r ∈ R, lp₀.g * gInv r ≡ 1 [MOD r ^ 2] := fun r hr => by
    simp only [gInv, dif_pos hr]; exact (hgInv_ex r hr).choose_spec
  -- Build the LocalPrescription 1 k
  refine ⟨{
    d := 1
    B := B
    H := H
    S := lp₀.S ∪ R
    Ω := Ω
    g := lp₀.g
    U := Ufn
    c₀ := c₀fn
    a₁ := a₁fn
    a₂ := a₂fn
    d_sf := squarefree_one
    d_cop6 := Nat.coprime_one_left 6
    B_pos := hB_pos
    H_pos := hH_pos
    B_dvd_H := hB_dvd_H
    S_eq_B := hS_B
    S_eq_H := hS_H
    two_mem := mem_union_left R lp₀.two_mem
    three_mem := mem_union_left R lp₀.three_mem
    five_mem := mem_union_left R lp₀.five_mem
    d_sub_S := by simp
    d_mNu_dvd_H := by simp
    Ω_nonempty := (lp₀.Ω_nonempty.product hΩR_ne).image _
    Ω_lt_B := fun b hb => by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
    Ω_coprime := fun b hb => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, hbR⟩ := (hΩ_mem_iff b hlt).mp hb
      apply Nat.Coprime.mul_right
      · exact (coprime_of_modEq_gen (Nat.mod_modEq b lp₀.B)).mp (lp₀.Ω_coprime _ hb₀)
      · rw [hR2_eq]
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (hR_prime r hr).coprime_iff_not_dvd]
        intro hd
        have h1 := (mem_filter.mp hbR).2 r hr
        have hbr : b % r = r - 1 := by
          rw [← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
          exact h1.1
        have := Nat.mod_eq_zero_of_dvd hd
        have := hR_ge7 r hr; omega
    g_pos := lp₀.g_pos
    g_dvd_B := lp₀.g_dvd_B.trans (dvd_mul_right lp₀.B (Rprod ^ 2))
    g_const := hg_const
    rad_D_eq := hD_pf
    cartesian_local := by
      refine ⟨fun ℓ => if ℓ ∈ R then ℓ else d₀ ℓ,
        fun ℓ => if ℓ ∈ R then (gInv ℓ * (ℓ - 2)) % ℓ else r₀ ℓ,
        fun ℓ => if ℓ ∈ R then {(gInv ℓ * (ℓ ^ 2 - 2)) % ℓ ^ 2} else excl₀ ℓ,
        ?_, ?_⟩
      · intro ℓ hℓ
        rw [hD_pf, ← hS_B, mem_union] at hℓ
        by_cases hℓR : ℓ ∈ R
        · simp only [if_pos hℓR, hD_fac_R ℓ hℓR]
          exact ⟨dvd_pow_self ℓ (by decide : 2 ≠ 0), by simp⟩
        · have hℓS : ℓ ∈ lp₀.S := hℓ.resolve_right hℓR
          have hℓD₀ : ℓ ∈ (lp₀.B / lp₀.g).primeFactors := by rwa [lp₀.rad_D_eq, ← lp₀.S_eq_B]
          simp only [if_neg hℓR, hD_fac_0 ℓ hℓD₀]
          exact hspec₀ ℓ hℓD₀
      · intro b hb
        rw [hΩ_mem_iff b hb]
        -- Helper comparing u = (b + B - 1) / g at lp₀ primes and at R primes
        have hu_mod_D₀ : ∀ hg_eq : Nat.gcd (b + B - 1) B = lp₀.g,
            (b + B - 1) / lp₀.g ≡ (b % lp₀.B + lp₀.B - 1) / lp₀.g [MOD lp₀.B / lp₀.g] := by
          intro hg_eq
          have hgd1 : lp₀.g ∣ b + B - 1 := hg_eq ▸ Nat.gcd_dvd_left _ _
          have hmod_b0 : b + B - 1 ≡ b % lp₀.B + lp₀.B - 1 [MOD lp₀.B] := by
            have h1 : b + B ≡ b % lp₀.B + lp₀.B [MOD lp₀.B] :=
              (Nat.mod_modEq b lp₀.B).symm.add (by dsimp [B]; rw [Nat.ModEq, Nat.mul_mod_right, Nat.mod_self])
            rw [Nat.modEq_iff_dvd] at h1 ⊢
            have hge1 : 1 ≤ b + B := by omega
            have hge2 : 1 ≤ b % lp₀.B + lp₀.B := by have := lp₀.B_pos; omega
            rw [Int.ofNat_sub hge1, Int.ofNat_sub hge2]
            simpa [sub_sub_sub_cancel_right] using h1
          have hgd2 : lp₀.g ∣ b % lp₀.B + lp₀.B - 1 :=
            Nat.modEq_zero_iff_dvd.mp ((hmod_b0.symm.of_dvd lp₀.g_dvd_B).trans
              (Nat.modEq_zero_iff_dvd.mpr hgd1))
          rw [Nat.modEq_iff_dvd] at hmod_b0 ⊢
          obtain ⟨t, ht⟩ := hmod_b0
          refine ⟨t, ?_⟩
          have hgZ : (lp₀.g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr lp₀.g_pos.ne'
          apply mul_left_cancel₀ hgZ
          have hc1 : (lp₀.g : ℤ) * ((b + B - 1) / lp₀.g : ℕ) = (b + B - 1 : ℕ) := by
            exact_mod_cast Nat.mul_div_cancel' hgd1
          have hc2 : (lp₀.g : ℤ) * ((b % lp₀.B + lp₀.B - 1) / lp₀.g : ℕ) = (b % lp₀.B + lp₀.B - 1 : ℕ) := by
            exact_mod_cast Nat.mul_div_cancel' hgd2
          have hc3 : (lp₀.g : ℤ) * ((lp₀.B / lp₀.g : ℕ) : ℤ) = (lp₀.B : ℕ) := by
            exact_mod_cast Nat.mul_div_cancel' lp₀.g_dvd_B
          calc (lp₀.g : ℤ) * (((b % lp₀.B + lp₀.B - 1) / lp₀.g : ℕ) - ((b + B - 1) / lp₀.g : ℕ))
              = ((b % lp₀.B + lp₀.B - 1 : ℕ) : ℤ) - ((b + B - 1 : ℕ) : ℤ) := by
                rw [mul_sub, hc2, hc1]
            _ = (lp₀.B : ℤ) * t := ht
            _ = (lp₀.g : ℤ) * (((lp₀.B / lp₀.g : ℕ) : ℤ) * t) := by rw [← hc3]; ring
        have hg_0_of_eq : Nat.gcd (b + B - 1) B = lp₀.g →
            Nat.gcd (b % lp₀.B + lp₀.B - 1) lp₀.B = lp₀.g := by
          intro hg_eq
          have hmod_b0 : b + B - 1 ≡ b % lp₀.B + lp₀.B - 1 [MOD lp₀.B] := by
            have h1 : b + B ≡ b % lp₀.B + lp₀.B [MOD lp₀.B] :=
              (Nat.mod_modEq b lp₀.B).symm.add (by dsimp [B]; rw [Nat.ModEq, Nat.mul_mod_right, Nat.mod_self])
            rw [Nat.modEq_iff_dvd] at h1 ⊢
            have hge1 : 1 ≤ b + B := by omega
            have hge2 : 1 ≤ b % lp₀.B + lp₀.B := by have := lp₀.B_pos; omega
            rw [Int.ofNat_sub hge1, Int.ofNat_sub hge2]
            simpa [sub_sub_sub_cancel_right] using h1
          have hd_g : lp₀.g ∣ Nat.gcd (b + B - 1) lp₀.B :=
            Nat.dvd_gcd (hg_eq ▸ Nat.gcd_dvd_left _ _) lp₀.g_dvd_B
          have hd_back : Nat.gcd (b + B - 1) lp₀.B ∣ lp₀.g :=
            hg_eq ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
          rw [← hmod_b0.gcd_eq]
          exact Nat.dvd_antisymm hd_back hd_g
        have hu_R_rel : ∀ (hg_eq : Nat.gcd (b + B - 1) B = lp₀.g) (r : ℕ) (hr : r ∈ R),
            lp₀.g * (((b + B - 1) / lp₀.g) % r ^ 2) ≡ b + r ^ 2 - 1 [MOD r ^ 2] := by
          intro hg_eq r hr
          have hgd1 : lp₀.g ∣ b + B - 1 := hg_eq ▸ Nat.gcd_dvd_left _ _
          have h1 : lp₀.g * (((b + B - 1) / lp₀.g) % r ^ 2) ≡
              lp₀.g * ((b + B - 1) / lp₀.g) [MOD r ^ 2] :=
            (Nat.ModEq.refl lp₀.g).mul (Nat.mod_modEq _ _)
          rw [Nat.mul_div_cancel' hgd1] at h1
          have hr2B : r ^ 2 ∣ B := (hr2_dvd_R2 r hr).trans (dvd_mul_left _ _)
          have h2 : b + B - 1 ≡ b + r ^ 2 - 1 [MOD r ^ 2] := by
            have hadd : b + B ≡ b + r ^ 2 [MOD r ^ 2] :=
              (Nat.ModEq.refl b).add ((Nat.modEq_zero_iff_dvd.mpr hr2B).trans
                (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm)
            rw [Nat.modEq_iff_dvd] at hadd ⊢
            have hge1 : 1 ≤ b + B := by omega
            have hge2 : 1 ≤ b + r ^ 2 := by have := pow_pos (hR_prime r hr).pos 2; omega
            rw [Int.ofNat_sub hge1, Int.ofNat_sub hge2]
            simpa [sub_sub_sub_cancel_right] using hadd
          exact h1.trans h2
        constructor
        · rintro ⟨hb₀, hbR⟩
          have hg_eq : Nat.gcd (b + B - 1) B = lp₀.g := hg_const b ((hΩ_mem_iff b hb).mpr ⟨hb₀, hbR⟩)
          refine ⟨hg_eq, fun ℓ hℓ => ?_⟩
          rw [hD_pf, ← hS_B, mem_union] at hℓ
          by_cases hℓR : ℓ ∈ R
          · simp only [if_pos hℓR, hD_fac_R ℓ hℓR]
            set u := ((b + B - 1) / lp₀.g) % ℓ ^ 2
            have hu_rel := hu_R_rel hg_eq ℓ hℓR
            have hbm : b % ℓ = ℓ - 1 ∧ b % ℓ ^ 2 ≠ ℓ ^ 2 - 1 := by
              have h1 := (mem_filter.mp hbR).2 ℓ hℓR
              have h2 : b % ℓ ^ 2 = (b % Rprod ^ 2) % ℓ ^ 2 :=
                (Nat.mod_mod_of_dvd b (hr2_dvd_R2 ℓ hℓR)).symm
              have h3 : b % ℓ = (b % Rprod ^ 2) % ℓ :=
                (Nat.mod_mod_of_dvd b ((dvd_pow_self ℓ (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 ℓ hℓR))).symm
              exact ⟨h3.trans h1.1, h2 ▸ h1.2⟩
            have hu_inv : u ≡ gInv ℓ * (b + ℓ ^ 2 - 1) [MOD ℓ ^ 2] := by
              have h1 := (hu_rel.mul_left (gInv ℓ))
              have h2 : gInv ℓ * (lp₀.g * u) = (lp₀.g * gInv ℓ) * u := by ring
              rw [h2] at h1
              have h3 := ((hgInv_spec ℓ hℓR).mul_right u).symm.trans h1
              rwa [one_mul] at h3
            have hb1_modℓ : b + ℓ ^ 2 - 1 ≡ ℓ - 2 [MOD ℓ] := by
              have hℓ7 := hR_ge7 ℓ hℓR
              have h1 := mod_sub_one_of_mod_eq hℓ7 hbm.1
                (dvd_pow_self ℓ (by decide : 2 ≠ 0)) (by have := pow_pos (hR_prime ℓ hℓR).pos 2; omega)
              change (b + ℓ ^ 2 - 1) % ℓ = (ℓ - 2) % ℓ
              rw [h1, Nat.mod_eq_of_lt (show ℓ - 2 < ℓ by omega)]
            have hu_modℓ : u ≡ (gInv ℓ * (ℓ - 2)) % ℓ [MOD ℓ] :=
              (hu_inv.of_dvd (dvd_pow_self ℓ (by decide : 2 ≠ 0))).trans
                (((Nat.ModEq.refl _).mul hb1_modℓ).trans (Nat.mod_modEq _ _).symm)
            refine ⟨?_, hu_modℓ, ?_⟩
            · rw [Nat.coprime_comm, (hR_prime ℓ hℓR).coprime_iff_not_dvd]
              intro hd
              have hgu : ℓ ∣ lp₀.g * u := dvd_mul_of_dvd_right hd lp₀.g
              have h1 := (hu_rel.of_dvd (dvd_pow_self ℓ (by decide : 2 ≠ 0))).symm.trans
                (Nat.modEq_zero_iff_dvd.mpr hgu)
              have h2 : ℓ ∣ ℓ - 2 := Nat.modEq_zero_iff_dvd.mp (hb1_modℓ.symm.trans h1)
              have := Nat.le_of_dvd (by have := hR_ge7 ℓ hℓR; omega) h2
              have := hR_ge7 ℓ hℓR; omega
            · rw [mem_singleton]
              intro heq
              have h1 : lp₀.g * u ≡ lp₀.g * (gInv ℓ * (ℓ ^ 2 - 2)) [MOD ℓ ^ 2] :=
                (Nat.ModEq.refl _).mul (heq ▸ Nat.mod_modEq _ _)
              have h2 : lp₀.g * (gInv ℓ * (ℓ ^ 2 - 2)) = (lp₀.g * gInv ℓ) * (ℓ ^ 2 - 2) := by ring
              rw [h2] at h1
              have h3 : b + ℓ ^ 2 - 1 ≡ ℓ ^ 2 - 2 [MOD ℓ ^ 2] :=
                hu_rel.symm.trans (h1.trans (by simpa using (hgInv_spec ℓ hℓR).mul_right (ℓ ^ 2 - 2)))
              have h4 : b % ℓ ^ 2 = ℓ ^ 2 - 1 := by
                have hℓ2 : 49 ≤ ℓ ^ 2 := by have := hR_ge7 ℓ hℓR; nlinarith
                have h5 : (b + ℓ ^ 2 - 1) % ℓ ^ 2 = ℓ ^ 2 - 2 := by
                  have h3' := h3
                  change (b + ℓ ^ 2 - 1) % ℓ ^ 2 = (ℓ ^ 2 - 2) % ℓ ^ 2 at h3'
                  rw [Nat.mod_eq_of_lt (show ℓ ^ 2 - 2 < ℓ ^ 2 by omega)] at h3'
                  exact h3'
                exact mod_eq_sub_one_of_add_sub_one_mod (by omega : 7 ≤ ℓ ^ 2) h5
              exact hbm.2 h4
          · have hℓS : ℓ ∈ lp₀.S := hℓ.resolve_right hℓR
            have hℓD₀ : ℓ ∈ (lp₀.B / lp₀.g).primeFactors := by rwa [lp₀.rad_D_eq, ← lp₀.S_eq_B]
            simp only [if_neg hℓR, hD_fac_0 ℓ hℓD₀]
            have h_u_eq : ((b + B - 1) / lp₀.g) % ℓ ^ (lp₀.B / lp₀.g).factorization ℓ =
                ((b % lp₀.B + lp₀.B - 1) / lp₀.g) % ℓ ^ (lp₀.B / lp₀.g).factorization ℓ :=
              (hu_mod_D₀ hg_eq).of_dvd (Nat.ordProj_dvd (lp₀.B / lp₀.g) ℓ)
            rw [h_u_eq]
            exact ((hiff₀ (b % lp₀.B) (Nat.mod_lt b lp₀.B_pos)).mp hb₀).2 ℓ hℓD₀
        · rintro ⟨hg_eq, hall_ℓ⟩
          refine ⟨?_, ?_⟩
          · refine (hiff₀ (b % lp₀.B) (Nat.mod_lt b lp₀.B_pos)).mpr ⟨hg_0_of_eq hg_eq, fun ℓ hℓD₀ => ?_⟩
            have hℓR : ℓ ∉ R := fun h => by
              have hℓS : ℓ ∈ lp₀.S := by rwa [lp₀.S_eq_B, ← lp₀.rad_D_eq]
              exact Finset.disjoint_left.mp hdisj hℓS h
            have hℓD : ℓ ∈ (B / lp₀.g).primeFactors := by
              rw [hD_pf, ← hS_B]; apply mem_union_left
              rwa [lp₀.S_eq_B, ← lp₀.rad_D_eq]
            have h_spec := hall_ℓ ℓ hℓD
            simp only [if_neg hℓR, hD_fac_0 ℓ hℓD₀] at h_spec
            have h_u_eq : ((b + B - 1) / lp₀.g) % ℓ ^ (lp₀.B / lp₀.g).factorization ℓ =
                ((b % lp₀.B + lp₀.B - 1) / lp₀.g) % ℓ ^ (lp₀.B / lp₀.g).factorization ℓ :=
              (hu_mod_D₀ hg_eq).of_dvd (Nat.ordProj_dvd (lp₀.B / lp₀.g) ℓ)
            dsimp only
            rwa [← h_u_eq]
          · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt b hR2_pos), fun r hr => ?_⟩
            have hrD : r ∈ (B / lp₀.g).primeFactors := by
              rw [hD_pf, ← hS_B]; exact mem_union_right _ hr
            have h_spec := hall_ℓ r hrD
            simp only [if_pos hr, hD_fac_R r hr, mem_singleton] at h_spec
            obtain ⟨_, hu_modr, hu_ne⟩ := h_spec
            set u := ((b + B - 1) / lp₀.g) % r ^ 2
            have hu_rel := hu_R_rel hg_eq r hr
            have hgu_modr : b + r ^ 2 - 1 ≡ r - 2 [MOD r] := by
              have h1 := (hu_rel.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))).symm
              have h2 : lp₀.g * u ≡ lp₀.g * (gInv r * (r - 2)) [MOD r] :=
                (Nat.ModEq.refl _).mul (hu_modr.trans (Nat.mod_modEq _ _))
              have h3 : lp₀.g * (gInv r * (r - 2)) = (lp₀.g * gInv r) * (r - 2) := by ring
              rw [h3] at h2
              exact h1.trans (h2.trans (by
                simpa using ((hgInv_spec r hr).of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))).mul_right (r - 2)))
            have hbr_mod : (b % Rprod ^ 2) % r = r - 1 := by
              rw [Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
              have hr7 := hR_ge7 r hr
              have h1 : (b + r - 1) % r = r - 2 := by
                have h2 : (b + r ^ 2 - 1) % r = r - 2 := by
                  have h := hgu_modr
                  change (b + r ^ 2 - 1) % r = (r - 2) % r at h
                  rw [Nat.mod_eq_of_lt (show r - 2 < r by omega)] at h
                  exact h
                have hsq : r ^ 2 = r + r * (r - 1) := by zify [show 1 ≤ r by omega]; ring
                have he : b + r ^ 2 - 1 = (b + r - 1) + r * (r - 1) := by omega
                rw [he, Nat.add_mul_mod_self_left] at h2
                exact h2
              exact mod_eq_sub_one_of_add_sub_one_mod hr7 h1
            refine ⟨hbr_mod, ?_⟩
            intro heq
            apply hu_ne
            have hbr2 : b % r ^ 2 = r ^ 2 - 1 := by
              rwa [Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)] at heq
            have hb1_r2 : b + r ^ 2 - 1 ≡ r ^ 2 - 2 [MOD r ^ 2] := by
              have hdiv := Nat.div_add_mod b (r ^ 2)
              have hr2 : 49 ≤ r ^ 2 := by have := hR_ge7 r hr; nlinarith
              have he : b + r ^ 2 - 1 = (r ^ 2 - 2) + r ^ 2 * (b / r ^ 2 + 1) := by
                rw [hbr2] at hdiv
                zify [show 1 ≤ r ^ 2 by omega, show 2 ≤ r ^ 2 by omega,
                  show 1 ≤ b + r ^ 2 by omega] at hdiv ⊢
                linarith
              rw [he]; simp [Nat.ModEq, Nat.add_mul_mod_self_left]
            have h1 : gInv r * (lp₀.g * u) ≡ gInv r * (r ^ 2 - 2) [MOD r ^ 2] :=
              (hu_rel.trans hb1_r2).mul_left (gInv r)
            have h2 : gInv r * (lp₀.g * u) = (lp₀.g * gInv r) * u := by ring
            rw [h2] at h1
            have h3 : u ≡ gInv r * (r ^ 2 - 2) [MOD r ^ 2] := by
              have h := ((hgInv_spec r hr).mul_right u).symm.trans h1
              rwa [one_mul] at h
            change u % r ^ 2 = (gInv r * (r ^ 2 - 2)) % r ^ 2 at h3
            rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos (hR_prime r hr).pos 2))] at h3
    U_coprime := fun b hb => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, _⟩ := (hΩ_mem_iff b hlt).mp hb
      apply Nat.Coprime.mul_right
      · exact (coprime_of_modEq_gen (hcrtH_0 _ _)).mpr (lp₀.U_coprime _ hb₀)
      · exact (coprime_of_modEq_gen (hcrtH_R _ _)).mpr (by
          rw [Nat.coprime_self_sub_left hR2_pos]; exact Nat.coprime_one_left _)
    c₀_coprime := fun b hb => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, _⟩ := (hΩ_mem_iff b hlt).mp hb
      apply Nat.Coprime.mul_right
      · exact (coprime_of_modEq_gen (hcrtH_0 _ _)).mpr (lp₀.c₀_coprime _ hb₀)
      · rw [hR2_eq]
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        apply Nat.Coprime.pow_right
        have h1 := ((hcrtH_R (lp₀.c₀ (b % lp₀.B)) c₀R).of_dvd (hr2_dvd_R2 r hr)).trans (hc₀R_crt r hr)
        have h2 := h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))
        refine (coprime_of_modEq (hR_prime r hr) h2).mpr ?_
        rw [Nat.coprime_comm, (hR_prime r hr).coprime_iff_not_dvd]
        intro hd; have := Nat.le_of_dvd (by have := hR_ge7 r hr; omega) hd
        have := hR_ge7 r hr; omega
    a₁_coprime := fun b hb => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, hbR⟩ := (hΩ_mem_iff b hlt).mp hb
      apply Nat.Coprime.mul_right
      · exact (coprime_of_modEq_gen (hcrtB_0 _ _)).mpr (lp₀.a₁_coprime _ hb₀)
      · rw [hR2_eq]
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        apply Nat.Coprime.pow_right
        have hbr : b % r ^ 2 ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r) := by
          have h1 := (mem_filter.mp hbR).2 r hr
          have h2 : b % r ^ 2 = (b % Rprod ^ 2) % r ^ 2 := (Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)).symm
          have h3 : (b % r ^ 2) % r = r - 1 := by
            rw [Nat.mod_mod_of_dvd b (dvd_pow_self r (by decide : 2 ≠ 0)),
              ← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
            exact h1.1
          exact ((loc r hr).Lr_iff _
            (Nat.mod_lt b (pow_pos (hR_prime r hr).pos 2))).mpr ⟨h3, h2 ▸ h1.2⟩
        have h1 := ((hcrtB_R (lp₀.a₁ (b % lp₀.B)) (a₁R_crt b)).of_dvd (hr2_dvd_R2 r hr)).trans
          (ha₁R_spec b r hr)
        refine (coprime_of_modEq (hR_prime r hr) (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0)))).mpr ?_
        simp only [a₁R, dif_pos hr]
        exact ((loc r hr).pair_spec _ hbr).1
    a₂_coprime := fun b hb => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, hbR⟩ := (hΩ_mem_iff b hlt).mp hb
      apply Nat.Coprime.mul_right
      · exact (coprime_of_modEq_gen (hcrtB_0 _ _)).mpr (lp₀.a₂_coprime _ hb₀)
      · rw [hR2_eq]
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        apply Nat.Coprime.pow_right
        have hbr : b % r ^ 2 ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r) := by
          have h1 := (mem_filter.mp hbR).2 r hr
          have h2 : b % r ^ 2 = (b % Rprod ^ 2) % r ^ 2 := (Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)).symm
          have h3 : (b % r ^ 2) % r = r - 1 := by
            rw [Nat.mod_mod_of_dvd b (dvd_pow_self r (by decide : 2 ≠ 0)),
              ← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
            exact h1.1
          exact ((loc r hr).Lr_iff _
            (Nat.mod_lt b (pow_pos (hR_prime r hr).pos 2))).mpr ⟨h3, h2 ▸ h1.2⟩
        have h1 := ((hcrtB_R (lp₀.a₂ (b % lp₀.B)) (a₂R_crt b)).of_dvd (hr2_dvd_R2 r hr)).trans
          (ha₂R_spec b r hr)
        refine (coprime_of_modEq (hR_prime r hr) (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0)))).mpr ?_
        simp only [a₂R, dif_pos hr]
        exact ((loc r hr).pair_spec _ hbr).2.1
    k_large := by simpa [hd₀] using lp₀.k_large
    seed := by simp
    smallproduct := fun b hb => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, hbR⟩ := (hΩ_mem_iff b hlt).mp hb
      simp only [Nat.primeFactors_one, card_empty, Nat.sub_zero]
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcop_B_R2).mp
      refine ⟨?_, ?_⟩
      · have hU0 : Ufn b ≡ lp₀.U (b % lp₀.B) [MOD lp₀.B] :=
          (hcrtH_0 _ _).of_dvd lp₀.B_dvd_H
        have hc0 : c₀fn b ≡ lp₀.c₀ (b % lp₀.B) [MOD lp₀.B] :=
          (hcrtH_0 _ _).of_dvd lp₀.B_dvd_H
        have ha1 : a₁fn b ≡ lp₀.a₁ (b % lp₀.B) [MOD lp₀.B] := hcrtB_0 _ _
        have ha2 : a₂fn b ≡ lp₀.a₂ (b % lp₀.B) [MOD lp₀.B] := hcrtB_0 _ _
        have hbp : b ^ (k - 3) ≡ (b % lp₀.B) ^ (k - 3) [MOD lp₀.B] := (Nat.mod_modEq b lp₀.B).symm.pow _
        have hsm := lp₀.smallproduct (b % lp₀.B) hb₀
        simp only [hd₀, Nat.primeFactors_one, card_empty, Nat.sub_zero] at hsm
        exact hU0.trans (hsm.trans ((((hc0.symm.mul ha1.symm).mul ha2.symm).mul hbp.symm)))
      · -- Check modulo r^2 for each r ∈ R, then lift to Rprod^2
        have hmod_r : ∀ r ∈ R, Ufn b ≡ c₀fn b * a₁fn b * a₂fn b * b ^ (k - 3) [MOD r ^ 2] := by
          intro r hr
          have hbr : b % r ^ 2 ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r) := by
            have h1 := (mem_filter.mp hbR).2 r hr
            have h2 : b % r ^ 2 = (b % Rprod ^ 2) % r ^ 2 := (Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)).symm
            have h3 : (b % r ^ 2) % r = r - 1 := by
              rw [Nat.mod_mod_of_dvd b (dvd_pow_self r (by decide : 2 ≠ 0)),
                ← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
              exact h1.1
            exact ((loc r hr).Lr_iff _
              (Nat.mod_lt b (pow_pos (hR_prime r hr).pos 2))).mpr ⟨h3, h2 ▸ h1.2⟩
          have hUr : Ufn b ≡ r ^ 2 - 1 [MOD r ^ 2] :=
            ((hcrtH_R (lp₀.U (b % lp₀.B)) (Rprod ^ 2 - 1)).of_dvd (hr2_dvd_R2 r hr)).trans
              (pred_modEq_pred_of_dvd hR2_pos (pow_pos (hR_prime r hr).pos 2) (hr2_dvd_R2 r hr))
          have hc0r : c₀fn b ≡ r - 1 [MOD r ^ 2] :=
            ((hcrtH_R (lp₀.c₀ (b % lp₀.B)) c₀R).of_dvd (hr2_dvd_R2 r hr)).trans (hc₀R_crt r hr)
          have ha1r : a₁fn b ≡ a₁R r b [MOD r ^ 2] :=
            ((hcrtB_R (lp₀.a₁ (b % lp₀.B)) (a₁R_crt b)).of_dvd (hr2_dvd_R2 r hr)).trans (ha₁R_spec b r hr)
          have ha2r : a₂fn b ≡ a₂R r b [MOD r ^ 2] :=
            ((hcrtB_R (lp₀.a₂ (b % lp₀.B)) (a₂R_crt b)).of_dvd (hr2_dvd_R2 r hr)).trans (ha₂R_spec b r hr)
          have hbp : b ^ (k - 3) ≡ (b % r ^ 2) ^ (k - 3) [MOD r ^ 2] :=
            (Nat.mod_modEq b (r ^ 2)).symm.pow _
          have hsm_r := ((loc r hr).pair_spec (b % r ^ 2) hbr).2.2.2.2.2.2
          simp only [a₁R, a₂R, dif_pos hr] at ha1r ha2r
          exact hUr.trans (hsm_r.trans ((((hc0r.symm.mul ha1r.symm).mul ha2r.symm).mul hbp.symm)))
        rw [hR2_eq, Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
        have hd_nat : ∀ r ∈ R, r ^ 2 ∣
            (((c₀fn b * a₁fn b * a₂fn b * b ^ (k - 3) : ℕ) : ℤ) - (Ufn b : ℤ)).natAbs :=
          fun r hr => Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp (hmod_r r hr)))
        have hprod_dvd : ∀ s : Finset ℕ, s ⊆ R →
            (∏ r ∈ s, r ^ 2) ∣ (((c₀fn b * a₁fn b * a₂fn b * b ^ (k - 3) : ℕ) : ℤ) - (Ufn b : ℤ)).natAbs := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hs
            rw [Finset.prod_insert ha]
            have haR := hs (mem_insert_self a s)
            have hsR := (subset_insert a s).trans hs
            have hcop_as : Nat.Coprime (a ^ 2) (∏ r ∈ s, r ^ 2) := by
              apply Nat.coprime_prod_right_iff.mpr
              intro r hr
              exact ((Nat.coprime_primes (hR_prime a haR) (hR_prime r (hsR hr))).mpr
                (fun h => ha (h ▸ hr))).pow 2 2
            exact hcop_as.mul_dvd_of_dvd_of_dvd (hd_nat a haR) (ih hsR)
        exact hprod_dvd R Subset.rfl
    permit := fun b hb p hp hcl => by
      have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
      obtain ⟨hb₀, hbR⟩ := (hΩ_mem_iff b hlt).mp hb
      have hcl₀ : p ≡ b % lp₀.B [MOD lp₀.B] ∨ p ≡ lp₀.a₁ (b % lp₀.B) [MOD lp₀.B] ∨
          p ≡ lp₀.a₂ (b % lp₀.B) [MOD lp₀.B] ∨ p ≡ lp₀.c₀ (b % lp₀.B) [MOD lp₀.H] := by
        rcases hcl with h | h | h | h
        · exact Or.inl ((h.of_dvd (dvd_mul_right lp₀.B (Rprod ^ 2))).trans (Nat.mod_modEq b lp₀.B).symm)
        · exact Or.inr (Or.inl ((h.of_dvd (dvd_mul_right lp₀.B (Rprod ^ 2))).trans (hcrtB_0 _ _)))
        · exact Or.inr (Or.inr (Or.inl ((h.of_dvd (dvd_mul_right lp₀.B (Rprod ^ 2))).trans (hcrtB_0 _ _))))
        · exact Or.inr (Or.inr (Or.inr ((h.of_dvd (dvd_mul_right lp₀.H (Rprod ^ 2))).trans (hcrtH_0 _ _))))
      obtain ⟨hsp₀_dvd, hsp₀_mod⟩ := lp₀.permit (b % lp₀.B) hb₀ p hp hcl₀
      -- Split sPart (lp₀.S ∪ R) (mNu 1 p) = sPart lp₀.S (mNu 1 p) * sPart R (mNu 1 p)
      have hsp_split : sPart (lp₀.S ∪ R) (mNu 1 p) = sPart lp₀.S (mNu 1 p) * sPart R (mNu 1 p) := by
        dsimp [sPart]
        rw [Finset.filter_union, Finset.prod_union (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
      have hcop_sp : Nat.Coprime (sPart lp₀.S (mNu 1 p)) (sPart R (mNu 1 p)) := by
        dsimp [sPart]
        apply Nat.coprime_prod_left_iff.mpr
        intro ℓ hℓ
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        have hℓS : ℓ ∈ lp₀.S := (mem_filter.mp hℓ).1
        have hrR : r ∈ R := (mem_filter.mp hr).1
        have hne : ℓ ≠ r := fun h => Finset.disjoint_left.mp hdisj hℓS (h ▸ hrR)
        exact ((Nat.coprime_primes (mem_filter.mp hℓ).2 (hR_prime r hrR)).mpr hne).pow _ _
      -- Check R-part: for every r ∈ R, (mNu 1 p).factorization r = 1 and Ufn b ≡ p [MOD r]
      have hR_part : ∀ r ∈ R, (mNu 1 p).factorization r = 1 ∧ Ufn b ≡ p [MOD r] := by
        intro r hr
        have hbr : b % r ^ 2 ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r) := by
          have h1 := (mem_filter.mp hbR).2 r hr
          have h2 : b % r ^ 2 = (b % Rprod ^ 2) % r ^ 2 := (Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)).symm
          have h3 : (b % r ^ 2) % r = r - 1 := by
            rw [Nat.mod_mod_of_dvd b (dvd_pow_self r (by decide : 2 ≠ 0)),
              ← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
            exact h1.1
          exact ((loc r hr).Lr_iff _
            (Nat.mod_lt b (pow_pos (hR_prime r hr).pos 2))).mpr ⟨h3, h2 ▸ h1.2⟩
        have hp_mod : p % r = r - 1 ∧ p % r ^ 2 ≠ r ^ 2 - 1 := by
          rcases hcl with h | h | h | h
          · have h1 := h.of_dvd ((hr2_dvd_R2 r hr).trans (dvd_mul_left _ _))
            have h2 := (mem_filter.mp hbR).2 r hr
            have hb_r2 : b % r ^ 2 = (b % Rprod ^ 2) % r ^ 2 := (Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)).symm
            have hb_r : b % r = (b % Rprod ^ 2) % r :=
              (Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))).symm
            exact ⟨Eq.trans (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))) (hb_r.trans h2.1),
              by change p % r ^ 2 = b % r ^ 2 at h1; rw [h1, hb_r2]; exact h2.2⟩
          · have h1 := (h.of_dvd ((hr2_dvd_R2 r hr).trans (dvd_mul_left _ _))).trans
              (((hcrtB_R _ _).of_dvd (hr2_dvd_R2 r hr)).trans (ha₁R_spec b r hr))
            simp only [a₁R, dif_pos hr] at h1
            have ha := (loc r hr).pair_spec _ hbr
            exact ⟨Eq.trans (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))) ha.2.2.1,
              by change p % r ^ 2 = _ % r ^ 2 at h1; rw [h1]; exact ha.2.2.2.1⟩
          · have h1 := (h.of_dvd ((hr2_dvd_R2 r hr).trans (dvd_mul_left _ _))).trans
              (((hcrtB_R _ _).of_dvd (hr2_dvd_R2 r hr)).trans (ha₂R_spec b r hr))
            simp only [a₂R, dif_pos hr] at h1
            have ha := (loc r hr).pair_spec _ hbr
            exact ⟨Eq.trans (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))) ha.2.2.2.2.1,
              by change p % r ^ 2 = _ % r ^ 2 at h1; rw [h1]; exact ha.2.2.2.2.2.1⟩
          · have h1 := (h.of_dvd ((hr2_dvd_R2 r hr).trans (dvd_mul_left _ _))).trans
              (((hcrtH_R _ _).of_dvd (hr2_dvd_R2 r hr)).trans (hc₀R_crt r hr))
            have hr7 := hR_ge7 r hr
            refine ⟨?_, ?_⟩
            · have h2 := h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))
              change p % r = (r - 1) % r at h2
              rw [Nat.mod_eq_of_lt (Nat.sub_lt (hR_prime r hr).pos Nat.one_pos)] at h2
              exact h2
            · change p % r ^ 2 = (r - 1) % r ^ 2 at h1
              have hlt : r < r ^ 2 := lt_self_pow₀ (hR_prime r hr).one_lt (by decide : 1 < 2)
              rw [h1, Nat.mod_eq_of_lt ((Nat.sub_lt (hR_prime r hr).pos Nat.one_pos).trans hlt)]
              exact ne_of_lt (Nat.sub_lt_sub_right (hR_prime r hr).one_le hlt)
        have hv1 : (p ^ 2 - 1).factorization r = 1 :=
          val_sq_sub_one_eq_one_of_mod_neg_one (hR_prime r hr) (hR_ge7 r hr) hp hp_mod.1 hp_mod.2
        refine ⟨by simpa [mNu] using hv1, ?_⟩
        have hUr : Ufn b ≡ r - 1 [MOD r] :=
          (((hcrtH_R _ _).of_dvd (hr2_dvd_R2 r hr)).of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))).trans
            (pred_modEq_pred_of_dvd hR2_pos (hR_prime r hr).pos
              ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr)))
        have hpr : p ≡ r - 1 [MOD r] := by
          change p % r = (r - 1) % r
          rw [hp_mod.1, Nat.mod_eq_of_lt (Nat.sub_lt (hR_prime r hr).pos Nat.one_pos)]
        exact hUr.trans hpr.symm
      have hspR_eq : sPart R (mNu 1 p) = Rprod := by
        dsimp [sPart, Rprod]
        rw [Finset.filter_true_of_mem hR_prime]
        apply Finset.prod_congr rfl
        intro r hr
        rw [(hR_part r hr).1, pow_one]
      rw [hsp_split, hspR_eq]
      refine ⟨mul_dvd_mul hsp₀_dvd (dvd_pow_self Rprod (by decide : 2 ≠ 0)), ?_⟩
      rw [one_mul]
      apply (Nat.modEq_and_modEq_iff_modEq_mul (hspR_eq ▸ hcop_sp)).mp
      refine ⟨?_, ?_⟩
      · have hU0 := (hcrtH_0 (lp₀.U (b % lp₀.B)) (Rprod ^ 2 - 1)).of_dvd hsp₀_dvd
        rw [hd₀, one_mul] at hsp₀_mod
        exact hU0.trans hsp₀_mod
      · rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
        have hd_nat : ∀ r ∈ R, r ∣ ((p : ℤ) - (Ufn b : ℤ)).natAbs := fun r hr =>
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp (hR_part r hr).2))
        exact prod_primes_dvd (s := R) _ (fun r hr => (hR_prime r hr).prime) hd_nat
  }, rfl, rfl, rfl, hΩ_card, fun b hb => ?_⟩
  have hlt : b < B := by obtain ⟨⟨x₀, xR⟩, _, rfl⟩ := mem_image.mp hb; exact hcrtB_lt x₀ xR
  obtain ⟨hb₀, hbR⟩ := (hΩ_mem_iff b hlt).mp hb
  refine ⟨hb₀, hcrtH_0 _ _, hcrtH_R _ _, fun r hr => ?_⟩
  have hbr : b % r ^ 2 ∈ (Finset.Ico 0 (r - 1)).image (fun j => (r - 1) + j * r) := by
    have h1 := (mem_filter.mp hbR).2 r hr
    have h2 : b % r ^ 2 = (b % Rprod ^ 2) % r ^ 2 := (Nat.mod_mod_of_dvd b (hr2_dvd_R2 r hr)).symm
    have h3 : (b % r ^ 2) % r = r - 1 := by
      rw [Nat.mod_mod_of_dvd b (dvd_pow_self r (by decide : 2 ≠ 0)),
        ← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
      exact h1.1
    exact ((loc r hr).Lr_iff _
      (Nat.mod_lt b (pow_pos (hR_prime r hr).pos 2))).mpr ⟨h3, h2 ▸ h1.2⟩
  have ha_spec := (loc r hr).pair_spec _ hbr
  have hb_r : b % r = r - 1 := by
    have h1 := (mem_filter.mp hbR).2 r hr
    rw [← Nat.mod_mod_of_dvd b ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (hr2_dvd_R2 r hr))]
    exact h1.1
  have hc0_r : c₀fn b % r = r - 1 := by
    have h1 := ((hcrtH_R (lp₀.c₀ (b % lp₀.B)) c₀R).of_dvd (hr2_dvd_R2 r hr)).trans (hc₀R_crt r hr)
    have h2 := h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))
    change c₀fn b % r = (r - 1) % r at h2
    rw [Nat.mod_eq_of_lt (show r - 1 < r by have := hR_ge7 r hr; omega)] at h2
    exact h2
  have ha1_r : a₁fn b % r = r - 1 := by
    have h1 := ((hcrtB_R (lp₀.a₁ (b % lp₀.B)) (a₁R_crt b)).of_dvd (hr2_dvd_R2 r hr)).trans (ha₁R_spec b r hr)
    simp only [a₁R, dif_pos hr] at h1
    exact Eq.trans (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))) ha_spec.2.2.1
  have ha2_r : a₂fn b % r = r - 1 := by
    have h1 := ((hcrtB_R (lp₀.a₂ (b % lp₀.B)) (a₂R_crt b)).of_dvd (hr2_dvd_R2 r hr)).trans (ha₂R_spec b r hr)
    simp only [a₂R, dif_pos hr] at h1
    exact Eq.trans (h1.of_dvd (dvd_pow_self r (by decide : 2 ≠ 0))) ha_spec.2.2.2.2.1
  exact ⟨hb_r, hc0_r, ha1_r, ha2_r⟩

/-- **Corollary 11.2 (local lift construction for arbitrary nonempty `R` of primes in `(y/2, y]`)**:
for any `y ≥ 25`, any nonempty set `R` of primes in `(y/2, y]`, and any odd `k ≥ 3`,
with `m = lcm(1, ..., y)` and `Rprod = ∏ r ∈ R, r`, constructs a `LocalPrescription 1 k`
with `lp.d = 1`, `lp.H = 2 * m * Rprod`, such that for every `b ∈ lp.Ω`, any `n ∈ W*`
satisfying `n ≡ lp.U b (mod lp.H)` whose prime factors all lie in the four prescribed classes
and exceed `Rprod` satisfies:
1. `{1 ≤ d ≤ y : d ∤ n(n - 1)} = R`, and
2. `f(X)^n ≡ f(X^n) (mod n, X^d - b₀)` for every positive divisor `d ∣ Rprod`, `b₀ ∈ ℤ`, `f ∈ ℤ[X]`. -/
theorem cor_missing_local_lift {y k : ℕ} {R : Finset ℕ} (hy : 25 ≤ y)
    (hR : ∀ r ∈ R, r.Prime ∧ y / 2 < r ∧ r ≤ y) (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    let m := (Finset.Icc 1 y).lcm id
    let Rprod := ∏ r ∈ R, r
    ∃ lp : LocalPrescription 1 k,
      lp.d = 1 ∧
      lp.H = 2 * m * Rprod ∧
      ∀ b ∈ lp.Ω, ∀ n : ℕ, IsFullWilliams n →
        n ≡ lp.U b [MOD lp.H] →
        (∀ p ∈ n.primeFactors, Rprod < p ∧
          (p ≡ b [MOD lp.B] ∨ p ≡ lp.a₁ b [MOD lp.B] ∨ p ≡ lp.a₂ b [MOD lp.B] ∨
            p ≡ lp.c₀ b [MOD lp.H])) →
        (Finset.Icc 1 y).filter (fun d => ¬ d ∣ n * (n - 1)) = R ∧
        ∀ d : ℕ, 0 < d → d ∣ Rprod → ∀ (b₀ : ℤ) (f : ℤ[X]),
          ((X : (ZMod n)[X]) ^ d - C (b₀ : ZMod n)) ∣
            (f.map (Int.castRingHom (ZMod n))) ^ n -
              expand (ZMod n) n (f.map (Int.castRingHom (ZMod n))) := by
  classical
  intro m Rprod
  have hR_prime : ∀ r ∈ R, r.Prime := fun r hr => (hR r hr).1
  have hR_ge13 : ∀ r ∈ R, 13 ≤ r := fun r hr => by have := (hR r hr).2.1; omega
  have hm_pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, hj, hj0⟩ := h0
    simp only [mem_Icc, id_eq] at hj hj0; omega
  have hRprod_dvd_m : Rprod ∣ m :=
    prod_primes_dvd (s := R) m (fun r hr => (hR_prime r hr).prime)
      (fun r hr => Finset.dvd_lcm (mem_Icc.mpr ⟨(hR_prime r hr).one_le, (hR r hr).2.2⟩))
  have hmR_pos : 0 < m / Rprod :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hRprod_dvd_m) (prod_pos fun r hr => (hR_prime r hr).pos)
  set H₀ := 2 * (m / Rprod)
  have hH₀_pos : 0 < H₀ := by omega
  have hH_eq : 2 * m * Rprod = H₀ * Rprod ^ 2 := by
    dsimp [H₀]
    calc 2 * m * Rprod = 2 * (Rprod * (m / Rprod)) * Rprod := by rw [Nat.mul_div_cancel' hRprod_dvd_m]
      _ = 2 * (m / Rprod) * Rprod ^ 2 := by ring
  have hR_ndvd_H₀ : ∀ r ∈ R, ¬ r ∣ H₀ := by
    intro r hr hd
    rcases (hR_prime r hr).dvd_mul.mp hd with h2 | hm'
    · have := Nat.le_of_dvd (by decide) h2; have := hR_ge13 r hr; omega
    · have hr2 : r ^ 2 ∣ m := by
        rw [← Nat.mul_div_cancel' hRprod_dvd_m, sq]
        exact mul_dvd_mul (dvd_prod_of_mem id hr) hm'
      exact prime_sq_not_dvd_finset_lcm (hR_prime r hr) (hR r hr).2.1 hr2
  have hcop_R_16 : Nat.Coprime Rprod 16 := by
    dsimp [Rprod]
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have hodd : Odd r := (hR_prime r hr).odd_of_ne_two (by have := hR_ge13 r hr; omega)
    exact (Nat.coprime_two_right.mpr hodd).pow_right 4
  have hcop_R_9 : Nat.Coprime Rprod 9 := by
    dsimp [Rprod]
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    exact (((hR_prime r hr).coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 3) hd; have := hR_ge13 r hr; omega))).pow_right 2
  have hcop_R_25 : Nat.Coprime Rprod 25 := by
    dsimp [Rprod]
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    exact (((hR_prime r hr).coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 5) hd; have := hR_ge13 r hr; omega))).pow_right 2
  have h16_m : 16 ∣ m := Finset.dvd_lcm (mem_Icc.mpr ⟨by decide, by omega⟩)
  have h9_m : 9 ∣ m := Finset.dvd_lcm (mem_Icc.mpr ⟨by decide, by omega⟩)
  have h25_m : 25 ∣ m := Finset.dvd_lcm (mem_Icc.mpr ⟨by decide, by omega⟩)
  have h16_H₀ : 16 ∣ H₀ :=
    (hcop_R_16.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hRprod_dvd_m]; exact h16_m)).trans
      (dvd_mul_left _ 2)
  have h9_H₀ : 9 ∣ H₀ :=
    (hcop_R_9.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hRprod_dvd_m]; exact h9_m)).trans
      (dvd_mul_left _ 2)
  have h25_H₀ : 25 ∣ H₀ :=
    (hcop_R_25.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hRprod_dvd_m]; exact h25_m)).trans
      (dvd_mul_left _ 2)
  -- Choose U₀ ≡ 1 (mod m / Rprod) and U₀ ≡ 1 + 2^v (mod 2^(v+1)) where v = v_2(m / Rprod)
  set v := (m / Rprod).factorization 2
  have hv4 : 4 ≤ v :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hmR_pos.ne').mp
      (hcop_R_16.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hRprod_dvd_m]; exact h16_m))
  set oddPart := (m / Rprod) / 2 ^ v
  have h2v_dvd : 2 ^ v ∣ m / Rprod := Nat.ordProj_dvd (m / Rprod) 2
  have hH₀_split : H₀ = 2 ^ (v + 1) * oddPart := by
    dsimp [H₀, oddPart]
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2v_dvd]
  have hodd_odd : Odd oddPart := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2d : 2 ∣ oddPart := by omega
    have h2v1 : 2 ^ (v + 1) ∣ m / Rprod := by
      rw [← Nat.mul_div_cancel' h2v_dvd, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ v) h2d
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hmR_pos.ne').mp h2v1
    omega
  have hcop_2_odd : Nat.Coprime (2 ^ (v + 1)) oddPart :=
    (Nat.coprime_two_left.mpr hodd_odd).pow_left (v + 1)
  obtain ⟨U₀, hU₀_2, hU₀_odd⟩ := Nat.chineseRemainder hcop_2_odd (1 + 2 ^ v) 1
  have hU₀_cop : Nat.Coprime U₀ H₀ := by
    rw [hH₀_split]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      exact Nat.coprime_two_right.mpr (by
        have h1 := hU₀_2.of_dvd (dvd_pow_self 2 (by omega : v + 1 ≠ 0))
        have h2 : (1 + 2 ^ v) % 2 = 1 := by
          obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : v ≠ 0); omega
        rw [Nat.odd_iff]; change U₀ % 2 = (1 + 2 ^ v) % 2 at h1; omega)
    · rw [Nat.coprime_iff_gcd_eq_one, hU₀_odd.gcd_eq, Nat.gcd_one_left]
  have hU₀_gt1 : 1 < U₀ := by
    by_contra hle
    have hU0_01 : U₀ = 0 ∨ U₀ = 1 := by omega
    rcases hU0_01 with rfl | rfl
    · have := hU₀_cop.gcd_eq_one; simp at this; omega
    · have h1 : 1 ≡ 1 + 2 ^ v [MOD 2 ^ (v + 1)] := hU₀_2
      change 1 % 2 ^ (v + 1) = (1 + 2 ^ v) % 2 ^ (v + 1) at h1
      have h2v : 16 ≤ 2 ^ v := calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv4
      have hlt1 : 1 < 2 ^ (v + 1) := by rw [pow_succ]; omega
      have hlt2 : 1 + 2 ^ v < 2 ^ (v + 1) := by rw [pow_succ]; omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      omega
  have hU₀_v2 : (U₀ ^ 2 - 1).factorization 2 = v + 1 := by
    have hsub : ((1 + 2 ^ v) ^ 2 - 1).factorization 2 = v + 1 := by
      have heq : (1 + 2 ^ v) ^ 2 - 1 = 2 ^ (v + 1) * (1 + 2 ^ (v - 1)) := by
        have hpow : 2 ^ (v + 1) * 2 ^ (v - 1) = (2 ^ v) ^ 2 := by
          rw [← pow_add, ← pow_mul, show v + 1 + (v - 1) = v * 2 by omega]
        have h1 : (1 + 2 ^ v) ^ 2 = 1 + 2 ^ (v + 1) + (2 ^ v) ^ 2 := by rw [pow_succ]; ring
        rw [h1, mul_add, mul_one, hpow, add_assoc, Nat.add_sub_cancel_left]
      have hodd_f : Odd (1 + 2 ^ (v - 1)) := by
        obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : v - 1 ≠ 0); exact ⟨q, by omega⟩
      rw [heq, Nat.factorization_mul (pow_pos (by decide) _).ne' (by positivity),
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hodd_f.not_two_dvd_nat, add_zero]
    -- Wait: U₀ ≡ 1 + 2^v [MOD 2^(v+1)] determines v_2(U₀ - 1) = v and v_2(U₀ + 1) = 1, so v_2(U₀^2 - 1) = v + 1!
    have hUm1 : (U₀ - 1).factorization 2 = v :=
      val_sub_one_eq_of_modEq_two (by omega) hU₀_gt1 hU₀_2
    have hUp1 : (U₀ + 1).factorization 2 = 1 := by
      have h4 : U₀ % 4 = 1 := by
        have h1 := hU₀_2.of_dvd (pow_dvd_pow 2 (by omega : 2 ≤ v + 1))
        have h4v : 4 ∣ 2 ^ v := pow_dvd_pow 2 (by omega : 2 ≤ v)
        obtain ⟨q, hq⟩ := h4v
        change U₀ % 4 = (1 + 2 ^ v) % 4 at h1
        rw [hq] at h1; omega
      have hge1 : 1 ≤ (U₀ + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega : 2 ^ 1 ∣ U₀ + 1)
      have hlt2 : ¬ 2 ≤ (U₀ + 1).factorization 2 := fun h2 => by
        have : 4 ∣ U₀ + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2; omega
      omega
    rw [← Williams.Local.prod_neighbors hU₀_gt1.le,
      Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hUm1, hUp1]
  have hU₀_full : 1 * U₀ ≠ 1 ∧ ((1 * U₀) ^ 2 - 1).factorization 2 ≤ H₀.factorization 2 := by
    rw [one_mul, hU₀_v2]
    exact ⟨hU₀_gt1.ne', (Nat.prime_two.pow_dvd_iff_le_factorization hH₀_pos.ne').mp
      (hH₀_split ▸ dvd_mul_right _ _)⟩
  obtain ⟨lp₀, hd₀, hH₀_lp, _, _, _, hU₀_lp, _, _, _, _⟩ :=
    lemma_2_4 (d := 1) (H := H₀) (U := U₀) (ν := 1) (k := k) (S := H₀.primeFactors)
      (Or.inl rfl) squarefree_one (Nat.coprime_one_left 6) hH₀_pos rfl
      h16_H₀ h9_H₀ h25_H₀ (by simp) (by simp) hU₀_cop (by simp)
      (fun he => absurd he (Nat.not_even_iff_odd.mpr hk_odd))
      (fun h => absurd h (by decide)) (fun _ => hU₀_full)
      (by simpa using hk3)
  obtain ⟨lp, hdlp, hHlp, hBlp, _, hspec⟩ :=
    extend_prescription_minus1 hk_odd lp₀ hd₀ R
      (fun r hr => ⟨hR_prime r hr, by have := hR_ge13 r hr; omega, hH₀_lp ▸ hR_ndvd_H₀ r hr⟩)
  refine ⟨lp, hdlp, by rw [hHlp, hH₀_lp, ← hH_eq], fun b hb n hn hnU hall => ?_⟩
  obtain ⟨hb₀, hU_0, hU_R, hcl_R⟩ := hspec b hb
  have hn_U₀ : n ≡ U₀ [MOD H₀] := by
    have h1 : n ≡ lp.U b [MOD H₀] := hnU.of_dvd (by rw [hHlp, hH₀_lp]; exact dvd_mul_right H₀ _)
    have h2 : lp.U b ≡ lp₀.U (b % lp₀.B) [MOD H₀] := hH₀_lp ▸ hU_0
    have h3 : lp₀.U (b % lp₀.B) ≡ U₀ [MOD H₀] := hH₀_lp ▸ hU₀_lp _ hb₀
    exact h1.trans (h2.trans h3)
  have hU₀_mR : U₀ ≡ 1 [MOD m / Rprod] := by
    have hmR_split : m / Rprod = 2 ^ v * oddPart := (Nat.mul_div_cancel' h2v_dvd).symm
    have hcop_2v : Nat.Coprime (2 ^ v) oddPart := (Nat.coprime_two_left.mpr hodd_odd).pow_left v
    rw [hmR_split]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop_2v).mp
    refine ⟨?_, hU₀_odd⟩
    exact (hU₀_2.of_dvd (pow_dvd_pow 2 (Nat.le_succ v))).trans (by
      rw [Nat.ModEq, Nat.add_mod_right])
  have hn_mR : n ≡ 1 [MOD m / Rprod] :=
    (hn_U₀.of_dvd (dvd_mul_left (m / Rprod) 2)).trans hU₀_mR
  have hmR_dvd_n1 : m / Rprod ∣ n - 1 := (Nat.modEq_iff_dvd' hn.1.pos).mp hn_mR.symm
  have hR2_pos : 0 < Rprod ^ 2 := pow_pos (prod_pos fun r hr => (hR_prime r hr).pos) 2
  have hn_R : ∀ r ∈ R, n % r = r - 1 := by
    intro r hr
    have hr_dvd_R2 : r ∣ Rprod ^ 2 :=
      (dvd_prod_of_mem id hr).trans (dvd_pow_self Rprod (by decide : 2 ≠ 0))
    have h1 : n ≡ lp.U b [MOD r] :=
      hnU.of_dvd (by rw [hHlp]; exact hr_dvd_R2.trans (dvd_mul_left _ _))
    have h2 : lp.U b ≡ Rprod ^ 2 - 1 [MOD r] := hU_R.of_dvd hr_dvd_R2
    have h3 : Rprod ^ 2 - 1 ≡ r - 1 [MOD r] := by
      obtain ⟨q, hq⟩ := hr_dvd_R2
      rw [Nat.modEq_iff_dvd]
      refine ⟨1 - (q : ℤ), ?_⟩
      have hc1 : ((Rprod ^ 2 - 1 : ℕ) : ℤ) = (Rprod ^ 2 : ℤ) - 1 := Int.ofNat_sub hR2_pos
      have hc2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub (hR_prime r hr).one_le
      rw [hc1, hc2, show (Rprod ^ 2 : ℤ) = (r : ℤ) * q by exact_mod_cast hq]; ring
    have hmod := h1.trans (h2.trans h3)
    change n % r = (r - 1) % r at hmod
    rw [Nat.mod_eq_of_lt (show r - 1 < r by have := hR_ge13 r hr; omega)] at hmod
    exact hmod
  refine ⟨?_, ?_⟩
  · ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hd1, hdy⟩, hndvd⟩
      by_contra hdR
      apply hndvd
      have hdm : d ∣ m := Finset.dvd_lcm (mem_Icc.mpr ⟨hd1, hdy⟩)
      have hcop_dR : Nat.Coprime d Rprod := by
        dsimp [Rprod]
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        rw [Nat.coprime_comm, (hR_prime r hr).coprime_iff_not_dvd]
        intro hrd
        obtain ⟨q, hq⟩ := hrd
        have hq_pos : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hp
          · simp at hq; omega
          · exact hp
        have hq_lt2 : q < 2 := by
          have h2r : y < 2 * r := by have := (hR r hr).2.1; omega
          nlinarith
        have hq1 : q = 1 := by omega
        subst hq1; rw [mul_one] at hq
        exact hdR (hq ▸ hr)
      have hd_mR : d ∣ m / Rprod :=
        hcop_dR.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hRprod_dvd_m])
      exact dvd_mul_of_dvd_right (hd_mR.trans hmR_dvd_n1) n
    · intro hdR
      exact ⟨⟨(hR_prime d hdR).one_le, (hR d hdR).2.2⟩,
        not_dvd_mul_pred_of_mod_neg_one (hR_prime d hdR) (by have := hR_ge13 d hdR; omega)
          hn.1.pos (hn_R d hdR)⟩
  · intro d hd_pos hd_R b₀ f
    refine lem_universal hd_pos hn (fun p hp => ?_) b₀ f
    have hd_le : d ≤ Rprod := Nat.le_of_dvd (prod_pos fun r hr => (hR_prime r hr).pos) hd_R
    refine ⟨lt_of_le_of_lt hd_le (hall p hp).1, hd_R.trans ?_⟩
    refine prod_primes_dvd (s := R) (p + 1) (fun r hr => (hR_prime r hr).prime) (fun r hr => ?_)
    have hr_R2 : r ∣ Rprod ^ 2 :=
      (dvd_prod_of_mem id hr).trans (dvd_pow_self Rprod (by decide : 2 ≠ 0))
    have hpr : p % r = r - 1 := by
      obtain ⟨hbr, hc0r, ha1r, ha2r⟩ := hcl_R r hr
      rcases (hall p hp).2 with h | h | h | h
      · exact Eq.trans (h.of_dvd (by rw [hBlp]; exact hr_R2.trans (dvd_mul_left _ _))) hbr
      · exact Eq.trans (h.of_dvd (by rw [hBlp]; exact hr_R2.trans (dvd_mul_left _ _))) ha1r
      · exact Eq.trans (h.of_dvd (by rw [hBlp]; exact hr_R2.trans (dvd_mul_left _ _))) ha2r
      · exact Eq.trans (h.of_dvd (by rw [hHlp]; exact hr_R2.trans (dvd_mul_left _ _))) hc0r
    exact Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, hpr, Nat.mod_eq_of_lt (hR_prime r hr).one_lt,
        Nat.sub_add_cancel (hR_prime r hr).one_le, Nat.mod_self])

/-! ### Proposition 11.3: Kernel-checked computation of `τ_{83, 5} = 689` -/

/-- A degree-`< 5` polynomial over `𝔽_{83}` represented by its 5 coefficients in `ℕ`. -/
abbrev Vec5 := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Multiplication in `𝔽_{83}[X] / (X^5 - 1)`. -/
def mul5 (a b : Vec5) : Vec5 :=
  let (a0, a1, a2, a3, a4) := a
  let (b0, b1, b2, b3, b4) := b
  ((a0 * b0 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) % 83,
   (a0 * b1 + a1 * b0 + a2 * b4 + a3 * b3 + a4 * b2) % 83,
   (a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4 + a4 * b3) % 83,
   (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4) % 83,
   (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) % 83)

/-- Structurally recursive binary exponentiation in `𝔽_{83}[X] / (X^5 - 1)`. -/
def pow5Fuel : ℕ → Vec5 → Vec5 → ℕ → Vec5
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, e =>
    let acc' := if e % 2 = 1 then mul5 acc base else acc
    pow5Fuel fuel acc' (mul5 base base) (e / 2)

/-- Evaluation of a `Vec5` at an element `z` of a `CharP _ 83` field. -/
def eval5 {K : Type*} [CommRing K] (v : Vec5) (z : K) : K :=
  (v.1 : K) + (v.2.1 : K) * z + (v.2.2.1 : K) * z ^ 2 +
    (v.2.2.2.1 : K) * z ^ 3 + (v.2.2.2.2 : K) * z ^ 4

private lemma natCast_mod83 {K : Type*} [CommRing K] [CharP K 83] (n : ℕ) :
    ((n % 83 : ℕ) : K) = (n : K) := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.div_add_mod n 83).symm
  push_cast at h
  have h83 : (83 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 83
  rw [h83, zero_mul, zero_add] at h
  exact h.symm

private lemma eval5_mul5 {K : Type*} [CommRing K] [CharP K 83]
    (a b : Vec5) {z : K} (hz : z ^ 5 = 1) :
    eval5 (mul5 a b) z = eval5 a z * eval5 b z := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  simp only [mul5, eval5, natCast_mod83]
  push_cast
  have hz6 : z ^ 6 = z := by rw [pow_succ, hz, one_mul]
  have hz7 : z ^ 7 = z ^ 2 := by rw [pow_succ, hz6, sq]
  have hz8 : z ^ 8 = z ^ 3 := by rw [pow_succ, hz7]; ring
  have h1 : z ^ 5 - 1 = 0 := sub_eq_zero.mpr hz
  have h2 : z ^ 6 - z = 0 := sub_eq_zero.mpr hz6
  have h3 : z ^ 7 - z ^ 2 = 0 := sub_eq_zero.mpr hz7
  have h4 : z ^ 8 - z ^ 3 = 0 := sub_eq_zero.mpr hz8
  linear_combination
    -((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 : K)) * h1 -
    ((a2 * b4 + a3 * b3 + a4 * b2 : K)) * h2 -
    ((a3 * b4 + a4 * b3 : K)) * h3 -
    ((a4 * b4 : K)) * h4

private lemma eval5_pow5Fuel {K : Type*} [CommRing K] [CharP K 83]
    {z : K} (hz : z ^ 5 = 1) :
    ∀ (fuel : ℕ) (acc base : Vec5) (e : ℕ), e < 2 ^ fuel →
      eval5 (pow5Fuel fuel acc base e) z = eval5 acc z * (eval5 base z) ^ e
  | 0, acc, base, e, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [pow5Fuel]
  | fuel + 1, acc, base, e, he => by
    simp only [pow5Fuel]
    have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    rw [eval5_pow5Fuel hz fuel _ _ _ hdiv, eval5_mul5 base base hz]
    split_ifs with hodd
    · rw [eval5_mul5 acc base hz]
      have heq : e = 1 + 2 * (e / 2) := by omega
      conv_rhs => rw [heq]
      rw [pow_add, pow_one, pow_mul, sq]
      ring
    · have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq]
      rw [pow_mul, sq]

private lemma pow5_e13 :
    pow5Fuel 25 (1, 0, 0, 0, 0) (2, 1, 0, 0, 0) (83 + 10 * 13 * (83 ^ 2 - 1)) =
      (44, 81, 74, 42, 11) := by
  decide

private lemma pow5_e53 :
    pow5Fuel 25 (1, 0, 0, 0, 0) (2, 1, 0, 0, 0) (83 + 10 * 53 * (83 ^ 2 - 1)) =
      (28, 12, 8, 9, 29) := by
  decide

private lemma not_tau_83_5_dvd_of_const_ne_two {j c0 c1 c2 c3 c4 : ℕ}
    (he : 83 + 10 * j * (83 ^ 2 - 1) < 2 ^ 25)
    (hpow : pow5Fuel 25 (1, 0, 0, 0, 0) (2, 1, 0, 0, 0) (83 + 10 * j * (83 ^ 2 - 1)) =
      (c0, c1, c2, c3, c4))
    (hc0 : c0 % 83 ≠ 2) :
    ¬ @AstraShunia.tau 83 5 ⟨by decide⟩ ∣ j := by
  classical
  haveI : Fact (Nat.Prime 83) := ⟨by decide⟩
  intro htau
  let K := ClosureAt 83
  set e := 83 + 10 * j * (83 ^ 2 - 1)
  have hval : ∀ z : K, z ^ 5 = 1 → (z + 2) ^ e = z ^ 3 + 2 := by
    intro z hz
    have h83 : (z + 2) ^ 83 = z ^ 3 + 2 := by
      rw [add_pow_char]
      have h2p : (2 : K) ^ 83 = 2 := by
        simpa only [one_pow, one_add_one_eq_two] using add_pow_char (1 : K) 1 83
      have hz83 : z ^ 83 = z ^ 3 := by
        calc z ^ 83 = z ^ (5 * 16 + 3) := congrArg (z ^ ·) (by decide)
          _ = (z ^ 5) ^ 16 * z ^ 3 := by rw [pow_add, pow_mul]
          _ = z ^ 3 := by rw [hz, one_pow, one_mul]
      rw [h2p, hz83]
    have hper : (z + 2) ^ (10 * j * (83 ^ 2 - 1)) = 1 := by
      have hrearr : 10 * j * (83 ^ 2 - 1) = AstraShunia.period 83 5 * j := by
        unfold AstraShunia.period; ring
      rw [hrearr, pow_mul,
        AstraShunia.quotient_period (p := 83) (r := 5) (by decide) (by decide) hz]
      by_cases hz1 : z = 1
      · subst hz1
        have h3ne : (1 + 2 : K) ≠ 0 := by
          intro h0
          have h3 : (3 : K) = 0 := by linear_combination h0
          have := (CharP.cast_eq_zero_iff K 83 3).mp (by simpa using h3)
          omega
        rw [inv_one, div_self h3ne, one_pow, one_pow]
      · have hmem : z ∈ (nthRootsFinset 5 (1 : K)).erase 1 :=
          mem_erase.mpr ⟨hz1, (mem_nthRootsFinset (by decide : 0 < 5) _).mpr hz⟩
        have hord : orderOf (((z⁻¹ + 2) / (z + 2)) ^ (2 * 5)) ∣ j :=
          (Finset.dvd_lcm hmem).trans htau
        exact orderOf_dvd_iff_pow_eq_one.mp hord
    change (z + 2) ^ (83 + 10 * j * (83 ^ 2 - 1)) = z ^ 3 + 2
    rw [pow_add, h83, hper, mul_one]
  -- Define the degree-≤ 4 polynomial P(X) = c0 + c1*X + c2*X^2 + c3*X^3 + c4*X^4 - (X^3 + 2)
  let P : K[X] := C (c0 : K) + C (c1 : K) * X + C (c2 : K) * X ^ 2 +
    C (c3 : K) * X ^ 3 + C (c4 : K) * X ^ 4 - (X ^ 3 + C (2 : K))
  have hP_eval : ∀ z : K, z ^ 5 = 1 → P.eval z = 0 := by
    intro z hz
    have h1 := eval5_pow5Fuel hz 25 (1, 0, 0, 0, 0) (2, 1, 0, 0, 0) e he
    rw [hpow] at h1
    have hacc : eval5 (1, 0, 0, 0, 0) z = 1 := by simp [eval5]
    have hbase : eval5 (2, 1, 0, 0, 0) z = z + 2 := by simp [eval5]; ring
    rw [hacc, one_mul, hbase, hval z hz] at h1
    dsimp [P]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    dsimp [eval5] at h1
    linear_combination h1
  have hP_deg : P.natDegree < 5 := by
    have h1 : (C (c0 : K) + C (c1 : K) * X + C (c2 : K) * X ^ 2 +
        C (c3 : K) * X ^ 3 + C (c4 : K) * X ^ 4 : K[X]).natDegree ≤ 4 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (natDegree_C_mul_le _ _).trans (by simp)
          · exact (natDegree_C_mul_le _ _).trans (by simp)
        · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (X ^ 3 + C (2 : K) : K[X]).natDegree ≤ 4 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have h3 : P.natDegree ≤ 4 := (natDegree_sub_le _ _).trans (max_le h1 h2)
    omega
  have hQ_dvd : ((X : K[X]) ^ 5 - 1) ∣ P := by
    by_cases hP0 : P = 0
    · rw [hP0]; exact dvd_zero _
    have h5ne : (5 : K) ≠ 0 := by
      intro h0
      have := (CharP.cast_eq_zero_iff K 83 5).mp (by simpa using h0)
      omega
    have hsep : ((X : K[X]) ^ 5 - 1).Separable := by
      simpa using separable_X_pow_sub_C (1 : K) h5ne one_ne_zero
    have hmonic : ((X : K[X]) ^ 5 - 1).Monic := by
      simpa using monic_X_pow_sub_C (1 : K) (by decide : 5 ≠ 0)
    rw [IsAlgClosed.dvd_iff_roots_le_roots hmonic.ne_zero hP0,
      Multiset.le_iff_subset (nodup_roots hsep)]
    intro z hz
    rw [mem_roots hP0]
    exact hP_eval z (by simpa [IsRoot.def, sub_eq_zero] using (mem_roots hmonic.ne_zero).mp hz)
  have hQ_deg : ((X : K[X]) ^ 5 - 1).natDegree = 5 := by
    simpa using natDegree_X_pow_sub_C (R := K) (n := 5) (r := (1 : K))
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_dvd_of_natDegree_lt hQ_dvd (by rw [hQ_deg]; exact hP_deg)
  have hcoeff0 : P.coeff 0 = 0 := by rw [hP0, coeff_zero]
  dsimp [P] at hcoeff0
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C] at hcoeff0
  have hdiff : ((c0 : K) - 2) = 0 := by simpa using hcoeff0
  have heq_cast : ((c0 % 83 : ℕ) : K) = ((2 : ℕ) : K) := by
    rw [natCast_mod83]
    exact sub_eq_zero.mp hdiff
  have hdvd : 83 ∣ (c0 % 83 : ℤ) - 2 := by
    have hsub : (((c0 % 83 : ℕ) : ℤ) - 2 : ℤ) = (c0 % 83 : ℤ) - 2 := rfl
    apply (CharP.intCast_eq_zero_iff K 83 _).mp
    push_cast
    exact sub_eq_zero.mpr heq_cast
  have hlt : c0 % 83 < 83 := Nat.mod_lt c0 (by decide)
  obtain ⟨q, hq⟩ := hdvd
  omega

/-- **Proposition 11.3 computation**: `τ_{83, 5} = 689 = 13 · 53`, the full upper bound
`(83^2 + 1) / (2 · 5)` in `(11.4)`. Verified directly in the Lean kernel without
`native_decide`. -/
theorem tau_83_5_eq_689 : @AstraShunia.tau 83 5 ⟨by decide⟩ = 689 := by
  haveI : Fact (Nat.Prime 83) := ⟨by decide⟩
  have hup : AstraShunia.tau 83 5 ∣ 689 := by
    have h := (AstraShunia.tau_upper (p := 83) (r := 5) (by decide) (by decide)
      (by decide) (by decide)).2
    simpa using h
  have hnot13 : ¬ AstraShunia.tau 83 5 ∣ 13 :=
    not_tau_83_5_dvd_of_const_ne_two (by decide) pow5_e13 (by decide)
  have hnot53 : ¬ AstraShunia.tau 83 5 ∣ 53 :=
    not_tau_83_5_dvd_of_const_ne_two (by decide) pow5_e53 (by decide)
  have h689 : 689 = 13 * 53 := by decide
  rw [h689] at hup
  have hp13 : Nat.Prime 13 := by decide
  have hp53 : Nat.Prime 53 := by decide
  have h13_dvd : 13 ∣ AstraShunia.tau 83 5 := by
    by_contra hnd
    exact hnot53 ((hp13.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hup)
  have h53_dvd : 53 ∣ AstraShunia.tau 83 5 := by
    by_contra hnd
    exact hnot13 ((hp53.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_right hup)
  have hmul : 13 * 53 ∣ AstraShunia.tau 83 5 :=
    (show Nat.Coprime 13 53 by decide).mul_dvd_of_dvd_of_dvd h13_dvd h53_dvd
  exact Nat.dvd_antisymm hup hmul

end Williams.Reciprocal
