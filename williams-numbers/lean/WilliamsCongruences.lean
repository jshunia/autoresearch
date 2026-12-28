import WilliamsTests

/-!
# Polynomial congruences with a varying prime modulus

All exponents used in an equality of powers are natural numbers. Differences
of exponents in the order test are integers, even when n < p^k.
-/

namespace AstraShunia
open Polynomial Finset

/-- The local hypotheses in Proposition 9.1. -/
structure Residues (n r t : ℕ) : Prop where
  full : Condition12 n
  prime : r.Prime
  large : 5 ≤ r
  root : r ∣ t ^ 2 + 1
  factors : ∀ p ∈ n.primeFactors, p % 240 = 83 ∧ p ≡ t [MOD r]

namespace Residues
variable {n r t : ℕ} (h : Residues n r t)
include h

lemma factor_root (p : ℕ) (hp : p ∈ n.primeFactors) : r ∣ p^2 + 1 :=
  (((h.factors p hp).2.pow 2).add_right 1 |>.dvd_iff (dvd_refl _)).mpr h.root

lemma coprime_factor (p : ℕ) (hp : p ∈ n.primeFactors) : ¬ p ∣ r := by
  intro hd
  have he := Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) h.prime |>.mp hd
  have h1 := (Nat.dvd_add_iff_right (dvd_pow_self p (by decide : 2 ≠ 0))).mpr
    (he.symm ▸ h.factor_root p hp : p ∣ p^2 + 1)
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1

lemma product_mod {m a : ℕ} (ha : ∀ p ∈ n.primeFactors, p ≡ a [MOD m]) :
    n ≡ a ^ n.primeFactors.card [MOD m] := by
  have he := Nat.ModEq.prod ha
  rw [Nat.prod_primeFactors_of_squarefree h.full.1, prod_const] at he
  exact he

theorem square : r ∣ n^2 + 1 := by
  have he := (h.product_mod (fun p hp => (h.factors p hp).2)).pow 2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h.root
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg] at ht
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm _ 2, pow_mul,
    ht, ((condition12_iff_full n).mp h.full).2.2.2.2.1.neg_one_pow] at he'
  rw [he', neg_add_cancel]

/-- Keeping the extra binary digit of every factor gives the factor 2 in
the exponent modulus, which does not follow from the quadratic condition alone. -/
theorem lifted (p : ℕ) (hp : p ∈ n.primeFactors) :
    n ≡ p ^ n.primeFactors.card [MOD 2*r*(p^2-1)] := by
  have h83 := (h.factors p hp).1
  have hp2 : 1 ≤ p^2 := by nlinarith [(Nat.prime_of_mem_primeFactors hp).two_le]
  have h16 : p ≡ 3 [MOD 16] := by unfold Nat.ModEq; omega
  have h9 : (p^2 - 1) % 16 = 8 := by
    have hs : p^2 % 16 = 9 := (h16.pow 2).trans (by decide : 3^2 ≡ 9 [MOD 16])
    omega
  have hn16 : n ≡ p ^ n.primeFactors.card [MOD 16] := by
    apply h.product_mod
    intro q hq
    have := (h.factors q hq).1
    unfold Nat.ModEq
    omega
  have hnr : n ≡ p ^ n.primeFactors.card [MOD r] :=
    h.product_mod (fun q hq => (h.factors q hq).2.trans (h.factors p hp).2.symm)
  have hbase : n ≡ p ^ n.primeFactors.card [MOD p^2-1] := by
    have hle := Nat.le_of_dvd (by have := h.full.2.1; omega : 0 < n)
      (Nat.dvd_of_mem_primeFactors hp)
    have hnp := (Nat.modEq_iff_dvd' hle).mpr (h.full.2.2.2 p hp).2
    obtain ⟨k, hk⟩ := ((condition12_iff_full n).mp h.full).2.2.2.2.1
    rw [hk, pow_succ p (2*k), pow_mul p 2 k]
    have he : 1 ≡ p^2 [MOD p^2-1] := (Nat.modEq_iff_dvd' hp2).mpr (dvd_refl _)
    simpa using hnp.symm.trans (by simpa using (he.pow k).mul_right p :
      p ≡ (p^2)^k*p [MOD p^2-1])
  have hc : r.Coprime (p^2-1) := by
    apply h.prime.coprime_iff_not_dvd.mpr
    intro hd
    have hh := Nat.dvd_sub (h.factor_root p hp) hd
    rw [show p^2+1-(p^2-1) = 2 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    have := h.large
    omega
  rw [mul_comm 2 r, mul_assoc, ← Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr
      (h.prime.odd_of_ne_two (by have := h.large; omega)), hc⟩)]
  refine ⟨hnr, ?_⟩
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd] at hn16 hbase ⊢
  obtain ⟨b,hb⟩ := hbase
  rw [hb] at hn16 ⊢
  obtain ⟨v,hv⟩ : ∃ v, p^2-1 = 8*(2*v+1) := ⟨(p^2-1)/16, by omega⟩
  rw [hv, mul_assoc, show 16 = 8*2 by decide] at hn16
  have he := (Nat.coprime_two_left.mpr (show Odd (2*v+1) from ⟨v,rfl⟩)).dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (by decide : (8:ℕ) ≠ 0)).mp hn16)
  rw [mul_comm 2]
  exact Nat.mul_dvd_mul_left _ he

end Residues

abbrev ClosureAt (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

/-- Test a monic polynomial congruence in each residue characteristic. -/
theorem roots_criterion {n r : ℕ} (hs : Squarefree n) (hr : 0 < r)
    (hp : ∀ p ∈ n.primeFactors, ¬p ∣ r) (g : (ZMod n)[X]) :
    X ^ r - 1 ∣ g ↔
    ∀ (p : ℕ) (hm : p ∈ n.primeFactors) [_fp : Fact p.Prime] (z : ClosureAt p),
      z^r = 1 → (g.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors hm) (ClosureAt p))).eval z = 0 := by
  have hm : ((X : (ZMod n)[X]) ^ r - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod n) hr.ne'
  constructor
  · intro hd p hmem fp z hz
    have he := map_dvd (ZMod.castHom (Nat.dvd_of_mem_primeFactors hmem) (ClosureAt p)) hd
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] at he
    apply dvd_iff_isRoot.mp
    exact dvd_trans (dvd_iff_isRoot.mpr (by simp [IsRoot.def, hz])) he
  · intro h
    apply (modByMonic_eq_zero_iff_dvd hm).mp
    ext i
    rw [coeff_zero]
    let a := (g %ₘ (X ^ r - 1)).coeff i
    haveI : NeZero n := ⟨hs.ne_zero⟩
    change a = 0
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    have hv : ∀ p ∈ n.primeFactors, p ∣ a.val := by
      intro p hmem
      haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hmem⟩
      let f := ZMod.castHom (Nat.dvd_of_mem_primeFactors hmem) (ClosureAt p)
      have hd : X^r - 1 ∣ g.map f := by
        by_cases hg : g.map f = 0
        · rw [hg]; exact dvd_zero _
        have hne : (r : ClosureAt p) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p _).mp (hp p hmem)
        have hsep : ((X : (ClosureAt p)[X]) ^ r - 1).Separable := by
          simpa using separable_X_pow_sub_C (1 : ClosureAt p) hne one_ne_zero
        have hmonic : ((X : (ClosureAt p)[X]) ^ r - 1).Monic := by
          simpa using monic_X_pow_sub_C (1 : ClosureAt p) hr.ne'
        rw [IsAlgClosed.dvd_iff_roots_le_roots hmonic.ne_zero hg,
          Multiset.le_iff_subset (nodup_roots hsep)]
        intro z hz
        apply (mem_roots hg).mpr
        apply h p hmem z
        simpa [IsRoot.def, sub_eq_zero] using (mem_roots hmonic.ne_zero).mp hz
      have he : (g %ₘ (X ^ r - 1)).map f = 0 := by
        rw [map_modByMonic f hm, modByMonic_eq_zero_iff_dvd (hm.map f)]
        simpa using hd
      have hzero : f a = 0 := by unfold a; rw [← coeff_map, he, coeff_zero]
      exact (CharP.cast_eq_zero_iff (ClosureAt p) p _).mp (by
        rw [← map_natCast f, ZMod.natCast_zmod_val, hzero])
    have hh := prod_primes_dvd a.val (fun p h => (Nat.prime_of_mem_primeFactors h).prime) hv
    rwa [Nat.prod_primeFactors_of_squarefree hs] at hh

/-- Base period for the polynomial X - 1. -/
def period (p r : ℕ) := 2*r*(p^2-1)

section Local
variable {p r : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
private lemma inversion (hpr : r ∣ p^2+1) {z : K} (hz : z^r = 1) :
    z^(p^2) * z = 1 := by
  rw [← pow_succ]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hz).trans hpr)

lemma difference_period (hpr : r ∣ p^2+1) {z : K} (hz : z^r = 1) (hne : z ≠ 1) :
    (z-1)^period p r = 1 := by
  have hp2 : 1 ≤ p^2 := by nlinarith [(Fact.out : p.Prime).two_le]
  have he : (z-1)^(p^2-1) * z = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp2, sub_pow_char_pow, one_pow,
      sub_mul, inversion hpr hz]
    ring
  unfold period
  rw [mul_comm, pow_mul]
  have he' := congrArg (· ^ (2*r)) he
  rw [mul_pow, mul_comm 2 r, pow_mul z, hz, one_pow, mul_one, mul_comm r 2, pow_mul (-1 : K),
      neg_one_sq, one_pow] at he'
  exact he'

private lemma two_fixed (p k : ℕ) [Fact p.Prime] [CharP K p] :
    (2 : K)^(p^k) = 2 := by
  simpa only [one_pow, one_add_one_eq_two] using add_pow_char_pow (1 : K) 1 p k

lemma shift_nonzero (hbig : 5 ≤ p) (hpr : r ∣ p^2+1) {z : K} (hz : z^r = 1) :
    z+2 ≠ 0 := by
  intro he
  have hinv := inversion hpr hz
  have hz2 : z^(p^2) + 2 = 0 := by
    rw [← two_fixed (K := K) p 2, ← add_pow_char_pow, he, zero_pow (by positivity)]
  rw [show z^(p^2) = -2 from eq_neg_of_add_eq_zero_left hz2,
      show z = -2 from eq_neg_of_add_eq_zero_left he] at hinv
  have h3 : (3 : K) = 0 := by linear_combination hinv
  have h3' : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h3)
  have := Nat.le_of_dvd (by decide : 0 < 3) h3'
  omega

/-- The order in (9.2) can be computed without an inverse. -/
lemma quotient_period (hbig : 5 ≤ p) (hpr : r ∣ p^2+1) {z : K} (hz : z^r = 1) :
    (z+2)^period p r = ((z⁻¹+2)/(z+2))^(2*r) := by
  have he : z^(p^2) = z⁻¹ := eq_inv_of_mul_eq_one_left (inversion hpr hz)
  unfold period
  rw [mul_comm, pow_mul]
  congr 1
  apply (eq_div_iff (shift_nonzero hbig hpr hz)).mpr
  rw [← pow_succ, Nat.sub_add_cancel (by nlinarith : 1 ≤ p^2), add_pow_char_pow,
    two_fixed p 2, he]

end Local

/-- Proposition 6.5 for X - 1, in the form used for the varying modulus. -/
theorem Residues.agrawal {n r t : ℕ} (h : Residues n r t) :
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) := by
  apply (roots_criterion h.full.1 h.prime.pos h.coprime_factor _).mpr
  intro p hm fp z hz
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
    eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
  by_cases hz' : z = 1
  · simp [hz', show n ≠ 0 by have := h.full.2.1; omega]
  have hnr := h.lifted p hm
  have hmod := hnr.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left r 2) (p^2-1))
  rw [pow_eq_pow_of_modEq hnr (difference_period (h.factor_root p hm) hz hz'),
    sub_pow_char_pow, one_pow, pow_eq_pow_of_modEq hmod hz]

/-- The lcm in (9.2). We work in the algebraic closure, so the definition
does not require selecting a particular model of the quartic extension. -/
noncomputable def tau (p r : ℕ) [Fact p.Prime] : ℕ := by
  classical
  exact ((nthRootsFinset r (1 : ClosureAt p)).erase 1).lcm
    (fun z => orderOf (((z⁻¹+2)/(z+2))^(2*r)))

private lemma order_test {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    {a b E : ℕ} (h : a ≡ b [MOD E]) :
    u^a = u^b ↔ (orderOf (u^E) : ℤ) ∣ ((a : ℤ)-b) / E := by
  let x : Kˣ := Units.mk0 u hu
  have hpow : u^a = u^b ↔ x^b = x^a := by
    rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact eq_comm
  have hd := Nat.modEq_iff_dvd.mp h.symm
  rw [hpow, pow_eq_pow_iff_modEq, Nat.modEq_iff_dvd, ← orderOf_units (y := x),
    Int.natCast_dvd, Int.natCast_dvd, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
    ← pow_mul, ← Int.natAbs_natCast E, ← Int.natAbs_mul]
  rw [Int.natAbs_natCast, Int.mul_ediv_cancel_of_dvd hd]
  rfl

/-- The upper bound in (9.3) for arbitrary large enough local primes. -/
theorem tau_upper {p r : ℕ} [Fact p.Prime] (hr : r.Prime) (hr5 : 5 ≤ r)
    (hp5 : 5 ≤ p) (hpr : r ∣ p^2+1) :
    2*r ∣ p^2+1 ∧ tau p r ∣ (p^2+1)/(2*r) := by
  classical
  have h2r : 2*r ∣ p^2+1 := by
    apply (Nat.coprime_two_left.mpr (hr.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd _ hpr
    have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hodd := Nat.odd_iff.mp (ho.pow (n := 2))
    omega
  refine ⟨h2r, ?_⟩
  apply Finset.lcm_dvd_iff.mpr
  intro z hz
  have hz' := (mem_nthRootsFinset hr.pos _).mp (mem_erase.mp hz).2
  rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, Nat.mul_div_cancel' h2r, pow_succ, div_pow,
    add_pow_char_pow, add_pow_char_pow, two_fixed p 2, inv_pow,
    show z^(p^2) = z⁻¹ from eq_inv_of_mul_eq_one_left (inversion hpr hz'), inv_inv]
  rw [← inv_div, inv_mul_cancel₀ (div_ne_zero (shift_nonzero hp5 hpr
    (show (z⁻¹)^r = 1 by rw [inv_pow, hz', inv_one])) (shift_nonzero hp5 hpr hz'))]

namespace Residues
variable {n r t : ℕ} (h : Residues n r t)
include h

private lemma bounds (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have := (h.factors p hp).1
  omega

private lemma twice_dvd (p : ℕ) (hp : p ∈ n.primeFactors) : 2*r ∣ p^2+1 := by
  haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact (tau_upper h.prime h.large (h.bounds p hp) (h.factor_root p hp)).1

theorem tau_dvd (p : ℕ) (hp : p ∈ n.primeFactors) [Fact p.Prime] :
    tau p r ∣ (p^2+1)/(2*r) :=
  (tau_upper h.prime h.large (h.bounds p hp) (h.factor_root p hp)).2

private lemma extra_local (p : ℕ) (hp : p ∈ n.primeFactors) [Fact p.Prime]
    {k : ℕ} (hl : n ≡ p^k [MOD period p r]) :
    (∀ z : ClosureAt p, z^r = 1 → (z+2)^n = z^n+2) ↔
    (tau p r : ℤ) ∣ ((n : ℤ) - (p:ℤ)^k) / period p r := by
  classical
  have hpr := h.factor_root p hp
  have hp5 := h.bounds p hp
  have hmod := hl.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left r 2) (p^2-1))
  have hx (z : ClosureAt p) (hz : z^r = 1) :
      (z+2)^n = z^n+2 ↔ (orderOf (((z⁻¹+2)/(z+2))^(2*r)) : ℤ) ∣
        ((n:ℤ) - (p:ℤ)^k) / period p r := by
    have he := order_test (shift_nonzero hp5 hpr hz) hl
    rw [quotient_period hp5 hpr hz, add_pow_char_pow, two_fixed p k, Nat.cast_pow,
      ← pow_eq_pow_of_modEq hmod hz] at he
    exact he
  rw [Int.natCast_dvd, tau, Finset.lcm_dvd_iff]
  constructor
  · intro H z hz
    have hz' := (mem_nthRootsFinset h.prime.pos _).mp (mem_erase.mp hz).2
    exact Int.natCast_dvd.mp ((hx z hz').mp (H z hz'))
  · intro H z hz
    by_cases he : z = 1
    · subst z
      have hper : (1+2 : ClosureAt p)^period p r = 1 := by
        rw [quotient_period hp5 hpr hz, inv_one, div_self (shift_nonzero hp5 hpr hz), one_pow]
      rw [pow_eq_pow_of_modEq hl hper, add_pow_char_pow, two_fixed p k, one_pow, one_pow]
    · exact (hx z hz).mpr (Int.natCast_dvd.mpr (H z (mem_erase.mpr
        ⟨he, (mem_nthRootsFinset h.prime.pos _).mpr hz⟩)))

/-- Proposition 9.1, including negative values of the quotient. -/
theorem extra_iff :
    ((X : (ZMod n)[X])^r - 1) ∣ (X+2)^n - (X^n+2) ↔
    ∀ (p : ℕ) (_hp : p ∈ n.primeFactors) [_fp : Fact p.Prime],
      (tau p r : ℤ) ∣ ((n : ℤ) - (p : ℤ)^n.primeFactors.card) / period p r := by
  rw [roots_criterion h.full.1 h.prime.pos h.coprime_factor]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_ofNat,
    map_X, eval_sub, eval_add, eval_X, eval_pow, eval_ofNat, sub_eq_zero]
  exact forall_congr' (fun p => forall_congr' (fun hp =>
    forall_congr' (fun _ => h.extra_local p hp (h.lifted p hp))))

/-- A sufficient condition comparing with the first Frobenius power. -/
theorem extra_of_modEq
    (he : ∀ (p : ℕ) (_hp : p ∈ n.primeFactors) [_fp : Fact p.Prime],
      n ≡ p [MOD period p r * tau p r]) :
    ((X : (ZMod n)[X])^r - 1) ∣ (X+2)^n - (X^n+2) := by
  apply (roots_criterion h.full.1 h.prime.pos h.coprime_factor _).mpr
  intro p hp fp
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_ofNat,
    map_X, eval_sub, eval_add, eval_X, eval_pow, eval_ofNat, sub_eq_zero]
  have hd : n ≡ p^1 [MOD period p r] := by simpa using (he p hp).of_mul_right _
  apply (h.extra_local p hp hd).mpr
  rw [pow_one, Int.dvd_div_iff_mul_dvd (by simpa using Nat.modEq_iff_dvd.mp hd.symm),
    ← Nat.cast_mul]
  exact Nat.modEq_iff_dvd.mp (he p hp).symm

/-- The stronger quartic hypothesis implies the sufficient condition. -/
theorem extra_of_quartic (he : ∀ p ∈ n.primeFactors, p^4-1 ∣ n-p) :
    ((X : (ZMod n)[X])^r - 1) ∣ (X+2)^n - (X^n+2) := by
  apply h.extra_of_modEq
  intro p hp fp
  have hle := Nat.le_of_dvd (by have := h.full.2.1; omega : 0 < n)
    (Nat.dvd_of_mem_primeFactors hp)
  apply ((Nat.modEq_iff_dvd' hle).mpr (he p hp)).symm.of_dvd
  have hd : 2*r * tau p r ∣ p^2+1 :=
    (Nat.mul_dvd_mul_left (2*r) (h.tau_dvd p hp)).trans (dvd_of_eq (Nat.mul_div_cancel' (h.twice_dvd p hp)))
  have hf : p^4-1 = (p^2+1)*(p^2-1) := by
    rw [show p^4 = (p^2)^2 by ring]
    simpa using Nat.sq_sub_sq (p^2) 1
  rw [hf, period, mul_right_comm (2*r)]
  exact mul_dvd_mul hd (dvd_refl _)

end Residues
end AstraShunia
