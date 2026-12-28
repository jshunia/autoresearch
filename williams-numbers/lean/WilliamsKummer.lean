/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.

Includes algebraic Kummer tower degree, root discriminant, and prime splitting lemmas
adapted from V. Mele's Apache-2.0 licensed formalization on Prove2Me (2026),
generalized to arbitrary parameters `(X, Q, R, L₁)` for Section 6 (Lemma 6.1) of the manuscript.
-/
import Mathlib
import WilliamsAnalyticInputs

/-!
# Section 6.1: Kummer tower degree, root discriminant, and split prime estimate (Lemma 6.1)

This module proves Lemma 6.1 of the manuscript:
for positive squarefree-numerator/denominator rationals `w : Fin R → ℚ` with pairwise
disjoint prime supports of size `≤ L₁` in `(2 Q, X]`, a prime `d ≤ Q`, and a subset
`S : Finset (Fin R)` with `|S| ≤ 2`:

1. `kummer_degree`: the splitting field `K_S = ℚ(ζ_d, {w_i^{1/d}}_{i ∈ S})` has exact
   degree `[K_S : ℚ] = (d - 1) d^|S|`.
2. `kummer_root_discriminant`: `log |Δ(K_S)| ≤ 10 * ((d - 1) d^|S|) * L₁ * log X`.
3. `kummer_splits_completely_iff`: for any prime `q ∈ (Q, 2 Q]`, `q` splits completely in
   `K_S` (`e = f = 1` for every prime ideal `P ∣ q`) if and only if `q ≡ 1 [MOD d]` and every
   `w_i` (`i ∈ S`) is a `d`-th power modulo `q`.
4. `lem_kummer_split_estimate` (**Lemma 6.1**, eq. (6.2)): assuming `HasPrimeIdealBound`,
   `|∑_{Q < q ≤ 2 Q} (log q) I_S(q) - Q / ((d - 1) d^|S|)| ≤ 33 C √Q L₁ (log X)²`.
-/

namespace Williams.Kummer

open Classical Polynomial NumberField Williams.Analytic
open scoped Classical Cyclotomic Pointwise

noncomputable section

/-- Prime support of a rational number `w = u / v`: primes dividing `|u|` or `v`. -/
def ratSupp (w : ℚ) : Finset ℕ :=
  w.num.natAbs.primeFactors ∪ w.den.primeFactors

/-- Reduction of a rational number `w = u / v` modulo `q` as `(u : ZMod q) * (v : ZMod q)⁻¹`. -/
def modLabel (q : ℕ) (w : ℚ) : ZMod q :=
  (w.num : ZMod q) * (w.den : ZMod q)⁻¹

/-- Condition `q ≡ 1 [MOD d]`. -/
def IsModCongOne (d q : ℕ) : Prop :=
  q % d = 1

/-- Condition `q ≡ 1 [MOD d]` and `w` is a `d`-th power in `ZMod q`. -/
def IsDthPowerMod (d q : ℕ) (w : ℚ) : Prop :=
  IsModCongOne d q ∧ ∃ x : ZMod q, x ^ d = modLabel q w

/-! ### Part 1: Rational `p`-adic valuation independence and Kummer tower degree -/

section Degree

private lemma support_nonempty {w : ℚ} (hpos : 0 < w) (hne : w ≠ 1) : (ratSupp w).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h' : w.num.natAbs.primeFactors ∪ w.den.primeFactors = ∅ := by simpa [ratSupp] using h
  have h1 : w.num.natAbs.primeFactors = ∅ := (Finset.union_eq_empty.mp h').1
  have h2 : w.den.primeFactors = ∅ := (Finset.union_eq_empty.mp h').2
  have hnum_pos : 0 < w.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt hpos))
  have hnum : w.num.natAbs = 1 := by
    have := Nat.primeFactors_eq_empty.mp h1; omega
  have hden : w.den = 1 := by
    have hden_pos := w.den_pos
    have := Nat.primeFactors_eq_empty.mp h2; omega
  have hnum_int : w.num = 1 := by
    have hposnum : 0 ≤ w.num := (Rat.num_pos.mpr hpos).le
    have hcast : (w.num.natAbs : ℤ) = w.num := Int.natAbs_of_nonneg hposnum
    rw [hnum] at hcast
    exact hcast.symm
  have hw : w = (1 : ℚ) := by
    have hq := Rat.num_div_den w
    rw [hnum_int, hden] at hq
    simpa using hq.symm
  exact hne hw

private lemma padicValRat_eq_one_of_mem_num {p : ℕ} {w : ℚ} (hp : p.Prime)
    (hsq : Squarefree w.num.natAbs) (hmem : p ∈ w.num.natAbs.primeFactors) :
    padicValRat p w = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ w.num.natAbs := Nat.dvd_of_mem_primeFactors hmem
  have hden_not : ¬ p ∣ w.den := by
    intro hd
    have hg : p ∣ Nat.gcd w.num.natAbs w.den := Nat.dvd_gcd hp_dvd hd
    rw [w.reduced.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hnum_val : padicValNat p w.num.natAbs = 1 := by
    have hf := Nat.factorization_eq_one_of_squarefree hsq hp hp_dvd
    rwa [Nat.factorization_def _ hp] at hf
  have hden_val : padicValNat p w.den = 0 := padicValNat.eq_zero_of_not_dvd hden_not
  unfold padicValRat padicValInt
  rw [hnum_val, hden_val]
  simp

private lemma padicValRat_eq_neg_one_of_mem_den {p : ℕ} {w : ℚ} (hp : p.Prime)
    (hsq : Squarefree w.den) (hmem : p ∈ w.den.primeFactors) :
    padicValRat p w = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ w.den := Nat.dvd_of_mem_primeFactors hmem
  have hnum_not : ¬ p ∣ w.num.natAbs := by
    intro hn
    have hg : p ∣ Nat.gcd w.num.natAbs w.den := Nat.dvd_gcd hn hp_dvd
    rw [w.reduced.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hden_val : padicValNat p w.den = 1 := by
    have hf := Nat.factorization_eq_one_of_squarefree hsq hp hp_dvd
    rwa [Nat.factorization_def _ hp] at hf
  have hnum_val : padicValNat p w.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hnum_not
  unfold padicValRat padicValInt
  rw [hnum_val, hden_val]
  simp

private lemma padicValRat_eq_zero_of_not_mem_support {p : ℕ} {w : ℚ} (hw : w ≠ 0) (hp : p.Prime)
    (h : p ∉ ratSupp w) : padicValRat p w = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h' : p ∉ w.num.natAbs.primeFactors ∪ w.den.primeFactors := by simpa [ratSupp] using h
  rw [Finset.mem_union, not_or] at h'
  have hnum_ne : w.num.natAbs ≠ 0 := by
    intro hz; exact hw (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
  have hden_ne : w.den ≠ 0 := w.den_pos.ne'
  have hnum_not : ¬ p ∣ w.num.natAbs := fun hd => h'.1 (Nat.mem_primeFactors.mpr ⟨hp, hd, hnum_ne⟩)
  have hden_not : ¬ p ∣ w.den := fun hd => h'.2 (Nat.mem_primeFactors.mpr ⟨hp, hd, hden_ne⟩)
  unfold padicValRat padicValInt
  rw [padicValNat.eq_zero_of_not_dvd hnum_not, padicValNat.eq_zero_of_not_dvd hden_not]
  simp

private lemma padicValRat_prod {p : ℕ} {ι : Type*} {s : Finset ι} {f : ι → ℚ} (hp : p.Prime)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (by simp)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (by simp [hi])
    have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [padicValRat.mul hfa hprod, ih hfs]

private lemma padicValRat_prod_pow {p : ℕ} {ι : Type*} {s : Finset ι} {f : ι → ℚ} {a : ι → ℕ}
    (hp : p.Prime) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, (f i) ^ (a i)) =
      ∑ i ∈ s, (a i : ℤ) * padicValRat p (f i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [padicValRat_prod hp (fun i hi => pow_ne_zero _ (hf i hi))]
  exact Finset.sum_congr rfl fun i _ => by rw [padicValRat.pow]

private lemma rational_prod_not_pow {R : ℕ} {S : Finset (Fin R)} {w : Fin R → ℚ}
    (hpos : ∀ i, 0 < w i) (hne : ∀ i, w i ≠ 1)
    (hsq : ∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den)
    (hdisj : ∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j)))
    {d : ℕ} (_hd : d.Prime) {a : Fin R → ℕ}
    (ha_lt : ∀ i, a i < d) (i0 : Fin R) (hi0S : i0 ∈ S) (hai0 : a i0 ≠ 0) :
    ¬ ∃ c : ℚ, (∏ i ∈ S, (w i) ^ (a i)) = c ^ d := by
  intro ⟨c, hc⟩
  obtain ⟨p, hp⟩ := support_nonempty (hpos i0) (hne i0)
  haveI : Fact p.Prime := by
    rcases Finset.mem_union.mp hp with hnum | hden
    · exact ⟨(Nat.mem_primeFactors.mp hnum).1⟩
    · exact ⟨(Nat.mem_primeFactors.mp hden).1⟩
  have hp_prime : p.Prime := Fact.out
  have hw_ne : ∀ i, w i ≠ 0 := fun i => ne_of_gt (hpos i)
  have hval_prod : padicValRat p (∏ i ∈ S, (w i) ^ (a i)) =
      (a i0 : ℤ) * padicValRat p (w i0) := by
    rw [padicValRat_prod_pow hp_prime (fun i _ => hw_ne i)]
    rw [Finset.sum_eq_single i0]
    · intro i _ hneq
      have hnot : p ∉ ratSupp (w i) := fun hpi =>
        (Finset.disjoint_left.mp (hdisj i i0 hneq)) hpi hp
      rw [padicValRat_eq_zero_of_not_mem_support (hw_ne i) hp_prime hnot, mul_zero]
    · intro hnotin; exact absurd hi0S hnotin
  have hval_sign : padicValRat p (w i0) = 1 ∨ padicValRat p (w i0) = -1 := by
    rcases Finset.mem_union.mp hp with hnum | hden
    · exact Or.inl (padicValRat_eq_one_of_mem_num hp_prime (hsq i0).1 hnum)
    · exact Or.inr (padicValRat_eq_neg_one_of_mem_den hp_prime (hsq i0).2 hden)
  have hval_c : padicValRat p (∏ i ∈ S, (w i) ^ (a i)) = padicValRat p (c ^ d) := by rw [hc]
  rw [padicValRat.pow, hval_prod] at hval_c
  have hlt : a i0 < d := ha_lt i0
  have hposa : 0 < a i0 := Nat.pos_of_ne_zero hai0
  rcases hval_sign with hs | hs <;> rw [hs] at hval_c
  · have hdvd : d ∣ a i0 :=
      Int.natCast_dvd_natCast.mp ⟨padicValRat p c, by linarith⟩
    have := Nat.le_of_dvd hposa hdvd; omega
  · have hdvd : d ∣ a i0 :=
      Int.natCast_dvd_natCast.mp ⟨-padicValRat p c, by linarith⟩
    have := Nat.le_of_dvd hposa hdvd; omega

private lemma exists_rational_pow_of_field_pow {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : d.Prime) (hdeg : Module.finrank ℚ K = d - 1)
    {P : ℚ} (hP : P ≠ 0)
    (h : ∃ γ : K, γ ^ d = algebraMap ℚ K P) :
    ∃ c : ℚ, c ^ d = P := by
  obtain ⟨γ, hγ⟩ := h
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd.ne_zero] at hγ
    exact hP ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp hγ.symm)
  have hnorm : (Algebra.norm ℚ γ) ^ d = P ^ (d - 1) := by
    rw [← map_pow, hγ, Algebra.norm_algebraMap, hdeg]
  refine ⟨P / Algebra.norm ℚ γ, ?_⟩
  rw [div_pow, hnorm]
  have hd1 : 1 ≤ d := hd.one_lt.le
  have hpow : P ^ d = P ^ (d - 1) * P := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow]
  field_simp [hP]

private lemma rational_not_pow {d : ℕ} (hd : d.Prime) {a : ℚ} (hpos : 0 < a) (hne : a ≠ 1)
    (hsq : Squarefree a.num.natAbs ∧ Squarefree a.den) :
    ¬ ∃ c : ℚ, c ^ d = a := by
  have hnot := rational_prod_not_pow (R := 1) (S := {0}) (w := fun _ => a)
    (fun _ => hpos) (fun _ => hne) (fun _ => hsq)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hd (a := fun _ => 1)
    (fun _ => hd.one_lt) (0 : Fin 1) (by simp) (by simp)
  rintro ⟨c, hc⟩
  apply hnot
  exact ⟨c, by simpa using hc.symm⟩

private lemma not_pow_in_F0 {F0 : Type*} [Field F0] [NumberField F0]
    {d : ℕ} (hd : d.Prime) (hdegF0 : Module.finrank ℚ F0 = d - 1)
    {a : ℚ} (hpos : 0 < a) (hne : a ≠ 1)
    (hsq : Squarefree a.num.natAbs ∧ Squarefree a.den) :
    ∀ γ : F0, γ ^ d ≠ algebraMap ℚ F0 a := by
  intro γ hγ
  obtain ⟨c, hc⟩ := exists_rational_pow_of_field_pow (K := F0) hd hdegF0
    (P := a) (ne_of_gt hpos) ⟨γ, hγ⟩
  exact rational_not_pow hd hpos hne hsq ⟨c, hc⟩

private lemma degree_adjoin_single
    {K : Type} [Field K] [NumberField K]
    (F0 : IntermediateField ℚ K)
    {d : ℕ} (hd : d.Prime)
    {a : ℚ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hsq : Squarefree a.num.natAbs ∧ Squarefree a.den)
    (hdegF0 : Module.finrank ℚ F0 = d - 1)
    {β : K} (hβ : β ^ d = algebraMap ℚ K a) :
    Module.finrank F0 (IntermediateField.adjoin F0 ({β} : Set K)) = d := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  let aF : F0 := algebraMap ℚ F0 a
  have haF_notpow : ∀ γ : F0, γ ^ d ≠ aF := by
    simpa [aF] using not_pow_in_F0 (F0 := F0) hd hdegF0 ha_pos ha_ne hsq
  have hirr : Irreducible (Polynomial.X ^ d - Polynomial.C aF) :=
    X_pow_sub_C_irreducible_of_prime hd haF_notpow
  have hroot : Polynomial.aeval β (Polynomial.X ^ d - Polynomial.C aF) = 0 := by
    have hcast : algebraMap F0 K aF = algebraMap ℚ K a := by simp [aF]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hcast, hβ, sub_self]
  have hmin : minpoly F0 β = Polynomial.X ^ d - Polynomial.C aF :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot
      (Polynomial.monic_X_pow_sub_C aF hd.ne_zero)).symm
  have hint : IsIntegral F0 β := IsIntegral.of_finite F0 β
  have hfin := IntermediateField.adjoin.finrank (K := F0) (L := K) (x := β) hint
  rw [hmin, Polynomial.natDegree_X_pow_sub_C] at hfin
  exact hfin

private lemma isSplittingField_adjoin_single
    {K : Type} [Field K] [NumberField K]
    (F0 : IntermediateField ℚ K)
    {d : ℕ} (hd : d.Prime)
    (ζF0 : F0) (hζF0 : IsPrimitiveRoot ζF0 d)
    (aF : F0)
    {β : K} (hβ : β ^ d = algebraMap F0 K aF)
    (hfin : Module.finrank F0 (IntermediateField.adjoin F0 ({β} : Set K)) = d) :
    Polynomial.IsSplittingField F0 (IntermediateField.adjoin F0 ({β} : Set K))
      (Polynomial.X ^ d - Polynomial.C aF) := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  let F1 : IntermediateField F0 K := IntermediateField.adjoin F0 ({β} : Set K)
  have hfinF1 : Module.finrank F0 F1 = d := by simpa [F1] using hfin
  let β1 : F1 := ⟨β, IntermediateField.subset_adjoin F0 ({β} : Set K) (by simp)⟩
  have hβ1 : β1 ^ d = algebraMap F0 F1 aF := by
    ext; change β ^ d = algebraMap F0 K aF; exact hβ
  have htop1 : IntermediateField.adjoin F0 ({β1} : Set F1) = ⊤ := by
    refine (IntermediateField.lift_inj (F := F1)
      (IntermediateField.adjoin F0 ({β1} : Set F1)) (⊤ : IntermediateField F0 F1)).mp ?_
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  have hK : (primitiveRoots (Module.finrank F0 F1) F0).Nonempty := by
    rw [hfinF1]
    exact ⟨ζF0, (mem_primitiveRoots hd.pos).mpr hζF0⟩
  have hαfin : β1 ^ Module.finrank F0 F1 = algebraMap F0 F1 aF := by
    rw [hfinF1]; exact hβ1
  have hsplit := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top
    (K := F0) (L := F1) (a := aF) (α := β1) hK hαfin htop1
  simpa [hfinF1] using hsplit

private lemma finrank_adjoin_root_of_not_pow
    {E K : Type*} [Field E] [Field K] [Algebra E K]
    {d : ℕ} (hd : d.Prime) {aE : E}
    (haE : ∀ γ : E, γ ^ d ≠ aE) {β : K}
    (hβ : β ^ d = algebraMap E K aE) :
    Module.finrank E (IntermediateField.adjoin E ({β} : Set K)) = d := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  have hirr : Irreducible (Polynomial.X ^ d - Polynomial.C aE) :=
    X_pow_sub_C_irreducible_of_prime hd haE
  have hroot : Polynomial.aeval β (Polynomial.X ^ d - Polynomial.C aE) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hβ, sub_self]
  have hmin : minpoly E β = Polynomial.X ^ d - Polynomial.C aE :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot
      (Polynomial.monic_X_pow_sub_C aE hd.ne_zero)).symm
  have hint : IsIntegral E β := ⟨Polynomial.X ^ d - Polynomial.C aE,
    Polynomial.monic_X_pow_sub_C aE hd.ne_zero, by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, hβ, sub_self]⟩
  have hfin := IntermediateField.adjoin.finrank (K := E) (L := K) (x := β) hint
  rw [hmin, Polynomial.natDegree_X_pow_sub_C] at hfin
  exact hfin

private lemma pow_relation_in_cyclic_kummer
    {F0 F1 : Type} [Field F0] [Field F1] [Algebra F0 F1]
    [FiniteDimensional F0 F1]
    {d : ℕ} (hd : d.Prime)
    (ζF0 : F0) (hζF0 : IsPrimitiveRoot ζF0 d)
    (aF : F0) (haF : aF ≠ 0)
    (β : F1) (hβ : β ^ d = algebraMap F0 F1 aF)
    (hirr : Irreducible (Polynomial.X ^ d - Polynomial.C aF))
    (hsplit : Polynomial.IsSplittingField F0 F1 (Polynomial.X ^ d - Polynomial.C aF))
    (bF : F0) (hbF : bF ≠ 0) (γ : F1)
    (hγ : γ ^ d = algebraMap F0 F1 bF) :
    ∃ e : ℕ, e < d ∧ ∃ δ : F0, bF = δ ^ d * aF ^ e := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  haveI : Polynomial.IsSplittingField F0 F1 (Polynomial.X ^ d - Polynomial.C aF) := hsplit
  let ζF1 : F1 := algebraMap F0 F1 ζF0
  have hζF1 : IsPrimitiveRoot ζF1 d :=
    hζF0.map_of_injective (algebraMap F0 F1).injective
  let e : Gal(F1/F0) ≃* Multiplicative (ZMod d) :=
    autEquivZmod (n := d) (a := aF) hirr F1 (ζ := ζF0) hζF0
  let σ : F1 ≃ₐ[F0] F1 := e.symm (Multiplicative.ofAdd (1 : ZMod d))
  have hσ : σ β = ζF1 * β := by
    have h := autEquivZmod_symm_apply_natCast (n := d) (a := aF) hirr F1 hβ
      (ζ := ζF0) hζF0 1
    simpa [σ, e, ζF1, pow_one, Algebra.smul_def] using h
  have hβint : IsIntegral F0 β := ⟨Polynomial.X ^ d - Polynomial.C aF,
    Polynomial.monic_X_pow_sub_C aF hd.ne_zero, by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, hβ, sub_self]⟩
  have hprim : (primitiveRoots d F0).Nonempty :=
    ⟨ζF0, (mem_primitiveRoots hd.pos).mpr hζF0⟩
  have hαtop : IntermediateField.adjoin F0 ({β} : Set F1) = ⊤ :=
    IntermediateField.adjoin_root_eq_top_of_isSplittingField hprim hirr hβ
  let pb0 : PowerBasis F0 (IntermediateField.adjoin F0 ({β} : Set F1)) :=
    IntermediateField.adjoin.powerBasis (K := F0) (L := F1) (x := β) hβint
  let eTop : (IntermediateField.adjoin F0 ({β} : Set F1)) ≃ₐ[F0] F1 :=
    (IntermediateField.equivOfEq hαtop).trans (IntermediateField.topEquiv (F := F0) (E := F1))
  let pb : PowerBasis F0 F1 := pb0.map eTop
  have hmin : minpoly F0 β = Polynomial.X ^ d - Polynomial.C aF := by
    have hroot : Polynomial.aeval β (Polynomial.X ^ d - Polynomial.C aF) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hβ, sub_self]
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot
      (Polynomial.monic_X_pow_sub_C aF hd.ne_zero)).symm
  have hpb_dim : pb.dim = d := by
    change (minpoly F0 β).natDegree = d
    rw [hmin, Polynomial.natDegree_X_pow_sub_C]
  have hgen_eq : pb.gen = β := rfl
  have hσ_basis (i : Fin pb.dim) : σ (pb.basis i) = ζF1 ^ (i : ℕ) * pb.basis i := by
    rw [pb.basis_eq_pow, map_pow, hgen_eq, hσ, mul_pow]
  have hmap_smul (c : F0) (v : F1) : σ (c • v) = c • σ v := by
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  have fixed_le : ∀ δ : F1, σ δ = δ → ∃ c : F0, algebraMap F0 F1 c = δ := by
    intro δ hδ
    let c : Fin pb.dim → F0 := fun i => pb.basis.repr δ i
    have hδsum : ∑ i, c i • pb.basis i = δ := by simpa [c] using pb.basis.sum_repr δ
    have hσδ : σ δ = ∑ i, (c i * ζF0 ^ (i : ℕ)) • pb.basis i := by
      calc σ δ = σ (∑ i, c i • pb.basis i) := by rw [hδsum]
        _ = ∑ i, σ (c i • pb.basis i) := map_sum σ _ _
        _ = ∑ i, c i • σ (pb.basis i) := Finset.sum_congr rfl fun i _ => hmap_smul (c i) (pb.basis i)
        _ = ∑ i, c i • (ζF1 ^ (i : ℕ) * pb.basis i) := Finset.sum_congr rfl fun i _ => by rw [hσ_basis i]
        _ = ∑ i, (c i * ζF0 ^ (i : ℕ)) • pb.basis i := Finset.sum_congr rfl fun i _ => by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, mul_assoc]
    have hsum_eq : ∑ i, (c i * ζF0 ^ (i : ℕ)) • pb.basis i = ∑ i, c i • pb.basis i := by
      rw [← hσδ, hδ, hδsum]
    have hlin : ∑ i, (c i * ζF0 ^ (i : ℕ) - c i) • pb.basis i = 0 := by
      have hterm : ∀ i ∈ Finset.univ,
          (c i * ζF0 ^ (i : ℕ) - c i) • pb.basis i =
            (c i * ζF0 ^ (i : ℕ)) • pb.basis i - c i • pb.basis i := fun i _ => sub_smul _ _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hsum_eq
    have hcoeff : ∀ i, c i * ζF0 ^ (i : ℕ) - c i = 0 := fun i =>
      Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
        (fun j => c j * ζF0 ^ (j : ℕ) - c j) hlin i
    have hzero : ∀ i : Fin pb.dim, (i : ℕ) ≠ 0 → c i = 0 := by
      intro i hi
      have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi
      have hlt : (i : ℕ) < d := by have := i.isLt; omega
      have hzi : ζF0 ^ (i : ℕ) ≠ 1 := fun h1 =>
        (Nat.not_dvd_of_pos_of_lt hpos hlt) ((hζF0.pow_eq_one_iff_dvd (i : ℕ)).mp h1)
      have hfactor : c i * (ζF0 ^ (i : ℕ) - 1) = 0 := by linear_combination hcoeff i
      exact (mul_eq_zero.mp hfactor).resolve_right (sub_ne_zero.mpr hzi)
    have hpgpos : 0 < pb.dim := by have := hd.pos; omega
    let i0 : Fin pb.dim := ⟨0, hpgpos⟩
    refine ⟨c i0, ?_⟩
    have hbasis0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
    calc algebraMap F0 F1 (c i0) = c i0 • pb.basis i0 := by rw [hbasis0, Algebra.smul_def, mul_one]
      _ = ∑ i, c i • pb.basis i := by
          rw [Finset.sum_eq_single i0]
          · intro j _ hne
            have hj0 : (j : ℕ) ≠ 0 := fun hj' => hne (Fin.ext (by simpa [i0] using hj'))
            simp [hzero j hj0]
          · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      _ = δ := hδsum
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, zero_pow hd.ne_zero] at hγ
    exact hbF ((map_eq_zero_iff _ (algebraMap F0 F1).injective).mp hγ.symm)
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, zero_pow hd.ne_zero] at hβ
    exact haF ((map_eq_zero_iff _ (algebraMap F0 F1).injective).mp hβ.symm)
  have hσγd : (σ γ) ^ d = γ ^ d := by
    rw [← map_pow, hγ]; exact AlgEquiv.commutes σ bF
  have hζF1_ne : ζF1 ≠ 0 := by
    intro h0; have h := hζF1.pow_eq_one; rw [h0, zero_pow hd.ne_zero] at h; exact zero_ne_one h
  have hratio_pow : (σ γ / γ) ^ d = 1 := by
    rw [div_pow, hσγd, div_self (pow_ne_zero d hγ_ne)]
  obtain ⟨a, ha_lt, ha_eq⟩ := hζF1.eq_pow_of_pow_eq_one hratio_pow
  have hσγ : σ γ = ζF1 ^ a * γ := by
    rw [ha_eq]; exact (div_mul_cancel₀ (σ γ) hγ_ne).symm
  have hβa_ne : β ^ a ≠ 0 := pow_ne_zero a hβ_ne
  have hσβa : σ (β ^ a) = ζF1 ^ a * β ^ a := by rw [map_pow, hσ, mul_pow]
  have hσδ : σ (γ / β ^ a) = γ / β ^ a := by
    rw [map_div₀, hσγ, hσβa]; field_simp [pow_ne_zero a hζF1_ne, hβa_ne]
  obtain ⟨c, hc⟩ := fixed_le (γ / β ^ a) hσδ
  have hγ_eq : γ = algebraMap F0 F1 c * β ^ a := by
    rw [hc]; exact (div_mul_cancel₀ γ hβa_ne).symm
  refine ⟨a, ha_lt, c, ?_⟩
  apply (algebraMap F0 F1).injective
  rw [map_mul, map_pow, map_pow]
  calc algebraMap F0 F1 bF = γ ^ d := hγ.symm
    _ = (algebraMap F0 F1 c * β ^ a) ^ d := by rw [hγ_eq]
    _ = (algebraMap F0 F1 c) ^ d * (β ^ a) ^ d := mul_pow _ _ _
    _ = (algebraMap F0 F1 c) ^ d * β ^ (a * d) := by rw [pow_mul]
    _ = (algebraMap F0 F1 c) ^ d * β ^ (d * a) := by rw [mul_comm a d]
    _ = (algebraMap F0 F1 c) ^ d * (β ^ d) ^ a := by rw [pow_mul]
    _ = (algebraMap F0 F1 c) ^ d * (algebraMap F0 F1 aF) ^ a := by rw [hβ]

private lemma exists_root_of_factor
    {K : Type} [Field K] [NumberField K]
    {d R : ℕ} (hd : d.Prime) {S : Finset (Fin R)} {w : Fin R → ℚ}
    (hsplit : Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))))
    {i : Fin R} (hi : i ∈ S) :
    ∃ β : K, β ^ d = algebraMap ℚ K (w i) := by
  have hfac_ne : (Polynomial.X ^ d - Polynomial.C (1 : ℚ)) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ℚ) hd.ne_zero).ne_zero
  have hprod_ne : (∏ j ∈ S, (Polynomial.X ^ d - Polynomial.C (w j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (Polynomial.monic_X_pow_sub_C (w j) hd.ne_zero).ne_zero
  have hfac_map_ne : (Polynomial.X ^ d - Polynomial.C (1 : ℚ)).map (algebraMap ℚ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hfac_ne
  have hprod_map_ne : (∏ j ∈ S, (Polynomial.X ^ d - Polynomial.C (w j))).map (algebraMap ℚ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hprod_ne
  have hf_all : (((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ j ∈ S, (Polynomial.X ^ d - Polynomial.C (w j))).map (algebraMap ℚ K)) ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero hfac_map_ne hprod_map_ne
  have hprod_dvd : (∏ j ∈ S, (Polynomial.X ^ d - Polynomial.C (w j))).map (algebraMap ℚ K) ∣
      (((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ j ∈ S, (Polynomial.X ^ d - Polynomial.C (w j))).map (algebraMap ℚ K)) := by
    rw [Polynomial.map_mul]
    exact ⟨(Polynomial.X ^ d - Polynomial.C (1 : ℚ)).map (algebraMap ℚ K), by rw [mul_comm]⟩
  have hprod_splits := hsplit.splits.of_dvd hf_all hprod_dvd
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => Polynomial.X ^ d - Polynomial.C (w j)) hi
  have hfac_dvd : (Polynomial.X ^ d - Polynomial.C (w i)).map (algebraMap ℚ K) ∣
      (∏ j ∈ S, (Polynomial.X ^ d - Polynomial.C (w j))).map (algebraMap ℚ K) :=
    ⟨q.map (algebraMap ℚ K), by rw [← Polynomial.map_mul, hq]⟩
  have hsplit_i := hprod_splits.of_dvd hprod_map_ne hfac_dvd
  have hdeg : ((Polynomial.X ^ d - Polynomial.C (w i)).map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hd.pos]; simp [hd.ne_zero]
  obtain ⟨β, hβeval⟩ := hsplit_i.exists_eval_eq_zero hdeg
  refine ⟨β, ?_⟩
  simp only [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at hβeval
  exact sub_eq_zero.mp hβeval

private lemma intermediateField_eq_top_of_splits
    {K : Type} [Field K] [NumberField K]
    {d R : ℕ} (hd : d.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ d)
    {S : Finset (Fin R)} {w : Fin R → ℚ} {β : Fin R → K}
    (hwpos : ∀ i, 0 < w i)
    (hβ : ∀ i ∈ S, β i ^ d = algebraMap ℚ K (w i))
    (hsplit : Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))))
    (F : IntermediateField ℚ K) (hζF : ζ ∈ F) (hβF : ∀ i ∈ S, β i ∈ F) :
    F = ⊤ := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  let fac : ℚ[X] := Polynomial.X ^ d - Polynomial.C (1 : ℚ)
  let P : ℚ[X] := ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))
  let f : ℚ[X] := fac * P
  have hroot_mem : ∀ x ∈ f.rootSet K, x ∈ F := by
    intro x hx
    have hx_eval : Polynomial.aeval x f = 0 := (Polynomial.mem_rootSet'.mp hx).2
    have hmul : Polynomial.aeval x fac * Polynomial.aeval x P = 0 := by
      simpa [f, map_mul] using hx_eval
    rcases mul_eq_zero.mp hmul with hfac0 | hP0
    · have hxpow : x ^ d = 1 := sub_eq_zero.mp (by simpa [fac] using hfac0)
      obtain ⟨k, _, hxk⟩ := hζ.eq_pow_of_pow_eq_one hxpow
      rw [← hxk]; exact F.toSubfield.pow_mem hζF k
    · have hP_eval : Polynomial.aeval x P = ∏ i ∈ S, (x ^ d - algebraMap ℚ K (w i)) := by
        simp [P, map_prod, map_sub, map_pow]
      rw [hP_eval] at hP0
      obtain ⟨i, hiS, hi0⟩ := Finset.prod_eq_zero_iff.mp hP0
      have hxpow : x ^ d = algebraMap ℚ K (w i) := sub_eq_zero.mp hi0
      have hwi_ne : algebraMap ℚ K (w i) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (ne_of_gt (hwpos i))
      have hβ_ne : β i ≠ 0 := by
        intro h0; have hβi := hβ i hiS; rw [h0, zero_pow hd.ne_zero] at hβi; exact hwi_ne hβi.symm
      have hratio_pow : (x / β i) ^ d = 1 := by
        rw [div_pow, hxpow, hβ i hiS]; exact div_self hwi_ne
      obtain ⟨k, _, hxk⟩ := hζ.eq_pow_of_pow_eq_one hratio_pow
      have hx_eq : x = ζ ^ k * β i := by rw [hxk]; exact (div_mul_cancel₀ x hβ_ne).symm
      rw [hx_eq]; exact F.mul_mem (F.toSubfield.pow_mem hζF k) (hβF i hiS)
  have hle : (⊤ : Subalgebra ℚ K) ≤ F.toSubalgebra := by
    rw [← hsplit.adjoin_rootSet]
    exact Algebra.adjoin_le_iff.mpr hroot_mem
  exact IntermediateField.toSubalgebra_injective (eq_top_iff.mpr (by simpa using hle))

private lemma exists_primitive_root_of_splitting
    {K : Type} [Field K] [NumberField K]
    {d R : ℕ} (hd : d.Prime) {S : Finset (Fin R)} {w : Fin R → ℚ}
    (hsplit : Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i)))) :
    ∃ ζ : K, IsPrimitiveRoot ζ d ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set K)) = d - 1 := by
  haveI : NeZero (d : ℚ) := ⟨by exact_mod_cast hd.ne_zero⟩
  haveI : NeZero d := ⟨hd.ne_zero⟩
  let Base := CyclotomicField d ℚ
  haveI : IsCyclotomicExtension {d} ℚ Base :=
    CyclotomicField.isCyclotomicExtension (n := d) (K := ℚ)
  haveI : Polynomial.IsSplittingField ℚ Base (Polynomial.X ^ d - Polynomial.C (1 : ℚ)) := by
    simpa using (IsCyclotomicExtension.isSplittingField_X_pow_sub_one (n := d) (K := ℚ) (L := Base))
  obtain ⟨ζ0, hζ0⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {d}) ℚ Base
    (Set.mem_singleton d) hd.ne_zero
  have hfac_ne : (Polynomial.X ^ d - Polynomial.C (1 : ℚ)) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ℚ) hd.ne_zero).ne_zero
  have hprod_ne : (∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (Polynomial.monic_X_pow_sub_C (w i) hd.ne_zero).ne_zero
  have hfac_map_ne : (Polynomial.X ^ d - Polynomial.C (1 : ℚ)).map (algebraMap ℚ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hfac_ne
  have hprod_map_ne : (∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))).map (algebraMap ℚ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hprod_ne
  have hdvd : (Polynomial.X ^ d - Polynomial.C (1 : ℚ)).map (algebraMap ℚ K) ∣
      (((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))).map (algebraMap ℚ K)) := by
    rw [Polynomial.map_mul]; exact dvd_mul_right _ _
  have hf_all : (((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))).map (algebraMap ℚ K)) ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero hfac_map_ne hprod_map_ne
  have hsplit1 : ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)).map (algebraMap ℚ K)).Splits :=
    hsplit.splits.of_dvd hf_all hdvd
  let emb : Base →ₐ[ℚ] K :=
    Polynomial.IsSplittingField.lift (K := ℚ) (L := Base) (F := K)
      (Polynomial.X ^ d - Polynomial.C (1 : ℚ)) hsplit1
  let ζ : K := emb ζ0
  have hζ : IsPrimitiveRoot ζ d := hζ0.map_of_injective emb.injective
  refine ⟨ζ, hζ, ?_⟩
  let F0 : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({ζ} : Set K)
  haveI : Algebra.IsIntegral ℚ K := inferInstance
  haveI : IsCyclotomicExtension {d} ℚ F0 :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ) (L := K)
  have hdeg : Module.finrank ℚ F0 = d.totient :=
    IsCyclotomicExtension.finrank F0 (cyclotomic.irreducible_rat hd.pos)
  rw [hdeg, Nat.totient_prime hd]

/-- **Kummer degree theorem**: for positive rationals `w : Fin R → ℚ` with squarefree
numerator/denominator and pairwise disjoint supports, prime `d`, and `|S| ≤ 2`, the
splitting field `K` of `(X^d - 1) ∏_{i ∈ S} (X^d - w_i)` has exact degree `(d - 1) d^|S|`. -/
theorem kummer_degree {R : ℕ} (w : Fin R → ℚ)
    (hwpos : ∀ i, 0 < w i ∧ w i ≠ 1)
    (hsq : ∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den)
    (hdisj : ∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j)))
    {d : ℕ} (hd : d.Prime) {S : Finset (Fin R)} (hS : S.card ≤ 2)
    (K : Type) [Field K] [NumberField K]
    (hsplit : Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i)))) :
    Module.finrank ℚ K = (d - 1) * d ^ S.card := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  obtain ⟨ζ, hζ, hdegF0raw⟩ := exists_primitive_root_of_splitting hd hsplit
  let F0 : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({ζ} : Set K)
  have hdegF0 : Module.finrank ℚ F0 = d - 1 := by simpa [F0] using hdegF0raw
  have hζF0mem : ζ ∈ F0 := IntermediateField.subset_adjoin ℚ ({ζ} : Set K) (by simp)
  let ζF0 : F0 := ⟨ζ, hζF0mem⟩
  have hζF0 : IsPrimitiveRoot ζF0 d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap F0 K) hζ (algebraMap F0 K).injective
  have hroot_exists : ∀ i : Fin R, i ∈ S → ∃ β : K, β ^ d = algebraMap ℚ K (w i) :=
    fun i hi => exists_root_of_factor hd hsplit hi
  let β : Fin R → K := fun i =>
    if hi : i ∈ S then Classical.choose (hroot_exists i hi) else 0
  have hβ : ∀ i ∈ S, β i ^ d = algebraMap ℚ K (w i) := fun i hi => by
    dsimp [β]; rw [dif_pos hi]; exact Classical.choose_spec (hroot_exists i hi)
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain rfl := Finset.card_eq_zero.mp h0
    have htopF0 : F0 = ⊤ :=
      intermediateField_eq_top_of_splits hd hζ (fun i => (hwpos i).1) hβ hsplit F0 hζF0mem
        (fun _ hi => by simp at hi)
    have hfinK : Module.finrank ℚ K = Module.finrank ℚ F0 :=
      (((IntermediateField.equivOfEq htopF0).trans (IntermediateField.topEquiv (F := ℚ) (E := K))).toLinearEquiv).finrank_eq.symm
    rw [hfinK, hdegF0]; simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    let F1 : IntermediateField F0 K := IntermediateField.adjoin F0 ({β i} : Set K)
    have hF0F1 : Module.finrank F0 F1 = d :=
      degree_adjoin_single F0 hd (hwpos i).1 (hwpos i).2 (hsq i) hdegF0 (hβ i (by simp))
    have htopF1 : IntermediateField.restrictScalars ℚ F1 = ⊤ := by
      refine intermediateField_eq_top_of_splits hd hζ (fun k => (hwpos k).1) hβ hsplit
        (IntermediateField.restrictScalars ℚ F1) ?_ ?_
      · rw [IntermediateField.mem_restrictScalars]; exact F1.algebraMap_mem ζF0
      · intro k hk
        rw [Finset.mem_singleton.mp hk, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F0 ({β i} : Set K) (by simp)
    have hfinK : Module.finrank ℚ K = Module.finrank ℚ F1 :=
      (((IntermediateField.equivOfEq htopF1).trans (IntermediateField.topEquiv (F := ℚ) (E := K))).toLinearEquiv).finrank_eq.symm
    have hF1rank : Module.finrank ℚ F1 = (d - 1) * d := by
      calc Module.finrank ℚ F1
          = Module.finrank ℚ F0 * Module.finrank F0 F1 := (Module.finrank_mul_finrank ℚ F0 F1).symm
        _ = (d - 1) * d := by rw [hdegF0, hF0F1]
    rw [hfinK, hF1rank]; simp
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    let F1 : IntermediateField F0 K := IntermediateField.adjoin F0 ({β i} : Set K)
    have hF0F1 : Module.finrank F0 F1 = d :=
      degree_adjoin_single F0 hd (hwpos i).1 (hwpos i).2 (hsq i) hdegF0 (hβ i (by simp))
    let aF : F0 := algebraMap ℚ F0 (w i)
    let bF : F0 := algebraMap ℚ F0 (w j)
    have haF_ne : aF ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ F0).injective).mpr (ne_of_gt (hwpos i).1)
    have hbF_ne : bF ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ F0).injective).mpr (ne_of_gt (hwpos j).1)
    have haF_notpow : ∀ γ : F0, γ ^ d ≠ aF := by
      simpa [aF] using not_pow_in_F0 (F0 := F0) hd hdegF0 (hwpos i).1 (hwpos i).2 (hsq i)
    have hirr_i : Irreducible (Polynomial.X ^ d - Polynomial.C aF) :=
      X_pow_sub_C_irreducible_of_prime hd haF_notpow
    have hsplit_F1 : Polynomial.IsSplittingField F0 F1 (Polynomial.X ^ d - Polynomial.C aF) :=
      isSplittingField_adjoin_single F0 hd ζF0 hζF0 aF (by simpa [aF] using hβ i (by simp)) hF0F1
    let βi1 : F1 := ⟨β i, IntermediateField.subset_adjoin F0 ({β i} : Set K) (by simp)⟩
    have hβi1 : βi1 ^ d = algebraMap F0 F1 aF := by
      ext; change β i ^ d = algebraMap F0 K aF; simpa [aF] using hβ i (by simp)
    have hnotpowF1 : ∀ γ : F1, γ ^ d ≠ algebraMap ℚ F1 (w j) := by
      intro γ hγd
      have hγ' : γ ^ d = algebraMap F0 F1 bF := by
        rw [hγd, IsScalarTower.algebraMap_apply ℚ F0 F1 (w j)]
      obtain ⟨e, he_lt, δ, hrel⟩ :=
        pow_relation_in_cyclic_kummer hd ζF0 hζF0 aF haF_ne βi1 hβi1 hirr_i hsplit_F1 bF hbF_ne γ hγ'
      let c : Fin R → ℕ := fun k =>
        if k = i then (if e = 0 then 0 else d - e) else if k = j then 1 else 0
      let P : ℚ := ∏ k ∈ ({i, j} : Finset (Fin R)), (w k) ^ c k
      have hc_lt : ∀ k, c k < d := fun k => by
        dsimp [c]; split_ifs with hki he0
        · exact hd.pos
        · have := hd.pos; omega
        · exact hd.one_lt
        · exact hd.pos
      have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ne_of_gt (hwpos k).1)
      have hnot := rational_prod_not_pow (S := {i, j}) (fun k => (hwpos k).1) (fun k => (hwpos k).2)
        hsq hdisj hd hc_lt j (by simp) (by dsimp [c]; rw [if_neg (Ne.symm hij)]; simp)
      have hrootF0 : ∃ γ : F0, γ ^ d = algebraMap ℚ F0 P := by
        by_cases he0 : e = 0
        · have hrel0 : bF = δ ^ d := by simpa [he0] using hrel
          refine ⟨δ, ?_⟩
          have hP0 : P = w j := by dsimp [P, c]; rw [Finset.prod_pair hij]; simp [he0, Ne.symm hij]
          rw [hP0]; exact hrel0.symm
        · have hP1 : P = (w i) ^ (d - e) * w j := by
            dsimp [P, c]; rw [Finset.prod_pair hij]; simp [he0, Ne.symm hij]
          refine ⟨δ * aF, ?_⟩
          rw [hP1]; simp only [map_mul, map_pow]
          change (δ * aF) ^ d = aF ^ (d - e) * bF
          rw [hrel, mul_pow]
          calc δ ^ d * aF ^ d = δ ^ d * (aF ^ e * aF ^ (d - e)) := by
                congr 1; rw [← pow_add, Nat.add_sub_of_le (le_of_lt he_lt)]
            _ = aF ^ (d - e) * (δ ^ d * aF ^ e) := by ac_rfl
      obtain ⟨q, hq⟩ := exists_rational_pow_of_field_pow (K := F0) hd hdegF0 hP_ne hrootF0
      exact hnot ⟨q, hq.symm⟩
    let F2 : IntermediateField F1 K := IntermediateField.adjoin F1 ({β j} : Set K)
    have hF1F2 : Module.finrank F1 F2 = d :=
      finrank_adjoin_root_of_not_pow hd hnotpowF1
        (by rw [← IsScalarTower.algebraMap_apply ℚ F1 K (w j)]; exact hβ j (by simp))
    haveI : Module.Free F0 F1 := Module.Free.of_divisionRing F0 F1
    haveI : Module.Free F1 F2 := Module.Free.of_divisionRing F1 F2
    have hF1rank : Module.finrank ℚ F1 = (d - 1) * d := by
      calc Module.finrank ℚ F1
          = Module.finrank ℚ F0 * Module.finrank F0 F1 := (Module.finrank_mul_finrank ℚ F0 F1).symm
        _ = (d - 1) * d := by rw [hdegF0, hF0F1]
    have hF2rank : Module.finrank ℚ F2 = (d - 1) * d ^ 2 := by
      calc Module.finrank ℚ F2
          = Module.finrank ℚ F1 * Module.finrank F1 F2 := (Module.finrank_mul_finrank ℚ F1 F2).symm
        _ = ((d - 1) * d) * d := by rw [hF1rank, hF1F2]
        _ = (d - 1) * d ^ 2 := by ring
    have hζF1mem : ζ ∈ F1 := by simpa using F1.algebraMap_mem ζF0
    have hβiF1 : β i ∈ F1 := IntermediateField.subset_adjoin F0 ({β i} : Set K) (by simp)
    have htopF2 : IntermediateField.restrictScalars ℚ F2 = ⊤ := by
      refine intermediateField_eq_top_of_splits hd hζ (fun k => (hwpos k).1) hβ hsplit
        (IntermediateField.restrictScalars ℚ F2) ?_ ?_
      · rw [IntermediateField.mem_restrictScalars]
        simpa using F2.algebraMap_mem (⟨ζ, hζF1mem⟩ : F1)
      · intro k hk
        rw [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · rw [IntermediateField.mem_restrictScalars]
          simpa using F2.algebraMap_mem (⟨β k, hβiF1⟩ : F1)
        · rw [IntermediateField.mem_restrictScalars]
          exact IntermediateField.subset_adjoin F1 ({β k} : Set K) (by simp)
    have hfinK : Module.finrank ℚ K = Module.finrank ℚ F2 :=
      (((IntermediateField.equivOfEq htopF2).trans (IntermediateField.topEquiv (F := ℚ) (E := K))).toLinearEquiv).finrank_eq.symm
    rw [hfinK, hF2rank, Finset.card_pair hij]

end Degree

/-! ### Part 2: Kummer root discriminant bound -/

section Discriminant

private lemma mem_different_of_gen {M L : Type} [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra M L]
    (x : 𝓞 L) (hx : Algebra.adjoin M {algebraMap (𝓞 L) L x} = ⊤)
    (d : ℕ) (hd : 0 < d) (c : ℤ) (hxc : x ^ d = (c : 𝓞 L)) :
    ((d : 𝓞 L) * x ^ (d - 1)) ∈ differentIdeal (𝓞 M) (𝓞 L) := by
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 M) M L x hx
  set f : (𝓞 M)[X] := X ^ d - C ((c : 𝓞 M)) with hf
  have hfx : aeval x f = 0 := by simp [hf, hxc]
  have hint : IsIntegral (𝓞 M) x :=
    ⟨f, monic_X_pow_sub_C _ hd.ne', by rw [← aeval_def]; exact hfx⟩
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint hfx
  have hder : aeval x (derivative f) = aeval x (derivative (minpoly (𝓞 M) x)) * aeval x h := by
    rw [hh, derivative_mul]; simp [minpoly.aeval]
  have hder2 : aeval x (derivative f) = (d : 𝓞 L) * x ^ (d - 1) := by
    simp [hf, derivative_X_pow]
  rw [← hder2, hder]
  exact Ideal.mul_mem_right _ _ hmem

private lemma mem_different_mul_sq {M L : Type} [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra M L]
    (γ γ' : 𝓞 L)
    (hγ : Algebra.adjoin M {algebraMap (𝓞 L) L γ} = ⊤)
    (hγ' : Algebra.adjoin M {algebraMap (𝓞 L) L γ'} = ⊤)
    (d : ℕ) (hd : 0 < d) (c c' x y m : ℤ) (h1 : γ ^ d = (c : 𝓞 L)) (h2 : γ' ^ d = (c' : 𝓞 L))
    (hB : x * c + y * c' = m) :
    ((d : 𝓞 L) * (m : 𝓞 L) ^ 2) ∈ differentIdeal (𝓞 M) (𝓞 L) := by
  have e1 := mem_different_of_gen (M := M) γ hγ d hd c h1
  have e2 := mem_different_of_gen (M := M) γ' hγ' d hd c' h2
  have hm : (m : 𝓞 L) = (x : 𝓞 L) * γ ^ d + (y : 𝓞 L) * γ' ^ d := by
    rw [h1, h2, ← hB]; push_cast; ring
  have t1 : (d : 𝓞 L) * γ ^ (2 * d) = ((d : 𝓞 L) * γ ^ (d - 1)) * γ ^ (d + 1) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have t2 : (d : 𝓞 L) * (γ ^ d * γ' ^ d) = ((d : 𝓞 L) * γ ^ (d - 1)) * (γ * γ' ^ d) := by
    have : γ ^ d = γ ^ (d - 1) * γ := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [this]; ring
  have t3 : (d : 𝓞 L) * γ' ^ (2 * d) = ((d : 𝓞 L) * γ' ^ (d - 1)) * γ' ^ (d + 1) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have key : (d : 𝓞 L) * (m : 𝓞 L) ^ 2 =
      (x : 𝓞 L) ^ 2 * ((d : 𝓞 L) * γ ^ (2 * d)) +
      2 * (x : 𝓞 L) * y * ((d : 𝓞 L) * (γ ^ d * γ' ^ d)) +
      (y : 𝓞 L) ^ 2 * ((d : 𝓞 L) * γ' ^ (2 * d)) := by
    rw [hm]; ring
  rw [key, t1, t2, t3]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ e1)
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ e1)
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ e2)

private lemma discr_step {M L : Type} [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra M L]
    (γ γ' : 𝓞 L)
    (hγ : Algebra.adjoin M {algebraMap (𝓞 L) L γ} = ⊤)
    (hγ' : Algebra.adjoin M {algebraMap (𝓞 L) L γ'} = ⊤)
    (d : ℕ) (hd : 0 < d) (c c' x y m : ℤ) (h1 : γ ^ d = (c : 𝓞 L)) (h2 : γ' ^ d = (c' : 𝓞 L))
    (hB : x * c + y * c' = m) (hm0 : m ≠ 0) :
    (discr L).natAbs ≤ (d * m.natAbs ^ 2) ^ (Module.finrank ℚ L) *
      (discr M).natAbs ^ (Module.finrank M L) := by
  have hmem := mem_different_mul_sq (M := M) γ γ' hγ hγ' d hd c c' x y m h1 h2 hB
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow M (𝓞 M) L (𝓞 L)]
  have hle : Ideal.span {((d : 𝓞 L) * (m : 𝓞 L) ^ 2)} ≤ differentIdeal (𝓞 M) (𝓞 L) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hnorm : Algebra.norm ℤ ((d : 𝓞 L) * (m : 𝓞 L) ^ 2) =
      ((d : ℤ) * m ^ 2) ^ (Module.finrank ℚ L) := by
    have : ((d : 𝓞 L) * (m : 𝓞 L) ^ 2) = algebraMap ℤ (𝓞 L) ((d : ℤ) * m ^ 2) := by simp
    rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
  rw [hnorm] at hdvd
  have hpos : 0 < (((d : ℤ) * m ^ 2) ^ (Module.finrank ℚ L)).natAbs :=
    Int.natAbs_pos.mpr (pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hm0)))
  have hle2 : Ideal.absNorm (differentIdeal (𝓞 M) (𝓞 L)) ≤ (d * m.natAbs ^ 2) ^ (Module.finrank ℚ L) := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using Nat.le_of_dvd hpos hdvd
  exact Nat.mul_le_mul_right _ hle2

private lemma discr_step_radical {M L : Type} [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra M L]
    (e u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v)
    (β : L) (hβ : β ^ (e + 2) = (u : L) / (v : L))
    (hgen : Algebra.adjoin M {β} = ⊤) :
    (discr L).natAbs ≤ ((e + 2) * (u * v) ^ 2) ^ (Module.finrank ℚ L) *
      (discr M).natAbs ^ (Module.finrank M L) := by
  have hvL : (v : L) ≠ 0 := by exact_mod_cast hv.ne'
  have huL : (u : L) ≠ 0 := by exact_mod_cast hu.ne'
  have hβ' : β ^ (e + 2) * (v : L) = (u : L) := by rw [hβ]; field_simp
  set c : ℤ := (u : ℤ) * (v : ℤ) ^ (e + 1) with hc
  set c' : ℤ := (u : ℤ) ^ (e + 1) * (v : ℤ) with hc'
  have hγ_pow : ((v : L) * β) ^ (e + 2) = (c : L) := by
    rw [mul_pow, hc]; push_cast; linear_combination ((v : L) ^ (e + 1)) * hβ'
  have hγ'_pow : ((v : L) * β ^ (e + 1)) ^ (e + 2) = (c' : L) := by
    have h1 : (β ^ (e + 1)) ^ (e + 2) = (β ^ (e + 2)) ^ (e + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : (β ^ (e + 2) * (v : L)) ^ (e + 1) = (u : L) ^ (e + 1) := by rw [hβ']
    rw [mul_pow, h1, hc']; push_cast
    calc (v : L) ^ (e + 2) * (β ^ (e + 2)) ^ (e + 1)
        = (v : L) * (β ^ (e + 2) * (v : L)) ^ (e + 1) := by ring
      _ = _ := by rw [h2]; ring
  have hcint : ∀ z : ℤ, IsIntegral ℤ (z : L) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := z))
  let γ : 𝓞 L := ⟨(v : L) * β, IsIntegral.of_pow (n := e + 2) (by omega) (hγ_pow ▸ hcint c)⟩
  let γ' : 𝓞 L := ⟨(v : L) * β ^ (e + 1), IsIntegral.of_pow (n := e + 2) (by omega) (hγ'_pow ▸ hcint c')⟩
  have hγc : γ ^ (e + 2) = (c : 𝓞 L) := by
    apply Subtype.ext; show ((v : L) * β) ^ (e + 2) = ((c : 𝓞 L) : L); rw [hγ_pow]; simp
  have hγc' : γ' ^ (e + 2) = (c' : 𝓞 L) := by
    apply Subtype.ext; show ((v : L) * β ^ (e + 1)) ^ (e + 2) = ((c' : 𝓞 L) : L); rw [hγ'_pow]; simp
  have hβmem : β ∈ Algebra.adjoin M {((v : L) * β)} := by
    have : β = ((v : M)⁻¹) • ((v : L) * β) := by rw [Algebra.smul_def]; simp [hvL]
    have key := Subalgebra.smul_mem (Algebra.adjoin M {((v : L) * β)})
      (Algebra.self_mem_adjoin_singleton M ((v : L) * β)) ((v : M)⁻¹)
    rwa [← this] at key
  have hg1 : Algebra.adjoin M {algebraMap (𝓞 L) L γ} = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hβmem
  have hβmem' : β ∈ Algebra.adjoin M {((v : L) * β ^ (e + 1))} := by
    have hpow : ((v : L) * β ^ (e + 1)) ^ (e + 1) = ((u : L) ^ e * (v : L)) * β := by
      have h1 : (β ^ (e + 1)) ^ (e + 1) = (β ^ (e + 2)) ^ e * β := by
        rw [← pow_mul, ← pow_mul, ← pow_succ]; congr 1; ring
      have h2 : (β ^ (e + 2) * (v : L)) ^ e = (u : L) ^ e := by rw [hβ']
      rw [mul_pow, h1]
      calc (v : L) ^ (e + 1) * ((β ^ (e + 2)) ^ e * β)
          = (v : L) * (β ^ (e + 2) * (v : L)) ^ e * β := by ring
        _ = _ := by rw [h2]; ring
    have : β = (((u : M) ^ e * (v : M))⁻¹) • ((v : L) * β ^ (e + 1)) ^ (e + 1) := by
      rw [hpow, Algebra.smul_def]
      have : algebraMap M L ((u : M) ^ e * (v : M)) = (u : L) ^ e * (v : L) := by simp
      rw [map_inv₀, this]
      have hne' : (u : L) ^ e * (v : L) ≠ 0 := mul_ne_zero (pow_ne_zero _ huL) hvL
      field_simp
    have key := Subalgebra.smul_mem (Algebra.adjoin M {((v : L) * β ^ (e + 1))})
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton M ((v : L) * β ^ (e + 1))) (e + 1))
      (((u : M) ^ e * (v : M))⁻¹)
    rwa [← this] at key
  have hg2 : Algebra.adjoin M {algebraMap (𝓞 L) L γ'} = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hβmem'
  obtain ⟨x, y, hxy⟩ : IsCoprime ((v : ℤ) ^ e) ((u : ℤ) ^ e) :=
    IsCoprime.pow (Nat.isCoprime_iff_coprime.mpr hcop.symm)
  have hB : x * c + y * c' = ((u * v : ℕ) : ℤ) := by
    rw [hc, hc']; push_cast
    have : (u : ℤ) * (v : ℤ) = (u : ℤ) * (v : ℤ) * (x * v ^ e + y * u ^ e) := by rw [hxy]; ring
    rw [this]; ring
  have hm0 : ((u * v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hu hv).ne'
  have := discr_step (M := M) γ γ' hg1 hg2 (e + 2) (by omega) c c' x y _ hγc hγc' hB hm0
  rwa [Int.natAbs_natCast] at this

private lemma discr_chain_base (d : ℕ) (hd : d.Prime) (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ d) (hgen : ∀ N : IntermediateField ℚ F, ζ ∈ N → N = ⊤) :
    Module.finrank ℚ F ≤ d - 1 ∧ (discr F).natAbs ≤ d ^ Module.finrank ℚ F := by
  haveI : NeZero d := ⟨hd.ne_zero⟩
  have hint : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  constructor
  · have h1 : Module.finrank ℚ F = Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) := by
      rw [hgen _ (IntermediateField.mem_adjoin_simple_self ℚ ζ)]
      exact (IntermediateField.finrank_top').symm
    rw [h1, IntermediateField.adjoin.finrank hint, ← cyclotomic_eq_minpoly_rat hζ hd.pos,
      natDegree_cyclotomic, Nat.totient_prime hd]
  · obtain ⟨e, he⟩ : ∃ e, d = e + 2 := ⟨d - 2, by have := hd.two_le; omega⟩
    have hgen' : Algebra.adjoin ℚ {ζ} = ⊤ := by
      have h := hgen (IntermediateField.adjoin ℚ {ζ}) (IntermediateField.mem_adjoin_simple_self ℚ ζ)
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic ζ), h]; rfl
    have := discr_step_radical (M := ℚ) (L := F) e 1 1 one_pos one_pos (Nat.coprime_one_left _) ζ
      (by rw [← he]; simpa using hζ.pow_eq_one) hgen'
    rw [NumberField.discr_rat] at this
    simpa [← he] using this

private lemma discr_chain (d : ℕ) (hd : d.Prime) {ι : Type} (u v : ι → ℕ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hcop : ∀ i, Nat.Coprime (u i) (v i)) (T : Finset ι) :
    ∀ (F : Type) [Field F] [NumberField F] (ζ : F) (β : ι → F),
      IsPrimitiveRoot ζ d → (∀ i ∈ T, β i ^ d = (u i : F) / (v i : F)) →
      (∀ N : IntermediateField ℚ F, ζ ∈ N → (∀ i ∈ T, β i ∈ N) → N = ⊤) →
      Module.finrank ℚ F ≤ (d - 1) * d ^ T.card ∧
      (discr F).natAbs ≤ (d * ∏ i ∈ T, (d * (u i * v i) ^ 2)) ^ Module.finrank ℚ F := by
  induction T using Finset.induction_on with
  | empty =>
    intro F _ _ ζ _ hζ _ hgen
    simpa using discr_chain_base d hd F ζ hζ (fun N h => hgen N h (by simp))
  | insert a T' ha ih =>
    intro F _ _ ζ β hζ hβ hgen
    let N : IntermediateField ℚ F := IntermediateField.adjoin ℚ (insert ζ (β '' (T' : Set ι)))
    have hζN : ζ ∈ N := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hβN : ∀ i ∈ T', β i ∈ N := fun i hi =>
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
    let ζN : N := ⟨ζ, hζN⟩
    let βN : ι → N := fun i => if h : i ∈ T' then ⟨β i, hβN i h⟩ else 0
    have hβNval : ∀ i ∈ T', algebraMap N F (βN i) = β i := fun i hi => by simp [βN, hi]
    have hζNp : IsPrimitiveRoot ζN d :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap N F) hζ (algebraMap N F).injective
    have hβNp : ∀ i ∈ T', βN i ^ d = (u i : N) / (v i : N) := fun i hi => by
      apply (algebraMap N F).injective
      rw [map_pow, map_div₀, hβNval i hi]
      simpa using hβ i (Finset.mem_insert_of_mem hi)
    have hgenN : ∀ N' : IntermediateField ℚ N, ζN ∈ N' → (∀ i ∈ T', βN i ∈ N') → N' = ⊤ := by
      intro N' h1 h2
      let N'' : IntermediateField ℚ F := N'.map N.val
      have hsub : N ≤ N'' := IntermediateField.adjoin_le_iff.mpr fun x hx => by
        rcases hx with rfl | ⟨i, hi, rfl⟩
        · exact ⟨ζN, h1, rfl⟩
        · exact ⟨βN i, h2 i hi, by simpa using hβNval i hi⟩
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨y, hy, hyx⟩ := hsub x.2
      rw [← Subtype.ext hyx]; exact hy
    obtain ⟨ihdeg, ihdisc⟩ := ih N ζN βN hζNp hβNp hgenN
    have haint : IsIntegral N (β a) := Algebra.IsIntegral.isIntegral _
    have htop : IntermediateField.adjoin N {β a} = ⊤ := by
      let E : IntermediateField ℚ F := (IntermediateField.adjoin N {β a}).restrictScalars ℚ
      have hE : E = ⊤ := hgen E (IntermediateField.algebraMap_mem _ ζN) fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact IntermediateField.mem_adjoin_simple_self N (β i)
        · have := IntermediateField.algebraMap_mem (IntermediateField.adjoin N {β a}) (βN i)
          rwa [hβNval i hi'] at this
      exact (IntermediateField.restrictScalars_eq_top_iff).mp hE
    have hadj : Algebra.adjoin N {β a} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic haint.isAlgebraic, htop]; rfl
    have hr : Module.finrank N F ≤ d := by
      have h1 : Module.finrank N F = Module.finrank N (IntermediateField.adjoin N {β a}) := by
        rw [htop]; exact IntermediateField.finrank_top'.symm
      rw [h1, IntermediateField.adjoin.finrank haint]
      let p : N[X] := X ^ d - C ((u a : N) / (v a : N))
      have hp0 : p ≠ 0 := (monic_X_pow_sub_C _ hd.ne_zero).ne_zero
      have hp : aeval (β a) p = 0 := by
        simp only [p, map_sub, map_pow, aeval_X, aeval_C, hβ a (Finset.mem_insert_self _ _)]; simp
      have h2 := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero N (β a) hp0 hp)
      rwa [natDegree_X_pow_sub_C] at h2
    obtain ⟨e, he⟩ : ∃ e, d = e + 2 := ⟨d - 2, by have := hd.two_le; omega⟩
    have hstep := discr_step_radical (M := N) (L := F) e (u a) (v a) (hu a) (hv a) (hcop a) (β a)
      (by rw [← he]; exact hβ a (Finset.mem_insert_self _ _)) hadj
    rw [← he] at hstep
    have hmul := Module.finrank_mul_finrank ℚ N F
    constructor
    · rw [Finset.card_insert_of_notMem ha, ← hmul]
      calc Module.finrank ℚ N * Module.finrank N F ≤ ((d - 1) * d ^ T'.card) * d := Nat.mul_le_mul ihdeg hr
        _ = (d - 1) * d ^ (T'.card + 1) := by ring
    · rw [Finset.prod_insert ha]
      set B := d * ∏ i ∈ T', (d * (u i * v i) ^ 2) with hB
      have h1 : (discr N).natAbs ^ Module.finrank N F ≤ B ^ Module.finrank ℚ F := by
        calc (discr N).natAbs ^ Module.finrank N F ≤ (B ^ Module.finrank ℚ N) ^ Module.finrank N F :=
              Nat.pow_le_pow_left ihdisc _
          _ = B ^ Module.finrank ℚ F := by rw [← pow_mul, hmul]
      calc (discr F).natAbs ≤ (d * (u a * v a) ^ 2) ^ Module.finrank ℚ F *
            (discr N).natAbs ^ Module.finrank N F := hstep
        _ ≤ (d * (u a * v a) ^ 2) ^ Module.finrank ℚ F * B ^ Module.finrank ℚ F :=
            Nat.mul_le_mul_left _ h1
        _ = (d * ((d * (u a * v a) ^ 2) * ∏ i ∈ T', (d * (u i * v i) ^ 2))) ^ Module.finrank ℚ F := by
            rw [← mul_pow, hB]; congr 1; ring

private lemma alg_eq_div (K : Type) [Field K] [CharZero K] (w : ℚ) (hw : 0 < w) :
    algebraMap ℚ K w = ((w.num.natAbs : ℕ) : K) / ((w.den : ℕ) : K) := by
  have h1 : algebraMap ℚ K w = (w : K) := eq_ratCast _ _
  rw [h1, Rat.cast_def]
  have hn : (0 : ℤ) ≤ w.num := (Rat.num_pos.mpr hw).le
  congr 1
  have : (w.num : ℤ) = (w.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hn).symm
  conv_lhs => rw [this]
  simp

/-- **Kummer root discriminant bound**: for `X ≥ 4`, `1 ≤ L₁`, `d ≤ X`, primes of `ratSupp (w i)`
bounded by `X` with `|ratSupp (w i)| ≤ L₁`, and `|S| ≤ 2`,
`log |Δ(K)| ≤ 10 * ((d - 1) * d^|S|) * L₁ * log X`. -/
theorem kummer_root_discriminant {R : ℕ} {X : ℝ} (hX : 4 ≤ X) {L₁ : ℕ} (hL₁ : 1 ≤ L₁)
    (w : Fin R → ℚ) (hwpos : ∀ i, 0 < w i)
    (hsq : ∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den)
    (hsupp_le : ∀ i, ∀ ℓ ∈ ratSupp (w i), (ℓ : ℝ) ≤ X)
    (hcard : ∀ i, (ratSupp (w i)).card ≤ L₁)
    {d : ℕ} (hd : d.Prime) (hdX : (d : ℝ) ≤ X)
    {S : Finset (Fin R)} (hS : S.card ≤ 2)
    (K : Type) [Field K] [NumberField K]
    (hsplit : Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i)))) :
    Real.log ((NumberField.discr K).natAbs : ℝ) ≤
      10 * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) * (L₁ : ℝ) * Real.log X := by
  obtain ⟨ζ, hζ, -⟩ := exists_primitive_root_of_splitting hd hsplit
  have hroot_exists : ∀ i : Fin R, i ∈ S → ∃ β : K, β ^ d = algebraMap ℚ K (w i) :=
    fun i hi => exists_root_of_factor hd hsplit hi
  let β : Fin R → K := fun i =>
    if hi : i ∈ S then Classical.choose (hroot_exists i hi) else 0
  have hβ : ∀ i ∈ S, β i ^ d = algebraMap ℚ K (w i) := fun i hi => by
    dsimp [β]; rw [dif_pos hi]; exact Classical.choose_spec (hroot_exists i hi)
  have hgen : ∀ N : IntermediateField ℚ K, ζ ∈ N → (∀ i ∈ S, β i ∈ N) → N = ⊤ :=
    fun N h1 h2 => intermediateField_eq_top_of_splits hd hζ hwpos hβ hsplit N h1 h2
  have hu0 : ∀ i, 0 < (w i).num.natAbs := fun i =>
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt (hwpos i)))
  have hv0 : ∀ i, 0 < (w i).den := fun i => (w i).den_pos
  have hcop : ∀ i, Nat.Coprime (w i).num.natAbs (w i).den := fun i => (w i).reduced
  have hβ' : ∀ i ∈ S, β i ^ d = (((w i).num.natAbs : ℕ) : K) / (((w i).den : ℕ) : K) :=
    fun i hi => by rw [hβ i hi]; exact alg_eq_div K (w i) (hwpos i)
  obtain ⟨hdeg, hdisc⟩ := discr_chain d hd (fun i => (w i).num.natAbs) (fun i => (w i).den)
    hu0 hv0 hcop S K ζ β hζ hβ' hgen
  have hD : 0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hL₁R : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hlogd : Real.log (d : ℝ) ≤ Real.log X := Real.log_le_log hd0 hdX
  have hfac : ∀ i ∈ S, Real.log (((w i).num.natAbs : ℝ) * ((w i).den : ℝ)) ≤ (L₁ : ℝ) * Real.log X := by
    intro i _
    have hdisj_uv : Disjoint (w i).num.natAbs.primeFactors (w i).den.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpu hpv
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpu
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (hcop i)
        (Nat.dvd_of_mem_primeFactors hpu) (Nat.dvd_of_mem_primeFactors hpv))
    have hprod : (w i).num.natAbs * (w i).den = ∏ ℓ ∈ ratSupp (w i), ℓ := by
      rw [ratSupp, Finset.prod_union hdisj_uv,
        Nat.prod_primeFactors_of_squarefree (hsq i).1,
        Nat.prod_primeFactors_of_squarefree (hsq i).2]
    have hprodR : ((w i).num.natAbs : ℝ) * ((w i).den : ℝ) = ∏ ℓ ∈ ratSupp (w i), (ℓ : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hprod
      simpa using this
    rw [hprodR]
    have hpos : ∀ ℓ ∈ ratSupp (w i), (0 : ℝ) < (ℓ : ℝ) := fun ℓ hℓ => by
      rcases Finset.mem_union.mp hℓ with h | h <;>
        exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
    rw [Real.log_prod fun ℓ hℓ => (hpos ℓ hℓ).ne']
    calc ∑ ℓ ∈ ratSupp (w i), Real.log (ℓ : ℝ)
        ≤ ∑ _ℓ ∈ ratSupp (w i), Real.log X :=
          Finset.sum_le_sum fun ℓ hℓ => Real.log_le_log (hpos ℓ hℓ) (hsupp_le i ℓ hℓ)
      _ = ((ratSupp (w i)).card : ℝ) * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L₁ : ℝ) * Real.log X := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) hlogX
  set B : ℕ := d * ∏ i ∈ S, (d * ((w i).num.natAbs * (w i).den) ^ 2) with hB
  have hBpos : 0 < B :=
    Nat.mul_pos hd.pos (Finset.prod_pos fun i _ => Nat.mul_pos hd.pos (pow_pos (Nat.mul_pos (hu0 i) (hv0 i)) 2))
  have hlogB : Real.log (B : ℝ) =
      Real.log (d : ℝ) + ∑ i ∈ S, (Real.log (d : ℝ) + 2 * Real.log (((w i).num.natAbs : ℝ) * ((w i).den : ℝ))) := by
    rw [hB]; push_cast
    have huv0 : ∀ i ∈ S, (0 : ℝ) < ((w i).num.natAbs : ℝ) * ((w i).den : ℝ) := fun i _ =>
      mul_pos (Nat.cast_pos.mpr (hu0 i)) (Nat.cast_pos.mpr (hv0 i))
    have hne : ∀ i ∈ S, ((d : ℝ) * (((w i).num.natAbs : ℝ) * ((w i).den : ℝ)) ^ 2) ≠ 0 :=
      fun i hi => mul_ne_zero hd0.ne' (pow_ne_zero 2 (huv0 i hi).ne')
    rw [Real.log_mul hd0.ne' (Finset.prod_ne_zero_iff.mpr hne), Real.log_prod hne]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.log_mul hd0.ne' (pow_ne_zero 2 (huv0 i hi).ne'), Real.log_pow]
    push_cast; ring
  have hlogB_le : Real.log (B : ℝ) ≤ 10 * (L₁ : ℝ) * Real.log X := by
    have hsum : ∑ i ∈ S, (Real.log (d : ℝ) + 2 * Real.log (((w i).num.natAbs : ℝ) * ((w i).den : ℝ))) ≤
        2 * (Real.log X + 2 * ((L₁ : ℝ) * Real.log X)) := by
      calc _ ≤ ∑ _i ∈ S, (Real.log X + 2 * ((L₁ : ℝ) * Real.log X)) :=
              Finset.sum_le_sum fun i hi => by linarith only [hlogd, hfac i hi]
        _ = (S.card : ℝ) * (Real.log X + 2 * ((L₁ : ℝ) * Real.log X)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (Real.log X + 2 * ((L₁ : ℝ) * Real.log X)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
    have h1 : Real.log X ≤ (L₁ : ℝ) * Real.log X := by nlinarith only [hL₁R, hlogX]
    linarith only [hlogB, hlogd, hsum, h1, hlogX]
  have hlogD : Real.log ((NumberField.discr K).natAbs : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.log (B : ℝ) := by
    calc Real.log ((NumberField.discr K).natAbs : ℝ)
        ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ K) :=
          Real.log_le_log (Nat.cast_pos.mpr hD) (by exact_mod_cast hdisc)
      _ = (Module.finrank ℚ K : ℝ) * Real.log (B : ℝ) := Real.log_pow (B : ℝ) _
  have hn' : (Module.finrank ℚ K : ℝ) ≤ ((d : ℝ) - 1) * (d : ℝ) ^ S.card := by
    have h1 : (Module.finrank ℚ K : ℝ) ≤ (((d - 1) * d ^ S.card : ℕ) : ℝ) := by exact_mod_cast hdeg
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by have := hd.one_lt; omega)] at h1
    simpa using h1
  have hlogB0 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hBpos)
  have hd_sub_nn : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.one_lt.le
    linarith only [this]
  calc Real.log ((NumberField.discr K).natAbs : ℝ)
      ≤ (Module.finrank ℚ K : ℝ) * Real.log (B : ℝ) := hlogD
    _ ≤ (((d : ℝ) - 1) * (d : ℝ) ^ S.card) * Real.log (B : ℝ) := mul_le_mul_of_nonneg_right hn' hlogB0
    _ ≤ (((d : ℝ) - 1) * (d : ℝ) ^ S.card) * (10 * (L₁ : ℝ) * Real.log X) :=
        mul_le_mul_of_nonneg_left hlogB_le (by positivity)
    _ = 10 * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) * (L₁ : ℝ) * Real.log X := by ring

end Discriminant

/-! ### Part 3: Complete splitting characterization in `K_S` -/

section Splitting

private lemma mem_range_of_pow_eq {κ : Type*} [Field κ] (q d : ℕ) [Fact q.Prime] (hd : d.Prime)
    (hdq : d ∣ q - 1) (ι : ZMod q →+* κ) (x : ZMod q) (hx : x ≠ 0) (y : κ)
    (hy : y ^ d = ι (x ^ d)) : y ∈ Set.range ι := by
  haveI : Fact d.Prime := ⟨hd⟩
  have hcard : d ∣ Fintype.card (ZMod q)ˣ := by rw [ZMod.card_units q]; exact hdq
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card d hcard
  set ζ0 : ZMod q := (g : ZMod q) with hζ0def
  have hord : orderOf ζ0 = d := by rw [hζ0def, orderOf_units, hg]
  have hζ0 : IsPrimitiveRoot ζ0 d := by
    have := IsPrimitiveRoot.orderOf ζ0; rwa [hord] at this
  have hζ' : IsPrimitiveRoot (ι ζ0) d := hζ0.map_of_injective ι.injective
  have hιx : ι x ≠ 0 := fun h => hx (ι.injective (by rw [h, map_zero]))
  have hpow : (y / ι x) ^ d = 1 := by
    rw [div_pow, hy, ← map_pow]
    exact div_self fun h => hx ((pow_eq_zero_iff hd.ne_zero).mp (ι.injective (by rw [h, map_zero])))
  obtain ⟨k, -, hk⟩ := hζ'.eq_pow_of_pow_eq_one hpow
  refine ⟨x * ζ0 ^ k, ?_⟩
  rw [map_mul, map_pow, hk]; field_simp

private lemma pow_sub_pow_mem {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
    (d : ℕ) (hd : d.Prime) (ζ : A) (hζ : IsPrimitiveRoot ζ d) (hdP : (d : A) ∉ P) (a b : ℕ)
    (h : ζ ^ a - ζ ^ b ∈ P) : a % d = b % d := by
  have hmod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % d) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a d, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have aux : ∀ r s : ℕ, r < s → s < d → ζ ^ r - ζ ^ s ∈ P → False := by
    intro r s hrs hsd hP
    have hprim : IsPrimitiveRoot (ζ ^ (s - r)) d := by
      apply hζ.pow_of_coprime
      exact ((Nat.Prime.coprime_iff_not_dvd hd).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    obtain ⟨t, ht⟩ := hprim.sub_one_dvd_natCast hd.one_lt
    have hunit : ζ ^ (d - r) * ζ ^ r = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact hζ.pow_eq_one
    have h1 : ζ ^ (s - r) - 1 ∈ P := by
      have : ζ ^ (s - r) - 1 = -(ζ ^ (d - r) * (ζ ^ r - ζ ^ s)) := by
        have hs : ζ ^ s = ζ ^ r * ζ ^ (s - r) := by rw [← pow_add]; congr 1; omega
        rw [hs]; linear_combination (1 - ζ ^ (s - r)) * hunit
      rw [this]; exact P.neg_mem (P.mul_mem_left _ hP)
    exact hdP (by rw [ht]; exact P.mul_mem_right _ h1)
  rw [hmod a, hmod b] at h
  have hda : a % d < d := Nat.mod_lt _ hd.pos
  have hdb : b % d < d := Nat.mod_lt _ hd.pos
  rcases lt_trichotomy (a % d) (b % d) with hlt | heq | hgt
  · exact (aux _ _ hlt hdb h).elim
  · exact heq
  · exact (aux _ _ hgt hda (by simpa using P.neg_mem h)).elim

private lemma exists_int_sub_mem {A : Type*} [CommRing A] (P : Ideal A) [P.IsMaximal] (q d : ℕ)
    [Fact q.Prime] (hd : d.Prime) (hdq : d ∣ q - 1) (hqP : (q : A) ∈ P) (z : A) (c : ℤ)
    (hz : z ^ d = (c : A)) (x : ZMod q) (hx : x ^ d = (c : ZMod q)) (hc : (c : ZMod q) ≠ 0) :
    ∃ n : ℤ, z - (n : A) ∈ P := by
  letI : Field (A ⧸ P) := Ideal.Quotient.field P
  have hq0 : ((q : ℤ) : A ⧸ P) = 0 := by
    have : Ideal.Quotient.mk P (q : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqP
    simpa using this
  have hchar : CharP (A ⧸ P) q :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : q.Prime)).mpr (by simpa using hq0)
  let ι : ZMod q →+* A ⧸ P := ZMod.castHom (dvd_refl q) (A ⧸ P)
  have hι : ∀ n : ℤ, ι (n : ZMod q) = (n : A ⧸ P) := fun n => by simp [ι]
  have hx0 : x ≠ 0 := fun h => hc (by rw [h, zero_pow hd.ne_zero] at hx; exact hx.symm)
  have hzbar : (Ideal.Quotient.mk P z) ^ d = ι (x ^ d) := by
    rw [hx, hι, ← map_pow, hz]; simp
  obtain ⟨m, hm⟩ := mem_range_of_pow_eq q d hd hdq ι x hx0 _ hzbar
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective m
  refine ⟨n, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  rw [hι] at hm; simp [← hm]

private lemma natCast_not_mem {A : Type*} [CommRing A] (P : Ideal A) [hP : P.IsPrime] (q n : ℕ)
    (hqP : (q : A) ∈ P) (hcop : Nat.Coprime n q) : (n : A) ∉ P := by
  intro hn
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have : (1 : A) = (a : A) * (n : A) + (b : A) * (q : A) := by
    simpa using (congrArg (Int.cast : ℤ → A) hab).symm
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by
    rw [this]; exact P.add_mem (P.mul_mem_left _ hn) (P.mul_mem_left _ hqP)))

private lemma int_not_mem {A : Type*} [CommRing A] (P : Ideal A) [hP : P.IsPrime] (q : ℕ)
    [Fact q.Prime] (hqP : (q : A) ∈ P) (c : ℤ) (hc : ¬ (q : ℤ) ∣ c) : (c : A) ∉ P := by
  intro hcP
  have hcop : IsCoprime c (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h2 : Nat.Coprime q c.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr fun h => hc (Int.natCast_dvd.mpr h)
    simpa [Int.gcd] using h2.symm
  obtain ⟨a, b, hab⟩ := hcop
  have : (1 : A) = (a : A) * (c : A) + (b : A) * (q : A) := by
    simpa using (congrArg (Int.cast : ℤ → A) hab).symm
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by
    rw [this]; exact P.add_mem (P.mul_mem_left _ hcP) (P.mul_mem_left _ hqP)))

private lemma pow_eq_mul_pow_pred {F : Type*} [Field F] (v : F) (d : ℕ) (hd : 0 < d) :
    v ^ d = v * v ^ (d - 1) := by
  rw [← pow_succ']; congr 1; omega

private lemma sigma_eq_one {K : Type} [Field K] [NumberField K] (d : ℕ) (hd : d.Prime) (ζ : K)
    (hζ : IsPrimitiveRoot ζ d) {ι : Type} (T : Finset ι) (u v : ι → ℕ) (β : ι → K)
    (hu : ∀ i ∈ T, 0 < u i) (hv : ∀ i ∈ T, 0 < v i)
    (hβ : ∀ i ∈ T, β i ^ d = (u i : K) / (v i : K))
    (hgen : ∀ N : IntermediateField ℚ K, ζ ∈ N → (∀ i ∈ T, β i ∈ N) → N = ⊤)
    (q : ℕ) [Fact q.Prime] (hqd : ¬ q ∣ d) (hqu : ∀ i ∈ T, ¬ q ∣ u i) (hqv : ∀ i ∈ T, ¬ q ∣ v i)
    (hdq : d ∣ q - 1)
    (hx : ∀ i ∈ T, ∃ x : ZMod q, x ^ d = (u i : ZMod q) * (v i : ZMod q)⁻¹)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hqP : (q : 𝓞 K) ∈ P)
    (σ : K ≃ₐ[ℚ] K) (τ : 𝓞 K →+* 𝓞 K)
    (hτ : ∀ x : 𝓞 K, algebraMap (𝓞 K) K (τ x) = σ (algebraMap (𝓞 K) K x))
    (hτP : ∀ x ∈ P, τ x ∈ P) : σ = 1 := by
  have hq : q.Prime := Fact.out
  haveI : NeZero d := ⟨hd.ne_zero⟩
  have hdP : (d : 𝓞 K) ∉ P := natCast_not_mem P q d hqP ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
  have hfix : ∀ z : 𝓞 K, (∃ n : ℤ, z - (n : 𝓞 K) ∈ P) → τ z - z ∈ P := by
    rintro z ⟨n, hn⟩
    have h1 := hτP _ hn; rw [map_sub, map_intCast] at h1
    simpa using P.sub_mem h1 hn
  let ζO : 𝓞 K := ⟨ζ, hζ.isIntegral hd.pos⟩
  have hζO : IsPrimitiveRoot ζO d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hζfix : ∃ n : ℤ, ζO - (n : 𝓞 K) ∈ P :=
    exists_int_sub_mem P q d hd hdq hqP ζO 1 (by simpa using hζO.pow_eq_one) 1 (by simp) (by simp)
  have hσζ : σ ζ = ζ := by
    have hpow : (σ ζ) ^ d = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, hkd, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hτk : τ ζO = ζO ^ k := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [hτ, map_pow]; change σ ζ = ζ ^ k; exact hk.symm
    have hmem : ζO ^ k - ζO ^ 1 ∈ P := by rw [pow_one, ← hτk]; exact hfix ζO hζfix
    have := pow_sub_pow_mem P d hd ζO hζO hdP k 1 hmem
    have hk1 : k = 1 := by rw [Nat.mod_eq_of_lt hkd, Nat.mod_eq_of_lt hd.one_lt] at this; exact this
    rw [hk1, pow_one] at hk; exact hk.symm
  have hβfix : ∀ i ∈ T, σ (β i) = β i := by
    intro i hi
    have hvK : (v i : K) ≠ 0 := by exact_mod_cast (hv i hi).ne'
    have huK : (u i : K) ≠ 0 := by exact_mod_cast (hu i hi).ne'
    set c : ℤ := (u i : ℤ) * (v i : ℤ) ^ (d - 1) with hc
    have hβ' : (v i : K) ^ d * (β i) ^ d = (c : K) := by
      rw [hβ i hi, hc]; push_cast; rw [pow_eq_mul_pow_pred (v i : K) d hd.pos]; field_simp
    have hγpow : ((v i : K) * β i) ^ d = (c : K) := by rw [mul_pow]; exact hβ'
    let γO : 𝓞 K := ⟨(v i : K) * β i,
      IsIntegral.of_pow hd.pos (hγpow ▸ by simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := c)))⟩
    have hβ0 : β i ≠ 0 := by
      intro h; rw [h, zero_pow hd.ne_zero, mul_zero] at hβ'
      exact (mul_ne_zero huK (pow_ne_zero _ hvK)) (by rw [hc] at hβ'; push_cast at hβ'; exact hβ'.symm)
    have hγ0 : (v i : K) * β i ≠ 0 := mul_ne_zero hvK hβ0
    have hcq : ¬ (q : ℤ) ∣ c := by
      rw [hc]; intro h
      rcases Int.Prime.dvd_mul' hq h with h1 | h1
      · exact hqu i hi (by exact_mod_cast h1)
      · exact hqv i hi (by exact_mod_cast (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h1)
    have hcP : (c : 𝓞 K) ∉ P := int_not_mem P q hqP c hcq
    have hγO_pow : γO ^ d = (c : 𝓞 K) := by
      apply Subtype.ext; show ((v i : K) * β i) ^ d = ((c : 𝓞 K) : K); rw [hγpow]; simp
    have hγfix : ∃ n : ℤ, γO - (n : 𝓞 K) ∈ P := by
      obtain ⟨x, hx'⟩ := hx i hi
      have hvq : (v i : ZMod q) ≠ 0 := fun h => hqv i hi ((ZMod.natCast_eq_zero_iff _ _).mp h)
      refine exists_int_sub_mem P q d hd hdq hqP γO c hγO_pow ((v i : ZMod q) * x) ?_ ?_
      · rw [mul_pow, hx', hc]; push_cast; rw [pow_eq_mul_pow_pred (v i : ZMod q) d hd.pos]; field_simp
      · rw [hc]; push_cast
        exact mul_ne_zero (fun h => hqu i hi ((ZMod.natCast_eq_zero_iff _ _).mp h)) (pow_ne_zero _ hvq)
    have hσγpow : (σ ((v i : K) * β i)) ^ d = ((v i : K) * β i) ^ d := by
      rw [← map_pow, hγpow]; simp
    have hratio : (σ ((v i : K) * β i) / ((v i : K) * β i)) ^ d = 1 := by
      rw [div_pow, hσγpow]; exact div_self (pow_ne_zero _ hγ0)
    obtain ⟨k, hkd, hk⟩ := hζ.eq_pow_of_pow_eq_one hratio
    have hσγ : σ ((v i : K) * β i) = ζ ^ k * ((v i : K) * β i) := by rw [hk]; field_simp
    have hτγ : τ γO = ζO ^ k * γO := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [hτ, map_mul, map_pow]; exact hσγ
    have hmem : γO * (ζO ^ k - ζO ^ 0) ∈ P := by
      have := hfix γO hγfix; rw [hτγ] at this
      have e : γO * (ζO ^ k - ζO ^ 0) = ζO ^ k * γO - γO := by ring
      rwa [e]
    have hγP : γO ∉ P := fun h => hcP (by rw [← hγO_pow]; exact P.pow_mem_of_mem h _ hd.pos)
    have hmem2 : ζO ^ k - ζO ^ 0 ∈ P :=
      (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left hγP
    have := pow_sub_pow_mem P d hd ζO hζO hdP k 0 hmem2
    have hk0 : k = 0 := by rw [Nat.mod_eq_of_lt hkd, Nat.zero_mod] at this; exact this
    rw [hk0, pow_zero, one_mul] at hσγ
    have h2 : σ ((v i : K) * β i) = (v i : K) * σ (β i) := by simp
    rw [h2] at hσγ
    exact mul_left_cancel₀ hvK hσγ
  let N : IntermediateField ℚ K := (AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ K)).toIntermediateField
    (fun x hx => by
      simp only [AlgHom.mem_equalizer, AlgHom.coe_id, id_eq] at hx ⊢
      rw [map_inv₀, hx])
  have hN : N = ⊤ := hgen N (by
      show σ.toAlgHom ζ = (AlgHom.id ℚ K) ζ
      simpa using hσζ) (fun i hi => by
      show σ.toAlgHom (β i) = (AlgHom.id ℚ K) (β i)
      simpa using hβfix i hi)
  ext x
  have hx : x ∈ N := by rw [hN]; trivial
  have : σ.toAlgHom x = (AlgHom.id ℚ K) x := hx
  simpa using this

private lemma gamma_data {K : Type} [Field K] [NumberField K] (d : ℕ) (hd : d.Prime) (u v : ℕ)
    (hv : 0 < v) (β : K) (hβ : β ^ d = (u : K) / (v : K)) :
    ∃ γ : 𝓞 K, (γ : K) = (v : K) * β ∧ γ ^ d = (((u : ℤ) * (v : ℤ) ^ (d - 1) : ℤ) : 𝓞 K) := by
  have hvK : (v : K) ≠ 0 := by exact_mod_cast hv.ne'
  have hpow : ((v : K) * β) ^ d = (((u : ℤ) * (v : ℤ) ^ (d - 1) : ℤ) : K) := by
    rw [mul_pow, hβ]; push_cast; rw [pow_eq_mul_pow_pred (v : K) d hd.pos]; field_simp
  have hint : IsIntegral ℤ ((v : K) * β) :=
    IsIntegral.of_pow hd.pos (hpow ▸ by simpa using
      (isIntegral_algebraMap (R := ℤ) (A := K) (x := ((u : ℤ) * (v : ℤ) ^ (d - 1) : ℤ))))
  refine ⟨⟨(v : K) * β, hint⟩, rfl, ?_⟩
  apply Subtype.ext; show ((v : K) * β) ^ d = ((((u : ℤ) * (v : ℤ) ^ (d - 1) : ℤ) : 𝓞 K) : K)
  rw [hpow]; simp

private lemma split_forward {K : Type} [Field K] [NumberField K] (d : ℕ) (hd : d.Prime) (ζ : K)
    (hζ : IsPrimitiveRoot ζ d) {ι : Type} (T : Finset ι) (u v : ι → ℕ) (β : ι → K)
    (hv : ∀ i ∈ T, 0 < v i) (hβ : ∀ i ∈ T, β i ^ d = (u i : K) / (v i : K))
    (q : ℕ) [Fact q.Prime] (hqd : ¬ q ∣ d) (hqv : ∀ i ∈ T, ¬ q ∣ v i)
    (P : Ideal (𝓞 K)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) (hnorm : Ideal.absNorm P = q) :
    q % d = 1 ∧ ∀ i ∈ T, ∃ x : ZMod q, x ^ d = (u i : ZMod q) * (v i : ZMod q)⁻¹ := by
  have hq : q.Prime := Fact.out
  haveI : NeZero d := ⟨hd.ne_zero⟩
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal hP hP0
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hqP : (q : 𝓞 K) ∈ P := by have := Ideal.absNorm_mem P; rwa [hnorm] at this
  have hcardN : Nat.card (𝓞 K ⧸ P) = q := by
    rw [← hnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcardN]; exact hq.ne_zero)
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hcardF : Fintype.card (𝓞 K ⧸ P) = q := by rw [Fintype.card_eq_nat_card, hcardN]
  have hdP : (d : 𝓞 K) ∉ P := natCast_not_mem P q d hqP ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
  have hq0 : ((q : ℤ) : 𝓞 K ⧸ P) = 0 := by
    have : Ideal.Quotient.mk P (q : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqP
    simpa using this
  have hchar : CharP (𝓞 K ⧸ P) q :=
    (CharP.charP_iff_prime_eq_zero hq).mpr (by simpa using hq0)
  let ιq : ZMod q →+* 𝓞 K ⧸ P := ZMod.castHom (dvd_refl q) (𝓞 K ⧸ P)
  have hbij : Function.Bijective ιq := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨ιq.injective, by rw [hcardF, ZMod.card]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ.isIntegral hd.pos⟩
  have hζO : IsPrimitiveRoot ζO d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hζbar : IsPrimitiveRoot (Ideal.Quotient.mk P ζO) d := by
    refine ⟨by rw [← map_pow, hζO.pow_eq_one, map_one], fun l hl => ?_⟩
    have : ζO ^ l - ζO ^ 0 ∈ P := by
      rw [pow_zero, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hl, map_one, sub_self]
    have := pow_sub_pow_mem P d hd ζO hζO hdP l 0 this
    rw [Nat.zero_mod] at this
    exact Nat.dvd_of_mod_eq_zero this
  have hdq : d ∣ q - 1 := by
    have hne : Ideal.Quotient.mk P ζO ≠ 0 := hζbar.ne_zero hd.ne_zero
    have := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P ζO) hne
    rw [hcardF] at this
    exact hζbar.dvd_of_pow_eq_one _ this
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := hdq
    have hq1 : q = 1 + d * m := by have := hq.one_lt; omega
    rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd.one_lt]
  · intro i hi
    obtain ⟨γ, _, hγpow⟩ := gamma_data (K := K) d hd (u i) (v i) (hv i hi) (β i) (hβ i hi)
    obtain ⟨y, hy⟩ := hbij.2 (Ideal.Quotient.mk P γ)
    have hvq : (v i : ZMod q) ≠ 0 := fun h => hqv i hi ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hyd : y ^ d = (u i : ZMod q) * (v i : ZMod q) ^ (d - 1) := by
      apply hbij.1; rw [map_pow, hy, ← map_pow, hγpow]; simp
    refine ⟨y * (v i : ZMod q)⁻¹, ?_⟩
    rw [mul_pow, hyd, inv_pow, pow_eq_mul_pow_pred (v i : ZMod q) d hd.pos]
    field_simp

private lemma modLabel_eq_natAbs (q : ℕ) (w : ℚ) (hw : 0 < w) :
    modLabel q w = ((w.num.natAbs : ℕ) : ZMod q) * ((w.den : ℕ) : ZMod q)⁻¹ := by
  unfold modLabel
  have hn : (0 : ℤ) ≤ w.num := (Rat.num_pos.mpr hw).le
  have : (w.num : ZMod q) = ((w.num.natAbs : ℕ) : ZMod q) := by
    conv_lhs => rw [← Int.natAbs_of_nonneg hn]
    simp
  rw [this]

/-- **Complete splitting equivalence in Kummer field `K_S`**:
For any prime `q` not dividing `d` and not in `ratSupp (w i)` (`i ∈ S`), `q` splits completely
in the Galois Kummer splitting field `K` (every height-one prime over `(q)` has `f = 1` and
`e = 1`) if and only if `q % d = 1` and every `w_i` (`i ∈ S`) is a `d`-th power mod `q`. -/
theorem kummer_splits_completely_iff {R : ℕ} (w : Fin R → ℚ) (hwpos : ∀ i, 0 < w i)
    {d : ℕ} (hd : d.Prime) {S : Finset (Fin R)}
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hsplit : Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ d - Polynomial.C (1 : ℚ)) *
        ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))))
    {q : ℕ} (hq : q.Prime) (hqd : ¬ q ∣ d)
    (hq_supp : ∀ i ∈ S, q ∉ ratSupp (w i)) :
    (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        P.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) →
        P.asIdeal.inertiaDeg ℤ = 1 ∧ P.asIdeal.ramificationIdx ℤ = 1) ↔
      (IsModCongOne d q ∧ ∀ i ∈ S, IsDthPowerMod d q (w i)) := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨ζ, hζ, -⟩ := exists_primitive_root_of_splitting hd hsplit
  have hroot_exists : ∀ i : Fin R, i ∈ S → ∃ β : K, β ^ d = algebraMap ℚ K (w i) :=
    fun i hi => exists_root_of_factor hd hsplit hi
  let β : Fin R → K := fun i =>
    if hi : i ∈ S then Classical.choose (hroot_exists i hi) else 0
  have hβ : ∀ i ∈ S, β i ^ d = algebraMap ℚ K (w i) := fun i hi => by
    dsimp [β]; rw [dif_pos hi]; exact Classical.choose_spec (hroot_exists i hi)
  have hgen : ∀ N : IntermediateField ℚ K, ζ ∈ N → (∀ i ∈ S, β i ∈ N) → N = ⊤ :=
    fun N h1 h2 => intermediateField_eq_top_of_splits hd hζ hwpos hβ hsplit N h1 h2
  have hu0 : ∀ i, 0 < (w i).num.natAbs := fun i =>
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt (hwpos i)))
  have hv0 : ∀ i, 0 < (w i).den := fun i => (w i).den_pos
  have hβ' : ∀ i ∈ S, β i ^ d = (((w i).num.natAbs : ℕ) : K) / (((w i).den : ℕ) : K) :=
    fun i hi => by rw [hβ i hi]; exact alg_eq_div K (w i) (hwpos i)
  have hqu : ∀ i ∈ S, ¬ q ∣ (w i).num.natAbs := fun i hi hdvd =>
    hq_supp i hi (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq, hdvd, (hu0 i).ne'⟩))
  have hqv : ∀ i ∈ S, ¬ q ∣ (w i).den := fun i hi hdvd =>
    hq_supp i hi (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, hdvd, (hv0 i).ne'⟩))
  set p : Ideal ℤ := Ideal.span {(q : ℤ)} with hp_def
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  haveI hqp : p.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr hqZ
  haveI hpmax : p.IsMaximal := Ideal.IsPrime.isMaximal hqp (by simpa [hp_def] using hq.ne_zero)
  letI : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  haveI hG : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  constructor
  · intro hall
    obtain ⟨⟨P, hP_prime, hP_lies⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver p (𝓞 K)))
    haveI := hP_prime
    haveI := hP_lies
    have hqP : (q : 𝓞 K) ∈ P := by
      have h1 := hP_lies.over
      have h2 : (q : ℤ) ∈ p := Ideal.mem_span_singleton_self _
      rw [h1] at h2; simpa using h2
    have hP0 : P ≠ ⊥ := fun h0 => by rw [h0] at hqP; simp at hqP; exact hq.ne_zero hqP
    haveI : P.IsMaximal := Ideal.IsPrime.isMaximal hP_prime hP0
    let Pspec : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, hP_prime, hP0⟩
    have hfe := hall Pspec hP_lies
    have hnormP : Ideal.absNorm P = q := by
      have h1 := Ideal.absNorm_eq_pow_inertiaDeg' (R := 𝓞 K) (p := q) P hq
      rw [Ideal.inertiaDeg'_eq_inertiaDeg p P, hfe.1, pow_one] at h1
      exact h1
    obtain ⟨hB, hx⟩ := split_forward d hd ζ hζ S (fun i => (w i).num.natAbs) (fun i => (w i).den)
      β (fun i _ => hv0 i) hβ' q hqd hqv P hP0 hnormP
    refine ⟨hB, fun i hi => ⟨hB, ?_⟩⟩
    obtain ⟨x, hx'⟩ := hx i hi
    exact ⟨x, by rw [modLabel_eq_natAbs q (w i) (hwpos i)]; exact hx'⟩
  · rintro ⟨hB, hI⟩ P hPlies
    haveI : P.asIdeal.IsPrime := P.isPrime
    haveI : P.asIdeal.LiesOver p := hPlies
    have hqP : (q : 𝓞 K) ∈ P.asIdeal := by
      have h1 := hPlies.over
      have h2 : (q : ℤ) ∈ p := Ideal.mem_span_singleton_self _
      rw [h1] at h2; simpa using h2
    haveI : P.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal P.isPrime P.ne_bot
    have hdq : d ∣ q - 1 := by
      have h1 := Nat.div_add_mod q d; rw [hB] at h1; exact ⟨q / d, by omega⟩
    have hx : ∀ i ∈ S, ∃ x : ZMod q,
        x ^ d = ((w i).num.natAbs : ZMod q) * ((w i).den : ZMod q)⁻¹ := by
      intro i hi
      obtain ⟨-, x, hx'⟩ := hI i hi
      exact ⟨x, by rw [← modLabel_eq_natAbs q (w i) (hwpos i)]; exact hx'⟩
    have hstab : Nat.card (MulAction.stabilizer Gal(K/ℚ) P.asIdeal) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
      have hsub : ∀ σ : Gal(K/ℚ), σ ∈ MulAction.stabilizer Gal(K/ℚ) P.asIdeal → σ = 1 := by
        intro σ hσ
        refine sigma_eq_one d hd ζ hζ S (fun i => (w i).num.natAbs) (fun i => (w i).den) β
          (fun i _ => hu0 i) (fun i _ => hv0 i) hβ' hgen q hqd hqu hqv hdq hx P.asIdeal hqP σ
          (galRestrict ℤ ℚ K (𝓞 K) σ : 𝓞 K →ₐ[ℤ] 𝓞 K).toRingHom
          (fun x => algebraMap_galRestrict_apply ℤ σ x) ?_
        intro x hxP
        have hσ' : σ • P.asIdeal = P.asIdeal := hσ
        have : σ • x ∈ σ • P.asIdeal := Ideal.smul_mem_pointwise_smul σ x P.asIdeal hxP
        rwa [hσ'] at this
      exact Subtype.ext (by rw [hsub a.1 a.2, hsub b.1 b.2])
    have h2 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(K/ℚ)) p P.asIdeal
    rw [hstab] at h2
    have hf1 : P.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_left h2.symm
    have hi1 : Nat.card (Ideal.inertia Gal(K/ℚ) P.asIdeal) = 1 := Nat.eq_one_of_mul_eq_one_right h2.symm
    have he1 : P.asIdeal.ramificationIdx ℤ = 1 := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P.asIdeal Gal(K/ℚ),
        ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/ℚ)) p P.asIdeal, hi1]
    exact ⟨hf1, he1⟩

end Splitting

/-! ### Part 4: Lemma 6.1 — Prime-splitting estimate over `(Q, 2 Q]` -/

/-- **Lemma 6.1 (`lem_kummer_split_estimate`, eq. (6.2))**:
Assuming `HasPrimeIdealBound` (Grenié–Molteni + ERH), for `X ≥ 100`, `Q ≥ 100`, `2 Q ≤ X`,
`L₁ ≥ 1`, positive rationals `w : Fin R → ℚ` with squarefree numerator/denominator and
pairwise disjoint supports of size `≤ L₁` contained in `(2 Q, X]`, prime `d ≤ Q`, and
`S : Finset (Fin R)` with `|S| ≤ 2`:
`|∑_{Q < q ≤ 2 Q} (log q) 1_{q splits in K_S} - Q / ((d - 1) d^|S|)| ≤ 33 C √Q L₁ (log X)²`. -/
theorem lem_kummer_split_estimate
    (hPI : HasPrimeIdealBound) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ (X Q : ℝ), 100 ≤ X → 100 ≤ Q → 2 * Q ≤ X →
        ∀ (R L₁ : ℕ), 1 ≤ L₁ →
          ∀ (w : Fin R → ℚ),
            (∀ i, 0 < w i ∧ w i ≠ 1) →
            (∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den) →
            (∀ i, ∀ ℓ ∈ ratSupp (w i), 2 * Q < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ X) →
            (∀ i, (ratSupp (w i)).card ≤ L₁) →
            (∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j))) →
            ∀ (d : ℕ), d.Prime → (d : ℝ) ≤ Q →
              ∀ (S : Finset (Fin R)), S.card ≤ 2 →
                let W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter
                  (fun (q : ℕ) => Q < (q : ℝ))
                |(∑ q ∈ W,
                    if IsModCongOne d q ∧ ∀ i ∈ S, IsDthPowerMod d q (w i)
                    then Real.log q else 0) -
                  Q / (((d : ℝ) - 1) * (d : ℝ) ^ S.card)| ≤
                  C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hPI_bd⟩ := hPI
  refine ⟨33 * C, by positivity, ?_⟩
  intro X Q hX hQ h2QX R L₁ hL₁ w hwpos hsq hsupp hcard hdisj d hd hdQ S hS
  -- Construct the Galois Kummer splitting field K = poly.SplittingField over ℚ
  let poly : ℚ[X] :=
    (Polynomial.X ^ d - Polynomial.C (1 : ℚ)) * ∏ i ∈ S, (Polynomial.X ^ d - Polynomial.C (w i))
  have halg_eq : (inferInstance : Algebra ℚ poly.SplittingField) = DivisionRing.toRatAlgebra := by
    apply Algebra.algebra_ext
    intro r
    have h1 : @algebraMap ℚ poly.SplittingField _ _ inferInstance r = (r : poly.SplittingField) :=
      eq_ratCast _ r
    have h2 : @algebraMap ℚ poly.SplittingField _ _ DivisionRing.toRatAlgebra r = (r : poly.SplittingField) :=
      rfl
    exact h1.trans h2.symm
  have hsplitK : @Polynomial.IsSplittingField ℚ poly.SplittingField _ _ DivisionRing.toRatAlgebra poly :=
    halg_eq ▸ Polynomial.IsSplittingField.splittingField poly
  haveI : FiniteDimensional ℚ poly.SplittingField :=
    halg_eq ▸ (inferInstance : @Module.Finite ℚ poly.SplittingField _ _ inferInstance)
  haveI : NumberField poly.SplittingField := {}
  haveI : @Normal ℚ poly.SplittingField _ _ DivisionRing.toRatAlgebra :=
    halg_eq ▸ Polynomial.SplittingField.instNormal poly
  haveI : @IsGalois ℚ _ poly.SplittingField _ DivisionRing.toRatAlgebra := {}
  -- Exact degree and discriminant bound
  have hdeg : Module.finrank ℚ poly.SplittingField = (d - 1) * d ^ S.card :=
    kummer_degree w hwpos hsq hdisj hd hS poly.SplittingField hsplitK
  have hdisc := kummer_root_discriminant (by linarith only [hX]) hL₁ w
    (fun i => (hwpos i).1) hsq (fun i ℓ hℓ => (hsupp i ℓ hℓ).2) hcard hd
    (by linarith only [hdQ, h2QX]) hS poly.SplittingField hsplitK
  -- Apply HasPrimeIdealBound at 2 * Q and Q
  have hbd2Q := hPI_bd poly.SplittingField (2 * Q) (by linarith only [hQ])
  have hbdQ := hPI_bd poly.SplittingField Q hQ
  set nK : ℕ := Module.finrank ℚ poly.SplittingField
  set ΔK : ℕ := (NumberField.discr poly.SplittingField).natAbs
  let indK : ℕ → Prop := fun p =>
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 poly.SplittingField),
      P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      P.asIdeal.inertiaDeg ℤ = 1 ∧ P.asIdeal.ramificationIdx ℤ = 1
  let W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
  -- Identify difference of splitSums with sum over W
  have hW_eq : W = (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime \
      (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime := by
    ext q
    simp only [W, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hgt⟩
      refine ⟨⟨h1, h2⟩, fun ⟨hlt, _⟩ => ?_⟩
      have hle : (q : ℝ) ≤ Q := (Nat.cast_le.mpr (by omega : q ≤ ⌊Q⌋₊)).trans (Nat.floor_le (by linarith only [hQ]))
      linarith only [hgt, hle]
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have hgt : ⌊Q⌋₊ < q := by
        by_contra hle; push Not at hle; exact hnot ⟨by omega, h2⟩
      have hfl : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
      have hqR : (⌊Q⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hgt
      linarith only [hfl, hqR]
  have hsubQ : (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime ⊆
      (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime := fun q hq => by
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hq
    have hfl : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_mono (by linarith only [hQ])
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hpr⟩
  have hsum_diff :
      (∑ q ∈ W, if IsModCongOne d q ∧ ∀ i ∈ S, IsDthPowerMod d q (w i) then Real.log q else 0) =
      (∑ p ∈ (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
      (∑ p ∈ (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) := by
    have hcongr :
        (∑ q ∈ W, if IsModCongOne d q ∧ ∀ i ∈ S, IsDthPowerMod d q (w i) then Real.log q else 0) =
        ∑ q ∈ W, if indK q then Real.log q else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq_pr : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq_gt : Q < (q : ℝ) := (Finset.mem_filter.mp hq).2
      have hq_le : (q : ℝ) ≤ 2 * Q := by
        have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact (Nat.cast_le.mpr (by omega : q ≤ ⌊2 * Q⌋₊)).trans (Nat.floor_le (by linarith only [hQ]))
      have hqd : ¬ q ∣ d := fun hdvd => by
        have hle : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd.pos hdvd
        linarith only [hle, hdQ, hq_gt]
      have hq_supp : ∀ i ∈ S, q ∉ ratSupp (w i) := fun i _ hmem => by
        have := (hsupp i q hmem).1
        linarith only [this, hq_le]
      have hiff := kummer_splits_completely_iff w (fun i => (hwpos i).1) hd poly.SplittingField hsplitK hq_pr hqd hq_supp
      by_cases h : indK q
      · rw [if_pos (hiff.mp h), if_pos h]
      · rw [if_neg (mt hiff.mpr h), if_neg h]
    rw [hcongr, hW_eq, Finset.sum_sdiff_eq_sub hsubQ]
  have hnK_cast : (nK : ℝ) = ((d : ℝ) - 1) * (d : ℝ) ^ S.card := by
    rw [hdeg, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by have := hd.one_lt; omega), Nat.cast_one]
  have hnK_pos : (0 : ℝ) < (nK : ℝ) := by
    rw [hnK_cast]
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd.one_lt
    positivity
  have hlog_max_bd : Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) ≤ 10 * (L₁ : ℝ) * Real.log X := by
    rw [div_le_iff₀ hnK_pos, hnK_cast]
    have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith only [hX])
    have hnK_ge1 : (1 : ℝ) ≤ ((d : ℝ) - 1) * (d : ℝ) ^ S.card := by
      rw [← hnK_cast]
      have hposN : 0 < nK := Nat.cast_pos.mp hnK_pos
      exact_mod_cast Nat.succ_le_of_lt hposN
    have hL₁_ge1 : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hX])
    rcases le_total (2 : ℝ) (ΔK : ℝ) with h2Δ | hΔ2
    · rw [max_eq_right h2Δ]
      calc Real.log (ΔK : ℝ) ≤ 10 * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) * (L₁ : ℝ) * Real.log X := hdisc
        _ = 10 * (L₁ : ℝ) * Real.log X * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) := by ring
    · rw [max_eq_left hΔ2]
      have h1 : Real.log X ≤ (L₁ : ℝ) * Real.log X := by nlinarith only [hL₁_ge1, hlogX_nn]
      have hLlog_nn : 0 ≤ (L₁ : ℝ) * Real.log X := mul_nonneg (by positivity) hlogX_nn
      have h2 : (L₁ : ℝ) * Real.log X ≤ (L₁ : ℝ) * Real.log X * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) := by
        nlinarith only [hnK_ge1, hLlog_nn]
      have h3 : (0 : ℝ) ≤ (L₁ : ℝ) * Real.log X * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) := by
        nlinarith only [hnK_ge1, hLlog_nn]
      have h10 : 10 * (L₁ : ℝ) * Real.log X * (((d : ℝ) - 1) * (d : ℝ) ^ S.card) =
          10 * ((L₁ : ℝ) * Real.log X * (((d : ℝ) - 1) * (d : ℝ) ^ S.card)) := by ring
      linarith only [hlogX_ge, h1, h2, h3, h10]
  have hlog2Q_le : Real.log (2 * Q) ≤ Real.log X := Real.log_le_log (by linarith only [hQ]) h2QX
  have hlogQ_le : Real.log Q ≤ Real.log X := Real.log_le_log (by linarith only [hQ]) (by linarith only [hQ, h2QX])
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ])
  have hlog2Q_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ])
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hX])
  have hL₁_ge1 : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
  have hsqrt2 : Real.sqrt (2 * Q) ≤ 2 * Real.sqrt Q := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≤ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq2 (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Q)
  have herr_le : ∀ y : ℝ, 0 ≤ Real.log y → Real.log y ≤ Real.log X →
      Real.log y * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) + (Real.log y) ^ 2 ≤
        11 * (L₁ : ℝ) * (Real.log X) ^ 2 := by
    intro y hy0 hyX
    have h1 : Real.log y * (Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ)) ≤
        Real.log X * (10 * (L₁ : ℝ) * Real.log X) :=
      mul_le_mul hyX hlog_max_bd
        (div_nonneg (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 _))) hnK_pos.le) hlogX_nn
    have h2 : (Real.log y) ^ 2 ≤ (Real.log X) ^ 2 := pow_le_pow_left₀ hy0 hyX 2
    have h3 : (Real.log X) ^ 2 ≤ (L₁ : ℝ) * (Real.log X) ^ 2 := by nlinarith only [hL₁_ge1, sq_nonneg (Real.log X)]
    have hdiv : Real.log y * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) =
        Real.log y * (Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ)) := mul_div_assoc _ _ _
    rw [hdiv]; nlinarith only [h1, h2, h3]
  have hE2Q : C * Real.sqrt (2 * Q) *
      (Real.log (2 * Q) * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) + (Real.log (2 * Q)) ^ 2) ≤
      22 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := by
    calc _ ≤ C * (2 * Real.sqrt Q) * (11 * (L₁ : ℝ) * (Real.log X) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2 hC.le)
            (herr_le (2 * Q) hlog2Q_nn hlog2Q_le)
            (add_nonneg (div_nonneg (mul_nonneg hlog2Q_nn
                (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 _)))) hnK_pos.le)
              (sq_nonneg _)) (by positivity)
      _ = 22 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := by ring
  have hEQ : C * Real.sqrt Q *
      (Real.log Q * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) + (Real.log Q) ^ 2) ≤
      11 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := by
    calc _ ≤ C * Real.sqrt Q * (11 * (L₁ : ℝ) * (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left (herr_le Q hlogQ_nn hlogQ_le) (by positivity)
      _ = 11 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := by ring
  dsimp only
  rw [hsum_diff, ← hnK_cast]
  have hsplit_eq :
      ((∑ p ∈ (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
        (∑ p ∈ (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0)) -
        Q / (nK : ℝ) =
      ((∑ p ∈ (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
        (2 * Q) / (nK : ℝ)) -
      ((∑ p ∈ (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
        Q / (nK : ℝ)) := by ring
  rw [hsplit_eq]
  calc |((∑ p ∈ (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
          (2 * Q) / (nK : ℝ)) -
        ((∑ p ∈ (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
          Q / (nK : ℝ))|
      ≤ |(∑ p ∈ (Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
          (2 * Q) / (nK : ℝ)| +
        |(∑ p ∈ (Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime, if indK p then Real.log p else 0) -
          Q / (nK : ℝ)| := abs_sub _ _
    _ ≤ C * Real.sqrt (2 * Q) *
          (Real.log (2 * Q) * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) + (Real.log (2 * Q)) ^ 2) +
        C * Real.sqrt Q *
          (Real.log Q * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) + (Real.log Q) ^ 2) :=
        add_le_add hbd2Q hbdQ
    _ ≤ 22 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 +
        11 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := add_le_add hE2Q hEQ
    _ = 33 * C * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2 := by ring

end

end Williams.Kummer
