/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import Mathlib
import AstraWilliamsSieve
import WilliamsProgressions

/-!
# Section 3: Analytic hypotheses interface and unconditional sieve/combinatorial core

This module provides:

1. **Explicit external analytic hypothesis structures** (`Williams.Analytic`):
   * `HasDirichletCharBound`: Lemma 3.1 (eq. (3.3)), uniform ERH bound on nonprincipal
     Dirichlet character sums over primes up to `x` at exponential moduli.
   * `HasSmoothMass`: Lemma 3.2 (eq. (3.4)) Dickman smooth mass in coprime integers and
     nonprincipal smooth character-sum bound (Mellin inversion + Lemma 3.1).
   * `HasHughesComparison`: eq. (3.7), Hughes's Theorem 3 single-shift comparison for
     bounded multiplicative functions on `p - 1`.
   * `HasPrimeIdealBound`: eq. (6.4), Grenié–Molteni + ERH prime ideal theorem for Galois
     number fields.
   * `HasChebotarevPrime`: Section 9.2, Serre's discriminant bound + Bach–Sorenson ERH
     bound on the least unramified prime in a Frobenius conjugacy class.
   * `HasPNTAndMertens`: classical Mertens `(3.1)` and prime number theorem modulo `4`.
   * `AnalyticInputs`: clean bundle of the above hypotheses (zero custom `axiom`s).

2. **Unconditional Section 3 lemmas** (proved purely in Mathlib + `AstraWilliamsSieve`):
   * **Telescoping Euler products** (`prod_one_sub_inv_sq_ge` for Lemma 3.3,
     `prod_cost_euler_le` for eq. (3.13) in Lemma 3.4).
   * **Harmonic–Euler–logarithm chain** (`log_le_harmonic`, `harmonic_le_prod_prime_inv`,
     `selberg_upper_log_bound` proving eq. (3.10)).
   * **Two-sided conditioned Selberg sieve bound** (`sieve_conditioned_two_sided`, proving
     eq. (3.11): `∏_{i ∈ J} (1 - g_i) ≤ G * E[P^2 | I_J = 0] ≤ ∏_{i ∈ J} (1 - g_i)⁻¹`).
   * **Exact Bonferroni alternating error bound** (`bonferroni_alternating_error`, used in
     both Lemma 3.3 and Lemma 8.1).
   * **Multiplicative expansion of union-of-lifts sets** (`valuation_le_isMultiplicative`,
     `local_allowed_char_expansion`, `global_allowed_mult_expansion`), proving that the
     indicator of `{v ≥ 1 : g ∣ v ∧ (v / g) mod D ∈ A}` expands into bounded multiplicative
     functions with `ℓ¹`-coefficient norm at most `6 ^ ω(D)` (Lemma 3.3).
-/

namespace Williams.Analytic

open Finset BigOperators AstraShunia Williams.Progressions
open Classical

noncomputable section

/-! ### Part 1: Explicit external analytic hypotheses (no custom axioms) -/

/-- Smooth cutoff function `W : ℝ → ℝ` supported in `(1/2, 1)` with `0 ≤ W ≤ 1` and `∫ W > 0`. -/
structure SmoothWindow where
  W : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) W
  supp : tsupport W ⊆ Set.Ioo (1 / 2 : ℝ) 1
  nonneg : ∀ t, 0 ≤ W t
  le_one : ∀ t, W t ≤ 1
  integral_pos : 0 < ∫ t in (1 / 2 : ℝ)..1, W t

/-- Smoothness indicator `1_{P^+(u) ≤ y}` for positive integers `u`. -/
def isSmooth (y : ℝ) (u : ℕ) : Prop :=
  0 < u ∧ ∀ ℓ ∈ u.primeFactors, (ℓ : ℝ) ≤ y

/-- Weighted smoothness indicator `W_α(u) = W(g u / x) · 1_{P^+(u) ≤ x^α}` (Section 3.2). -/
def smoothWeight (win : SmoothWindow) (α x : ℝ) (g u : ℕ) : ℝ :=
  if isSmooth (x ^ α) u then win.W ((g : ℝ) * (u : ℝ) / x) else 0

/-- Pre-sieved von Mangoldt weight `Λ_w(n) = ∏_{ℓ ≤ w, ℓ prime} (ℓ / (ℓ - 1)) · 1_{ℓ ∤ n}` (Section 3.3). -/
def lambdaW (w : ℝ) (n : ℕ) : ℝ :=
  ∏ ℓ ∈ (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime,
    if ℓ ∣ n then 0 else (ℓ : ℝ) / ((ℓ : ℝ) - 1)

/-- **Lemma 3.1 (eq. (3.3))**: ERH bound for nonprincipal Dirichlet character sums over primes. -/
def HasDirichletCharBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod m)‖ ≤
        C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m : ℝ) * x)

/-- **Lemma 3.2 inputs**: for every fixed `0 < α < 1`, smooth window `W`, and exponent `R₁ > 0`,
there exists a positive Dickman constant `h_α > 0` satisfying both:
1. the uniform coprime-multiple smooth mass asymptotic (3.4), and
2. the nonprincipal smooth character-sum bound `O(x^(2/3) m)` (proved in Section 3.2 from
   Mellin inversion and Lemma 3.1; combined with character orthogonality in `WilliamsSmooth`
   to deduce eq. (3.5)). -/
def HasSmoothMass : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 → ∀ (win : SmoothWindow) (R₁ : ℝ), 0 < R₁ →
    ∃ hα : ℝ, 0 < hα ∧
      (∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 10 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x → ∀ g D e : ℕ, 0 < g → 0 < D → 0 < e →
          ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ → (e : ℝ) ≤ Real.log x →
          Nat.Coprime e D →
            |(∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
                if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) -
              hα * (x / ((g : ℝ) * (e : ℝ))) * ((D.totient : ℝ) / (D : ℝ))| ≤
              ε * (x / ((g : ℝ) * (e : ℝ))) * ((D.totient : ℝ) / (D : ℝ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x → ∀ g m : ℕ, 0 < g → 2 ≤ m →
          ((g : ℝ) ≤ (Real.log x) ^ R₁) → ((m : ℝ) ≤ x ^ (1 / 10 : ℝ)) →
          ∀ [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 →
            ‖∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
                (smoothWeight win α x g u : ℂ) * χ (u : ZMod m)‖ ≤
              C * x ^ (2 / 3 : ℝ) * (m : ℝ))

/-- Bounded multiplicative function `f : ℕ → ℂ`: `f 1 = 1`, `f (a b) = f a * f b` for coprime
`a, b`, and `‖f n‖ ≤ 1` for all `n`. -/
def IsBoundedMult (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) ∧ (∀ n : ℕ, ‖f n‖ ≤ 1)

/-- **Hughes's Theorem 3 (eq. (3.7))**: single-shift comparison for bounded multiplicative
functions on `p - 1` against the pre-sieved model `Λ_w(n)`. -/
def HasHughesComparison : Prop :=
  ∃ B₀ : ℝ, 0 < B₀ ∧
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
        ∀ x y w : ℝ, x₀ ≤ x → x / 2 ≤ y → y ≤ x + 1 →
          (Real.log y) ^ B₀ ≤ w → w ≤ Real.exp (Real.sqrt (Real.log y)) →
          ∀ f : ℕ → ℂ, IsBoundedMult f →
            ‖(∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime,
                (Real.log p : ℂ) * f (p - 1)) -
              (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (lambdaW w n : ℂ) * f (n - 1))‖ ≤
              C * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)

/-- **Grenié–Molteni + ERH (eq. (6.4))**: uniform prime ideal theorem for Galois number fields.
Here `ψ_K(x) = ∑_{N(P)^j ≤ x} log N(P)` is parameterized abstractly over any finite Galois
number field `K` of degree `n_K` and discriminant `Δ_K`, matching Lemma 6.1 directly. -/
def HasPrimeIdealBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (x : ℝ), 100 ≤ x →
      let nK : ℕ := Module.finrank ℚ K
      let ΔK : ℕ := (NumberField.discr K).natAbs
      let splitSum : ℝ :=
        ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime,
          if (∀ P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
              P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
              P.asIdeal.inertiaDeg ℤ = 1 ∧ P.asIdeal.ramificationIdx ℤ = 1)
          then Real.log p else 0
      |splitSum - x / (nK : ℝ)| ≤
        C * Real.sqrt x * (Real.log x * Real.log (max 2 (ΔK : ℝ)) / (nK : ℝ) + (Real.log x) ^ 2)

/-- **Classical Mertens estimates (eq. (3.1)) and PNT modulo 4**:
1. `∑_{ℓ ≤ z} log ℓ / (ℓ - 1) = log z + O(1)`,
2. `∑_{ℓ ≤ z} 1 / ℓ = log log z + c_M + O(1 / log z)`,
3. `∑_{ℓ ≤ z, ℓ ≡ 1 [MOD 4]} 1 / ℓ = (1/2) log log z + c₁ + O(1 / log z)`,
4. `π(x) = (1 + o(1)) x / log x`. -/
def HasPNTAndMertens : Prop :=
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ z : ℝ, 2 ≤ z →
    |(∑ ℓ ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, Real.log ℓ / ((ℓ : ℝ) - 1)) -
      Real.log z| ≤ C₁) ∧
  (∃ cM C₂ : ℝ, 0 < C₂ ∧ ∀ z : ℝ, 3 ≤ z →
    |(∑ ℓ ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
      (Real.log (Real.log z) + cM)| ≤ C₂ / Real.log z) ∧
  (∃ c₁ C₃ : ℝ, 0 < C₃ ∧ ∀ z : ℝ, 3 ≤ z →
    |(∑ ℓ ∈ ((Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
        (1 : ℝ) / (ℓ : ℝ)) -
      ((1 / 2 : ℝ) * Real.log (Real.log z) + c₁)| ≤ C₃ / Real.log z) ∧
  (∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 10 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |((((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ) / (x / Real.log x)) - 1| ≤ ε)

/-! ### Frobenius conjugacy classes and Bach–Sorenson / Serre Chebotarev input (Section 9.2) -/

private lemma gal_smulCommClass (E : Type) [Field E] [NumberField E] :
    letI := IsIntegralClosure.MulSemiringAction ℤ ℚ E (NumberField.RingOfIntegers E)
    SMulCommClass (E ≃ₐ[ℚ] E) ℤ (NumberField.RingOfIntegers E) := by
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ E (NumberField.RingOfIntegers E)
  refine ⟨fun σ z x => ?_⟩
  change (galRestrict ℤ ℚ E (NumberField.RingOfIntegers E) σ) (z • x) =
    z • (galRestrict ℤ ℚ E (NumberField.RingOfIntegers E) σ) x
  exact map_zsmul _ z x

/-- Every rational prime `p` has a prime ideal `Q` of `𝓞 E` lying over `(p)` with finite residue field. -/
lemma exists_prime_over_natPrime (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) :
    ∃ Q : Ideal (NumberField.RingOfIntegers E),
      Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      Finite (NumberField.RingOfIntegers E ⧸ Q) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  haveI hP_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  have hP_ne : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Int.natCast_ne_zero.mpr hp.ne_zero
  obtain ⟨Q, hQ_max, hQ_over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := NumberField.RingOfIntegers E)
      (Ideal.span {(p : ℤ)})
      (by
        change RingHom.ker (algebraMap ℤ (NumberField.RingOfIntegers E)) ≤ _
        rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ _)]
        exact bot_le)
  haveI : Q.IsPrime := hQ_max.isPrime
  haveI hQ_lo : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQ_over.symm⟩
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne Q
  have hfin : Finite (NumberField.RingOfIntegers E ⧸ Q) := by
    have hne : Ideal.absNorm Q ≠ 0 := by
      rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hQ_ne
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hne
    exact Nat.finite_of_card_ne_zero hne
  exact ⟨Q, hQ_max.isPrime, hQ_lo, hfin⟩

/-- The Frobenius conjugacy class `Frob_p ∈ ConjClasses (E ≃ₐ[ℚ] E)` of a prime `p`
in a finite Galois number field `E / ℚ` (independent of the choice of prime `Q ∣ p` in `𝓞 E`
by `isConj_arithFrobAt`). -/
def frobClass (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ) :
    ConjClasses (E ≃ₐ[ℚ] E) :=
  if hp : p.Prime then
    letI := IsIntegralClosure.MulSemiringAction ℤ ℚ E (NumberField.RingOfIntegers E)
    haveI := gal_smulCommClass E
    haveI := Algebra.isInvariant_of_isGalois ℤ ℚ E (NumberField.RingOfIntegers E)
    let h := exists_prime_over_natPrime E hp
    haveI : h.choose.IsPrime := h.choose_spec.1
    haveI : Finite (NumberField.RingOfIntegers E ⧸ h.choose) := h.choose_spec.2.2
    ConjClasses.mk (arithFrobAt ℤ (E ≃ₐ[ℚ] E) h.choose)
  else ConjClasses.mk 1

/-- For any prime `p` and any representative `σ : E ≃ₐ[ℚ] E` of `frobClass E p`,
there exists a prime ideal `Q ∣ p` in `𝓞 E` with finite residue field at which `σ`
is an arithmetic Frobenius element. -/
theorem exists_prime_arithFrob_of_frobClass_eq_mk
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} (hp : p.Prime) {σ : E ≃ₐ[ℚ] E} (heq : frobClass E p = ConjClasses.mk σ) :
    letI := IsIntegralClosure.MulSemiringAction ℤ ℚ E (NumberField.RingOfIntegers E)
    ∃ Q : Ideal (NumberField.RingOfIntegers E),
      Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      Finite (NumberField.RingOfIntegers E ⧸ Q) ∧
      IsArithFrobAt ℤ σ Q := by
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ E (NumberField.RingOfIntegers E)
  haveI := gal_smulCommClass E
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ E (NumberField.RingOfIntegers E)
  set h := exists_prime_over_natPrime E hp
  set Q₀ := h.choose
  haveI hQ₀_pr : Q₀.IsPrime := h.choose_spec.1
  haveI hQ₀_over : Q₀.LiesOver (Ideal.span {(p : ℤ)}) := h.choose_spec.2.1
  haveI hQ₀_fin : Finite (NumberField.RingOfIntegers E ⧸ Q₀) := h.choose_spec.2.2
  have heq' : ConjClasses.mk (arithFrobAt ℤ (E ≃ₐ[ℚ] E) Q₀) = ConjClasses.mk σ := by
    simpa only [frobClass, dif_pos hp] using heq
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq')
  open scoped Pointwise in
  refine ⟨τ • Q₀, ?_, ?_, ?_, ?_⟩
  · rw [Ideal.pointwise_smul_eq_comap]
    exact hQ₀_pr.comap _
  · constructor
    rw [hQ₀_over.over]
    rw [Ideal.pointwise_smul_eq_comap]
    ext z
    simp only [Ideal.under, Ideal.mem_comap]
    have hcomm : (MulSemiringAction.toAlgEquiv ℤ (NumberField.RingOfIntegers E) τ).symm
        (algebraMap ℤ (NumberField.RingOfIntegers E) z) =
        algebraMap ℤ (NumberField.RingOfIntegers E) z :=
      (MulSemiringAction.toAlgEquiv ℤ (NumberField.RingOfIntegers E) τ).symm.commutes z
    have hcomm' : ((MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (NumberField.RingOfIntegers E) τ).symm
        (algebraMap ℤ (NumberField.RingOfIntegers E) z)) =
        algebraMap ℤ (NumberField.RingOfIntegers E) z := hcomm
    rw [hcomm']
  · let hequiv := MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (NumberField.RingOfIntegers E) τ
    have hmap : Ideal.map hequiv.toRingHom Q₀ = τ • Q₀ := (Ideal.pointwise_smul_def (a := τ) Q₀).symm
    have hq := Ideal.quotientEquiv Q₀ (τ • Q₀) hequiv hmap.symm
    exact Finite.of_equiv (NumberField.RingOfIntegers E ⧸ Q₀) hq.toEquiv
  · rw [← hτ]
    exact (IsArithFrobAt.arithFrobAt ℤ (E ≃ₐ[ℚ] E) Q₀).conj τ

/-- The number of Frobenius conjugacy classes of a finite Galois number field `E / ℚ` is at most
`[E : ℚ]`. -/
lemma card_conjClasses_gal_le (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    Fintype.card (ConjClasses (E ≃ₐ[ℚ] E)) ≤ Module.finrank ℚ E := by
  have hsurj : Function.Surjective (ConjClasses.mk : (E ≃ₐ[ℚ] E) → ConjClasses (E ≃ₐ[ℚ] E)) :=
    fun c => Quotient.inductionOn c fun g => ⟨g, rfl⟩
  calc Fintype.card (ConjClasses (E ≃ₐ[ℚ] E))
      ≤ Fintype.card (E ≃ₐ[ℚ] E) := Fintype.card_le_of_surjective _ hsurj
    _ = Nat.card (E ≃ₐ[ℚ] E) := (Nat.card_eq_fintype_card).symm
    _ = Module.finrank ℚ E := IsGalois.card_aut_eq_finrank ℚ E

/-- **Section 9.2 Chebotarev prime input (`HasChebotarevPrime`)**:
Combines Kronecker–Weber (conductor `f ∣ 2 u_E P_E` of the maximal abelian subextension of
`E / ℚ`, eq. (9.3)), Serre's discriminant bound [Prop. 5], and Bach–Sorenson [Thm. 5.1] + ERH:
for any finite Galois number field `E / ℚ` (`u_E = [E : ℚ]`, `P_E = ∏_{ℓ ∣ Δ_E} ℓ`),
there exists `0 < f ∣ 2 u_E P_E` such that for any modulus `D' ≥ 3`, any unit residue
`b' mod D'`, and any unramified prime `p_ref` (`p_ref ∤ Δ_E`) satisfying the compatibility
condition `p_ref ≡ b' [MOD gcd f D']`, there exists an unramified prime `p₀` with
`p₀ ≡ b' [MOD D']`, `frobClass E p₀ = frobClass E p_ref`, and
`log p₀ ≤ C_ch * (log (max 2 u_E) + log (max 2 D') + log (max 2 P_E))`. -/
def HasChebotarevPrime : Prop :=
  ∃ C_ch : ℝ, 0 < C_ch ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
      let uE : ℕ := Module.finrank ℚ E
      let PE : ℕ := ((NumberField.discr E).natAbs.primeFactors).prod id
      ∃ f : ℕ, 0 < f ∧ f ∣ 2 * uE * PE ∧
        ∀ (D' b' p_ref : ℕ), 3 ≤ D' → Nat.Coprime b' D' →
          p_ref.Prime → ¬ p_ref ∣ (NumberField.discr E).natAbs →
          p_ref ≡ b' [MOD Nat.gcd f D'] →
          ∃ p₀ : ℕ, p₀.Prime ∧ ¬ p₀ ∣ (NumberField.discr E).natAbs ∧
            p₀ ≡ b' [MOD D'] ∧
            frobClass E p₀ = frobClass E p_ref ∧
            Real.log (p₀ : ℝ) ≤
              C_ch * (Real.log (max 2 (uE : ℝ)) + Real.log (max 2 (D' : ℝ)) +
                Real.log (max 2 (PE : ℝ)))

/-- Bundled external analytic inputs cited in Sections 3, 6, and 9 of the manuscript.
No custom Lean `axiom`s are declared; downstream Tier B theorems take `AnalyticInputs`
as an explicit hypothesis. -/
structure AnalyticInputs : Prop where
  dirichletChar : HasDirichletCharBound
  smoothMass : HasSmoothMass
  hughes : HasHughesComparison
  primeIdeal : HasPrimeIdealBound
  chebotarev : HasChebotarevPrime
  pntMertens : HasPNTAndMertens

/-! ### Part 2: Unconditional telescoping Euler products (Lemmas 3.3 & 3.4) -/

/-- Exact telescoping identity `∏_{j=4}^{n+3} (1 - 1/j^2) = (3/4) * ((n+4)/(n+3))`
(used in Lemma 3.3 to bound the remaining Euler product below by `3/4`). -/
theorem prod_one_sub_inv_sq_eq (n : ℕ) :
    ∏ j ∈ Finset.Ico 4 (n + 4), (1 - (1 : ℝ) / (j : ℝ) ^ 2) =
      (3 / 4 : ℝ) * (((n : ℝ) + 4) / ((n : ℝ) + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 4 = (n + 4) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : 4 ≤ n + 4), ih]
    push_cast
    have h1 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

/-- **Lemma 3.3 Euler lower bound**: for every `N`, `3/4 ≤ ∏_{j ∈ Ico 4 N} (1 - 1/j^2)`. -/
theorem prod_one_sub_inv_sq_ge (N : ℕ) :
    (3 / 4 : ℝ) ≤ ∏ j ∈ Finset.Ico 4 N, (1 - (1 : ℝ) / (j : ℝ) ^ 2) := by
  by_cases hN : N ≤ 4
  · rw [Finset.Ico_eq_empty (by omega)]; norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
    rw [prod_one_sub_inv_sq_eq]
    have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 4) / ((n : ℝ) + 3) := (one_le_div hpos).mpr (by linarith)
    linarith

/-- For any finite set `S` of primes `≥ 5`, `∏_{ℓ ∈ S} (1 - 1/(ℓ - 1)) * (ℓ / (ℓ - 1)) ≥ 3/4`
(since `(ℓ / (ℓ - 1)) * (1 - 1 / (ℓ - 1)) = 1 - 1 / (ℓ - 1)^2` and `ℓ - 1 ≥ 4`!). -/
theorem prod_prime_presieve_ge (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 5 ≤ ℓ) :
    (3 / 4 : ℝ) ≤ ∏ ℓ ∈ S, ((ℓ : ℝ) / ((ℓ : ℝ) - 1) * (1 - 1 / ((ℓ : ℝ) - 1))) := by
  have hterm : ∀ ℓ ∈ S,
      ((ℓ : ℝ) / ((ℓ : ℝ) - 1) * (1 - 1 / ((ℓ : ℝ) - 1))) =
        1 - 1 / ((ℓ - 1 : ℕ) : ℝ) ^ 2 := by
    intro ℓ hℓ
    have h5 := hS ℓ hℓ
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ ℓ)
    rw [hcast]
    have hne : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5
      linarith
    field_simp [hne]
    ring
  rw [Finset.prod_congr rfl hterm]
  let N := S.sup id + 1
  have hsub : S.image (fun x : ℕ => x - 1) ⊆ Finset.Ico 4 N := by
    intro j hj
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hj
    have h5 := hS ℓ hℓ
    have hle : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
    rw [Finset.mem_Ico]
    omega
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (S : Set ℕ) := by
    intro a ha b hb hab
    have := hS a ha; have := hS b hb; dsimp only at hab; omega
  have heq_img : ∏ ℓ ∈ S, (1 - (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ^ 2) =
      ∏ j ∈ S.image (fun x : ℕ => x - 1), (1 - (1 : ℝ) / (j : ℝ) ^ 2) :=
    (Finset.prod_image (f := fun j : ℕ => 1 - (1 : ℝ) / (j : ℝ) ^ 2) hinj).symm
  rw [heq_img]
  have hle_one : ∀ j ∈ Finset.Ico 4 N, (0 : ℝ) ≤ 1 - 1 / (j : ℝ) ^ 2 ∧
      1 - (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 := by
    intro j hj
    have hj4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
    exact ⟨by rw [sub_nonneg]; exact (div_le_one hpos).mpr hsq,
      sub_le_self _ (by positivity)⟩
  have hprod_le : ∏ j ∈ Finset.Ico 4 N, (1 - (1 : ℝ) / (j : ℝ) ^ 2) ≤
      ∏ j ∈ S.image (fun x : ℕ => x - 1), (1 - (1 : ℝ) / (j : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_le1 : ∏ j ∈ Finset.Ico 4 N \ S.image (fun x : ℕ => x - 1), (1 - (1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 :=
      Finset.prod_le_one (fun j hj => (hle_one j (Finset.mem_sdiff.mp hj).1).1)
        (fun j hj => (hle_one j (Finset.mem_sdiff.mp hj).1).2)
    have himg_nn : 0 ≤ ∏ j ∈ S.image (fun x : ℕ => x - 1), (1 - (1 : ℝ) / (j : ℝ) ^ 2) :=
      Finset.prod_nonneg (fun j hj => (hle_one j (hsub hj)).1)
    nlinarith
  exact (prod_one_sub_inv_sq_ge N).trans hprod_le

/-- Exact telescoping identity `∏_{j=5}^{n+4} (j - 1)^2 / (j * (j - 2)) = (4/3) * ((n+3)/(n+4))`
(used in Lemma 3.4, eq. (3.13), to bound `∑_e c(e)/e ≤ 4/3`). -/
theorem prod_cost_euler_eq (n : ℕ) :
    ∏ j ∈ Finset.Ico 5 (n + 5), (((j : ℝ) - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) - 2))) =
      (4 / 3 : ℝ) * (((n : ℝ) + 3) / ((n : ℝ) + 4)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 5 = (n + 5) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : 5 ≤ n + 5), ih]
    push_cast
    have h1 : (n : ℝ) + 5 - 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (n : ℝ) + 4 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 5 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring

/-- **Lemma 3.4 eq. (3.13) Euler upper bound**: for any finite set `S` of primes `≥ 5`,
`∏_{ℓ ∈ S} (1 + 1 / (ℓ * (ℓ - 2))) ≤ 4/3`. -/
theorem prod_cost_euler_le (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 5 ≤ ℓ) :
    ∏ ℓ ∈ S, (1 + (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) ≤ 4 / 3 := by
  have hterm : ∀ ℓ ∈ S,
      (1 + (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) =
        (((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) := by
    intro ℓ hℓ
    have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS ℓ hℓ
    have hne1 : (ℓ : ℝ) ≠ 0 := by linarith
    have hne2 : (ℓ : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  rw [Finset.prod_congr rfl hterm]
  let N := max 5 (S.sup id + 1)
  have hsub : S ⊆ Finset.Ico 5 N := by
    intro ℓ hℓ
    have h5 := hS ℓ hℓ
    have hle : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
    rw [Finset.mem_Ico]
    omega
  have hge_one : ∀ j ∈ Finset.Ico 5 N,
      (1 : ℝ) ≤ ((j : ℝ) - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) - 2)) := by
    intro j hj
    have hj5 : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 2) := by nlinarith
    rw [one_le_div hpos]
    nlinarith
  have hle_full : ∏ j ∈ S, (((j : ℝ) - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) - 2))) ≤
      ∏ j ∈ Finset.Ico 5 N, (((j : ℝ) - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) - 2))) := by
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_ge1 : (1 : ℝ) ≤
        ∏ j ∈ Finset.Ico 5 N \ S, (((j : ℝ) - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) - 2))) := by
      simpa using Finset.prod_le_prod (s := Finset.Ico 5 N \ S) (f := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun j hj => hge_one j (Finset.mem_sdiff.mp hj).1)
    have hS_nn : 0 ≤ ∏ j ∈ S, (((j : ℝ) - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) - 2))) :=
      Finset.prod_nonneg (fun j hj => (zero_le_one.trans (hge_one j (hsub hj))))
    nlinarith
  refine hle_full.trans ?_
  obtain ⟨n, hn⟩ : ∃ n, N = n + 5 := ⟨N - 5, by omega⟩
  rw [hn, prod_cost_euler_eq]
  have hpos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hle1 : ((n : ℝ) + 3) / ((n : ℝ) + 4) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  linarith

/-! ### Part 3: Harmonic–Euler–logarithm inequality and eq. (3.10) -/

/-- Elementary integral comparison: `log (N + 1) ≤ ∑_{n=1}^N 1/n`. -/
theorem log_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstep : Real.log (((N + 1 : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤
        1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.log_div (by positivity : (N : ℝ) + 1 + 1 ≠ 0) hpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1 + 1) hpos)
      have h2 : ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by
        field_simp [hpos.ne']; ring
      linarith
    linarith

/-- Euler product lower bound: `∑_{n=1}^N 1/n ≤ ∏_{p ≤ N, p prime} (1 - 1/p)⁻¹`. -/
theorem harmonic_le_prod_prime_inv (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  classical
  set P := (Finset.range (N + 1)).filter Nat.Prime
  -- Geometric sum bound: ∑_{k=0}^N (1/p)^k ≤ (1 - 1/p)⁻¹ for every prime p
  have hgeom : ∀ p ∈ P,
      ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
    rw [geom_sum_eq hlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos]
    have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by positivity
    rw [inv_mul_cancel₀ hpos.ne']
    linarith
  have hprod_le :
      ∏ p ∈ P, (∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ k) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
  refine le_trans ?_ hprod_le
  -- Expand ∏_{p ∈ P} ∑_{k ≤ N} p^{-k} = ∑_{e : P → range (N+1)} ∏_{p ∈ P} p^{-e p}
  rw [Finset.prod_sum]
  -- Embed Icc 1 N into P.pi (fun _ => range (N + 1)) via n ↦ (p ↦ n.factorization p)
  let emb : ℕ → (∀ p ∈ P, ℕ) := fun n p _ => n.factorization p
  have hemb_mem : ∀ n ∈ Finset.Icc 1 N, emb n ∈ P.pi (fun _ => Finset.range (N + 1)) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    have h1 := (Finset.mem_Icc.mp hn).1
    have hN := (Finset.mem_Icc.mp hn).2
    have hpr := (Finset.mem_filter.mp hp).2
    have hlt : n.factorization p < n := by
      calc n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self (n := n.factorization p)
        _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hpr.two_le _
        _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    dsimp only [emb]; omega
  have hemb_val : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℝ) / (n : ℝ) = ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (emb n p.1 p.2) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using h.symm
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    have hprod_eq : n = ∏ p ∈ P, p ^ (n.factorization p) := by
      conv_lhs => rw [hfac]
      refine Finset.prod_subset hsub fun p _ hnot => ?_
      have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
      rw [h0, pow_zero]
    calc (1 : ℝ) / (n : ℝ)
        = (∏ p ∈ P, ((p : ℝ) ^ (n.factorization p)))⁻¹ := by
          conv_lhs => rw [one_div, hprod_eq]
          push_cast; rfl
      _ = ∏ p ∈ P, ((p : ℝ) ^ (n.factorization p))⁻¹ := by rw [Finset.prod_inv_distrib]
      _ = ∏ p ∈ P, ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [one_div, inv_pow]
      _ = ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (emb n p.1 p.2) := by
          rw [Finset.prod_attach P (fun p => ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p))]
  have hemb_inj : Set.InjOn emb (Finset.Icc 1 N : Set ℕ) := by
    intro a ha b hb hab
    have ha1 := (Finset.mem_Icc.mp ha).1
    have haN := (Finset.mem_Icc.mp ha).2
    have hb1 := (Finset.mem_Icc.mp hb).1
    have hbN := (Finset.mem_Icc.mp hb).2
    have hfac_eq : a.factorization = b.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun (congrFun hab p) hp
      · have hnotA : p ∉ a.primeFactors := fun h => hp (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h); omega),
            Nat.prime_of_mem_primeFactors h⟩)
        have hnotB : p ∉ b.primeFactors := fun h => hp (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h); omega),
            Nat.prime_of_mem_primeFactors h⟩)
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnotA),
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnotB)]
    exact Nat.eq_of_factorization_eq (by omega) (by omega) (fun p => congrFun (congrArg DFunLike.coe hfac_eq) p)
  calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
      = ∑ n ∈ Finset.Icc 1 N, ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (emb n p.1 p.2) :=
        Finset.sum_congr rfl hemb_val
    _ = ∑ e ∈ (Finset.Icc 1 N).image emb, ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p.1 p.2) :=
        (Finset.sum_image (f := fun e : ∀ p ∈ P, ℕ =>
          ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p.1 p.2)) hemb_inj).symm
    _ ≤ ∑ e ∈ P.pi (fun _ => Finset.range (N + 1)),
          ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p.1 p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        intro e he
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
        exact hemb_mem n hn

/-- **Eq. (3.10) prime-product bound**: for `z ≥ 2` and `D ≥ 1`, letting
`L = {ℓ ≤ z : ℓ prime ∧ ¬ ℓ ∣ D}` and `g ℓ = 1 / (ℓ - 1)`, we have
`∏_{ℓ ∈ L} (1 - g ℓ) ≤ D / (φ(D) * log z)` (when all prime factors of `D` are `≤ z`). -/
theorem selberg_prod_log_bound {D : ℕ} (hD : 0 < D) {z : ℝ} (hz : 2 ≤ z)
    (hD_le : ∀ ℓ ∈ D.primeFactors, (ℓ : ℝ) ≤ z) :
    let L := ((Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ¬ ℓ ∣ D)
    ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) ≤ (D : ℝ) / ((D.totient : ℝ) * Real.log z) := by
  intro L
  set P := (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime
  have hDsub : D.primeFactors ⊆ P := by
    intro ℓ hℓ
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    have hle := hD_le ℓ hℓ
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpr⟩
    have : ℓ ≤ ⌊z⌋₊ := Nat.le_floor hle
    omega
  have hLsdiff : L = P \ D.primeFactors := by
    ext ℓ
    simp only [L, P, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hr, hp⟩, hnd⟩
      exact ⟨⟨hr, hp⟩, fun h => hnd h.2.1⟩
    · rintro ⟨⟨hr, hp⟩, hnot⟩
      exact ⟨⟨hr, hp⟩, fun hd => hnot ⟨hp, hd, hD.ne'⟩⟩
  -- Step 1: ∏_{ℓ ∈ L} (1 - 1/(ℓ - 1)) ≤ ∏_{ℓ ∈ L} (1 - 1/ℓ)
  have hle_p : ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) ≤ ∏ ℓ ∈ L, (1 - (1 : ℝ) / (ℓ : ℝ)) := by
    refine Finset.prod_le_prod (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_)
    · have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2.two_le
      have h1 : (1 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
      rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr h1
    · have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2.two_le
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  -- Step 2: (φ(D) / D) = ∏_{ℓ ∈ D.primeFactors} (1 - 1/ℓ)
  have htot : ((D.totient : ℝ) / (D : ℝ)) = ∏ ℓ ∈ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors D
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hR : (D.totient : ℝ) = (D : ℝ) * ∏ ℓ ∈ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) := by
      have hq : (D.totient : ℚ) = (D : ℚ) * ∏ ℓ ∈ D.primeFactors, (1 - (1 : ℚ) / (ℓ : ℚ)) := by
        simpa [one_sub_div] using h
      have hcast := congrArg (Rat.cast (K := ℝ)) hq
      simpa using hcast
    rw [hR, mul_div_cancel_left₀ _ hD0]
  -- Step 3: ∏_{ℓ ∈ P} (1 - 1/ℓ) ≤ 1 / log z
  have hlog_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog_le : Real.log z ≤ ∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ))⁻¹ := by
    have h1 : Real.log z ≤ Real.log ((⌊z⌋₊ : ℝ) + 1) :=
      Real.log_le_log (by linarith) (Nat.lt_floor_add_one z).le
    exact (h1.trans (log_le_harmonic ⌊z⌋₊)).trans (harmonic_le_prod_prime_inv ⌊z⌋₊)
  have hP_pos : 0 < ∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ)) :=
    Finset.prod_pos fun ℓ hℓ => by
      have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2.two_le
      have : (1 : ℝ) / (ℓ : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
  have hP_le : ∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ)) ≤ 1 / Real.log z := by
    rw [Finset.prod_inv_distrib] at hlog_le
    rw [le_div_iff₀ hlog_pos]
    have := mul_le_mul_of_nonneg_left hlog_le hP_pos.le
    rwa [mul_inv_cancel₀ hP_pos.ne'] at this
  have hφ_pos : (0 : ℝ) < (D.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine hle_p.trans ?_
  rw [hLsdiff]
  have hsplit : (∏ ℓ ∈ P \ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ))) *
      (∏ ℓ ∈ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ))) = ∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ)) :=
    Finset.prod_sdiff hDsub
  rw [← htot] at hsplit
  have hdiv : ∏ ℓ ∈ P \ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) =
      (∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ))) * ((D : ℝ) / (D.totient : ℝ)) := by
    have hne : (D.totient : ℝ) / (D : ℝ) ≠ 0 := div_ne_zero hφ_pos.ne' hD_pos.ne'
    calc ∏ ℓ ∈ P \ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ))
        = (∏ ℓ ∈ P \ D.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ))) *
            ((D.totient : ℝ) / (D : ℝ)) * ((D : ℝ) / (D.totient : ℝ)) := by
            field_simp [hφ_pos.ne', hD_pos.ne']
      _ = (∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ))) * ((D : ℝ) / (D.totient : ℝ)) := by rw [hsplit]
  rw [hdiv]
  calc (∏ ℓ ∈ P, (1 - (1 : ℝ) / (ℓ : ℝ))) * ((D : ℝ) / (D.totient : ℝ))
      ≤ (1 / Real.log z) * ((D : ℝ) / (D.totient : ℝ)) :=
        mul_le_mul_of_nonneg_right hP_le (div_nonneg hD_pos.le hφ_pos.le)
    _ = (D : ℝ) / ((D.totient : ℝ) * Real.log z) := by ring

/-! ### Part 4: Two-sided conditioned Selberg sieve bound (eq. (3.11)) -/

/-- **Eq. (3.11) (two-sided conditioning for the Selberg sieve `P^2`)**:
for any finite ground set `s`, probabilities `g : ι → [0, 1)`, downward-closed family
`B ⊆ s.powerset` (with `∅ ∈ B`), and subset `J ⊆ s`, conditioning the auxiliary Bernoulli
space on `I_i = 0` for all `i ∈ J` (i.e. summing over `t ⊆ s \ J` with law `sieveMass (s \ J) g`)
satisfies both:
`∏_{i ∈ J} (1 - g i) ≤ G * E[P^2 | I_J = 0] ≤ ∏_{i ∈ J} (1 - g i)⁻¹`. -/
theorem sieve_conditioned_two_sided {ι : Type*} [DecidableEq ι]
    {s J : Finset ι} (hJs : J ⊆ s) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset) (hB0 : ∅ ∈ B)
    (hdown : ∀ r ∈ B, r \ J ∈ B) :
    let G := sieveNormalizer B g
    let P := fun t => (∑ r ∈ B, sieveTerm g r t) / G
    let E_cond := ∑ t ∈ (s \ J).powerset, sieveMass (s \ J) g t * (P t) ^ 2
    ∏ i ∈ J, (1 - g i) ≤ G * E_cond ∧ G * E_cond ≤ (∏ i ∈ J, (1 - g i))⁻¹ := by
  intro G P E_cond
  have h1g_pos : ∀ i ∈ s, 0 < 1 - g i := fun i hi => sub_pos.mpr (hg i hi).2
  have hb_nn : ∀ i ∈ s, 0 ≤ sieveOdds g i := fun i hi =>
    div_nonneg (hg i hi).1 (h1g_pos i hi).le
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) ≤ G := by
      have h := Finset.single_le_sum (s := B) (f := fun r => ∏ i ∈ r, sieveOdds g i)
        (fun r hr => Finset.prod_nonneg fun i hi => hb_nn i (mem_powerset.mp (hB hr) hi)) hB0
      simpa [G, sieveNormalizer] using h
    linarith
  have hJ_pos : 0 < ∏ i ∈ J, (1 - g i) := Finset.prod_pos fun i hi => h1g_pos i (hJs hi)
  -- Key identity: for t ⊆ s \ J, sieveMass s g t = (∏_{i ∈ J} (1 - g i)) * sieveMass (s \ J) g t
  have hmass_split : ∀ t ∈ (s \ J).powerset,
      sieveMass s g t = (∏ i ∈ J, (1 - g i)) * sieveMass (s \ J) g t := by
    intro t ht
    have hts : t ⊆ s \ J := mem_powerset.mp ht
    unfold sieveMass
    rw [← Finset.prod_sdiff hJs, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hni : i ∉ t := fun hit => (mem_sdiff.mp (hts hit)).2 hi
    simp [hni]
  -- Upper bound: G * E_cond ≤ (∏_{i ∈ J} (1 - g i))⁻¹
  have hupper : G * E_cond ≤ (∏ i ∈ J, (1 - g i))⁻¹ := by
    rw [← one_div, le_div_iff₀ hJ_pos]
    have hsub : (s \ J).powerset ⊆ s.powerset := Finset.powerset_mono.mpr sdiff_subset
    have h1 : (∏ i ∈ J, (1 - g i)) * E_cond ≤ ∑ t ∈ s.powerset, sieveMass s g t * (P t) ^ 2 := by
      dsimp only [E_cond]
      rw [Finset.mul_sum]
      calc ∑ t ∈ (s \ J).powerset, (∏ i ∈ J, (1 - g i)) * (sieveMass (s \ J) g t * (P t) ^ 2)
          = ∑ t ∈ (s \ J).powerset, sieveMass s g t * (P t) ^ 2 :=
            Finset.sum_congr rfl fun t ht => by rw [← mul_assoc, ← hmass_split t ht]
        _ ≤ ∑ t ∈ s.powerset, sieveMass s g t * (P t) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
              mul_nonneg (sieve_mass_nonneg hg t) (sq_nonneg _)
    have h2 : ∑ t ∈ s.powerset, sieveMass s g t * (P t) ^ 2 = G⁻¹ := by
      simp only [P, div_pow, ← mul_div_assoc, ← Finset.sum_div]
      rw [sieve_second_moment hg hB]
      change G / G ^ 2 = G⁻¹
      field_simp [hG_pos.ne']
    have h3 : (G * E_cond) * (∏ i ∈ J, (1 - g i)) = G * ((∏ i ∈ J, (1 - g i)) * E_cond) := by ring
    rw [h3]
    calc G * ((∏ i ∈ J, (1 - g i)) * E_cond)
        ≤ G * G⁻¹ := mul_le_mul_of_nonneg_left (h1.trans h2.le) hG_pos.le
      _ = 1 := mul_inv_cancel₀ hG_pos.ne'
  -- Lower bound: expand ∑_{r ∈ B} sieveTerm g r t in orthogonal basis on s \ J!
  have hlower : ∏ i ∈ J, (1 - g i) ≤ G * E_cond := by
    let B0 : Finset (Finset ι) := B.filter (fun r => Disjoint r J)
    let G0 : ℝ := sieveNormalizer B0 g
    -- Coefficient c K = ∑_{r ∈ B, r \ J = K} ∏_{i ∈ r ∩ J} sieveOdds g i
    let c (K : Finset ι) : ℝ :=
      ∑ r ∈ B.filter (fun r => r \ J = K), ∏ i ∈ r ∩ J, sieveOdds g i
    have hterm_split : ∀ t ∈ (s \ J).powerset,
        ∑ r ∈ B, sieveTerm g r t =
          ∑ K ∈ (s \ J).powerset, c K * sieveTerm g K t := by
      intro t ht
      have hts : t ⊆ s \ J := mem_powerset.mp ht
      have hmap : ∀ r ∈ B, r \ J ∈ (s \ J).powerset := fun r hr =>
        mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (hB hr)) (Subset.refl J))
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun K _ => ?_
      dsimp only [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrK : r \ J = K := (mem_filter.mp hr).2
      unfold sieveTerm
      have hunion : (r ∩ J) ∪ (r \ J) = r := by
        ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hdis : Disjoint (r ∩ J) (r \ J) :=
        disjoint_left.mpr fun i hi1 hi2 => (mem_sdiff.mp hi2).2 (mem_inter.mp hi1).2
      conv_lhs => rw [← hunion, Finset.prod_union hdis]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hni : i ∉ t := fun hit => (mem_sdiff.mp (hts hit)).2 (mem_inter.mp hi).2
        simp [hni]
      · rw [hrK]
    -- Orthogonality on s \ J: G^2 * E_cond = ∑_{K ⊆ s \ J} (c K)^2 * ∏_{i ∈ K} sieveOdds g i
    have hG2E : G ^ 2 * E_cond =
        ∑ K ∈ (s \ J).powerset, (c K) ^ 2 * ∏ i ∈ K, sieveOdds g i := by
      have hg' : ∀ i ∈ s \ J, 0 ≤ g i ∧ g i < 1 := fun i hi => hg i (mem_sdiff.mp hi).1
      have hsq_exp : ∀ t : Finset ι,
          (∑ K ∈ (s \ J).powerset, c K * sieveTerm g K t) ^ 2 =
            ∑ K ∈ (s \ J).powerset, ∑ L ∈ (s \ J).powerset,
              (c K * c L) * (sieveTerm g K t * sieveTerm g L t) := fun t => by
        rw [pow_two, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => by ring
      calc G ^ 2 * E_cond
          = ∑ t ∈ (s \ J).powerset, sieveMass (s \ J) g t * (∑ r ∈ B, sieveTerm g r t) ^ 2 := by
            dsimp only [E_cond, P]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [div_pow]; field_simp [hG_pos.ne']
        _ = ∑ t ∈ (s \ J).powerset,
              sieveMass (s \ J) g t * (∑ K ∈ (s \ J).powerset, c K * sieveTerm g K t) ^ 2 :=
            Finset.sum_congr rfl fun t ht => by rw [hterm_split t ht]
        _ = ∑ t ∈ (s \ J).powerset, ∑ K ∈ (s \ J).powerset, ∑ L ∈ (s \ J).powerset,
              (c K * c L) * (sieveMass (s \ J) g t * (sieveTerm g K t * sieveTerm g L t)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hsq_exp t, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun L _ => by ring
        _ = ∑ K ∈ (s \ J).powerset, ∑ L ∈ (s \ J).powerset,
              (c K * c L) * (∑ t ∈ (s \ J).powerset,
                sieveMass (s \ J) g t * (sieveTerm g K t * sieveTerm g L t)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => by rw [← Finset.mul_sum]
        _ = ∑ K ∈ (s \ J).powerset, (c K) ^ 2 * ∏ i ∈ K, sieveOdds g i := by
            refine Finset.sum_congr rfl fun K hK => ?_
            rw [Finset.sum_eq_single_of_mem K hK]
            · rw [sieve_orthogonal hg' (mem_powerset.mp hK) (mem_powerset.mp hK), if_pos rfl, sq]
            · intro L hL hLK
              rw [sieve_orthogonal hg' (mem_powerset.mp hK) (mem_powerset.mp hL),
                if_neg (Ne.symm hLK), mul_zero]
    -- For every K ∈ B0, c K ≥ 1 (since r = K is a summand with empty product 1)
    have hB0_sub : B0 ⊆ (s \ J).powerset := fun K hK => by
      obtain ⟨hKB, hdis⟩ := mem_filter.mp hK
      exact mem_powerset.mpr (subset_sdiff.mpr ⟨mem_powerset.mp (hB hKB), hdis⟩)
    have hc_ge1 : ∀ K ∈ B0, 1 ≤ c K := fun K hK => by
      obtain ⟨hKB, hdis⟩ := mem_filter.mp hK
      have hK_mem : K ∈ B.filter (fun r => r \ J = K) :=
        mem_filter.mpr ⟨hKB, sdiff_eq_self_of_disjoint hdis⟩
      have h1 := Finset.single_le_sum (s := B.filter (fun r => r \ J = K))
        (f := fun r => ∏ i ∈ r ∩ J, sieveOdds g i)
        (fun r hr => Finset.prod_nonneg fun i hi =>
          hb_nn i (mem_powerset.mp (hB (mem_filter.mp hr).1) (mem_inter.mp hi).1))
        hK_mem
      rwa [disjoint_iff_inter_eq_empty.mp hdis, Finset.prod_empty] at h1
    have hG0_le : G0 ≤ G ^ 2 * E_cond := by
      rw [hG2E]
      calc G0 = ∑ K ∈ B0, ∏ i ∈ K, sieveOdds g i := rfl
        _ ≤ ∑ K ∈ B0, (c K) ^ 2 * ∏ i ∈ K, sieveOdds g i := by
          refine Finset.sum_le_sum fun K hK => ?_
          have h1 := hc_ge1 K hK
          have hsq : 1 ≤ (c K) ^ 2 := by nlinarith
          have hnn : 0 ≤ ∏ i ∈ K, sieveOdds g i :=
            Finset.prod_nonneg fun i hi => hb_nn i (mem_powerset.mp (hB (mem_filter.mp hK).1) hi)
          exact le_mul_of_one_le_left hnn hsq
        _ ≤ ∑ K ∈ (s \ J).powerset, (c K) ^ 2 * ∏ i ∈ K, sieveOdds g i :=
          Finset.sum_le_sum_of_subset_of_nonneg hB0_sub fun K hK _ =>
            mul_nonneg (sq_nonneg _)
              (Finset.prod_nonneg fun i hi => hb_nn i (mem_sdiff.mp (mem_powerset.mp hK hi)).1)
    -- Show G ≤ G0 * ∏_{i ∈ J} (1 - g i)⁻¹ by splitting r ∈ B into (r \ J, r ∩ J)
    have hG_le : G ≤ G0 * (∏ i ∈ J, (1 - g i))⁻¹ := by
      have hprod_odds : (∏ i ∈ J, (1 - g i))⁻¹ = ∑ U ∈ J.powerset, ∏ i ∈ U, sieveOdds g i := by
        rw [← Finset.prod_one_add, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne := (h1g_pos i (hJs hi)).ne'
        unfold sieveOdds
        field_simp [hne]
        ring
      rw [hprod_odds]
      dsimp only [G, G0, sieveNormalizer]
      rw [Finset.sum_mul_sum]
      -- Inject B into B0 ×ˢ J.powerset via r ↦ (r \ J, r ∩ J)
      let splitMap : Finset ι → Finset ι × Finset ι := fun r => (r \ J, r ∩ J)
      have hsplit_mem : ∀ r ∈ B, splitMap r ∈ B0 ×ˢ J.powerset := fun r hr =>
        mem_product.mpr ⟨mem_filter.mpr ⟨hdown r hr, sdiff_disjoint⟩,
          mem_powerset.mpr inter_subset_right⟩
      have hsplit_inj : Set.InjOn splitMap (B : Set (Finset ι)) := by
        intro r₁ _ r₂ _ h
        have h1 : r₁ \ J = r₂ \ J := congrArg Prod.fst h
        have h2 : r₁ ∩ J = r₂ ∩ J := congrArg Prod.snd h
        rw [← sdiff_union_inter r₁ J, ← sdiff_union_inter r₂ J, h1, h2]
      have hsplit_val : ∀ r ∈ B,
          (∏ i ∈ r, sieveOdds g i) =
            (∏ i ∈ (splitMap r).1, sieveOdds g i) * (∏ i ∈ (splitMap r).2, sieveOdds g i) := by
        intro r _
        dsimp only [splitMap]
        rw [← Finset.prod_union (disjoint_sdiff_inter r J), sdiff_union_inter]
      calc ∑ r ∈ B, ∏ i ∈ r, sieveOdds g i
          = ∑ r ∈ B, (∏ i ∈ (splitMap r).1, sieveOdds g i) * (∏ i ∈ (splitMap r).2, sieveOdds g i) :=
            Finset.sum_congr rfl hsplit_val
        _ = ∑ p ∈ B.image splitMap, (∏ i ∈ p.1, sieveOdds g i) * (∏ i ∈ p.2, sieveOdds g i) :=
            (Finset.sum_image (f := fun p : Finset ι × Finset ι =>
              (∏ i ∈ p.1, sieveOdds g i) * (∏ i ∈ p.2, sieveOdds g i)) hsplit_inj).symm
        _ ≤ ∑ p ∈ B0 ×ˢ J.powerset, (∏ i ∈ p.1, sieveOdds g i) * (∏ i ∈ p.2, sieveOdds g i) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
            · intro p hp; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp; exact hsplit_mem r hr
            · refine mul_nonneg (Finset.prod_nonneg fun i hi => ?_)
                (Finset.prod_nonneg fun i hi => ?_)
              · exact hb_nn i (mem_powerset.mp (hB (mem_filter.mp (mem_product.mp hp).1).1) hi)
              · exact hb_nn i (hJs (mem_powerset.mp (mem_product.mp hp).2 hi))
        _ = ∑ K ∈ B0, ∑ U ∈ J.powerset, (∏ i ∈ K, sieveOdds g i) * (∏ i ∈ U, sieveOdds g i) :=
            Finset.sum_product _ _ _
    have hmul : G * (∏ i ∈ J, (1 - g i)) ≤ G0 := by
      have := mul_le_mul_of_nonneg_right hG_le hJ_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hJ_pos.ne', mul_one] at this
    have hG_final : G * (∏ i ∈ J, (1 - g i)) ≤ G * (G * E_cond) := by
      calc G * (∏ i ∈ J, (1 - g i)) ≤ G0 := hmul
        _ ≤ G ^ 2 * E_cond := hG0_le
        _ = G * (G * E_cond) := by ring
    exact le_of_mul_le_mul_left hG_final hG_pos
  exact ⟨hlower, hupper⟩

/-! ### Part 5: Exact Bonferroni alternating error bound (Lemmas 3.3 & 8.1) -/

/-- Exact alternating binomial identity: for `j ≥ 1` and `m ≥ 0`,
`∑_{k=0}^{m-1} (-1)^k C(j, k) = (-1)^(m-1) C(j - 1, m - 1)` (for `m ≥ 1`), hence
`|1_{j = 0} - ∑_{k < m} (-1)^k C(j, k)| ≤ C(j, m)`. -/
theorem alternating_choose_sum_le (j m : ℕ) :
    |(if j = 0 then (1 : ℝ) else 0) -
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose j k : ℝ)| ≤ (Nat.choose j m : ℝ) := by
  by_cases hj : j = 0
  · subst hj
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub, abs_neg]
    -- Prove exact formula by induction on m: ∑_{k < m} (-1)^k C(j'+1, k) = (-1)^(m-1) C(j', m-1) for m ≥ 1
    have hformula : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose (j' + 1) k : ℝ) =
          (-1 : ℝ) ^ n * (Nat.choose j' n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
    cases m with
    | zero => simp
    | succ n =>
      rw [hformula n, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_right _ _)

/-- **Bonferroni inclusion-exclusion truncation bound (Lemmas 3.3 & 8.1)**:
for any finite set `S`, hit subset `H ⊆ S`, and truncation order `m : ℕ`,
`|1_{H = ∅} - ∑_{A ⊆ S, |A| < m} (-1)^|A| 1_{A ⊆ H}| ≤ ∑_{A ⊆ S, |A| = m} 1_{A ⊆ H}`.
Equivalently, the bound holds with any unit-norm complex weight `z` (`‖z‖ ≤ 1`). -/
theorem bonferroni_alternating_error {ι : Type*} [DecidableEq ι]
    (S H : Finset ι) (hHS : H ⊆ S) (m : ℕ) :
    |(if H = ∅ then (1 : ℝ) else 0) -
      ∑ A ∈ S.powerset.filter (fun A => A.card < m),
        if A ⊆ H then (-1 : ℝ) ^ A.card else 0| ≤
      ∑ A ∈ S.powerset.filter (fun A => A.card = m), if A ⊆ H then (1 : ℝ) else 0 := by
  have hsum_eq : ∀ k : ℕ,
      (∑ A ∈ S.powerset.filter (fun A => A.card = k), if A ⊆ H then (1 : ℝ) else 0) =
        (Nat.choose H.card k : ℝ) := by
    intro k
    rw [← Finset.sum_filter]
    have hfilt : (S.powerset.filter (fun A => A.card = k)).filter (fun A => A ⊆ H) =
        H.powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hHS, h.2⟩, h.1⟩⟩
    rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  have hlt_eq :
      (∑ A ∈ S.powerset.filter (fun A => A.card < m), if A ⊆ H then (-1 : ℝ) ^ A.card else 0) =
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose H.card k : ℝ) := by
    have hmap : ∀ A ∈ S.powerset.filter (fun A => A.card < m), A.card ∈ Finset.range m :=
      fun A hA => Finset.mem_range.mpr (Finset.mem_filter.mp hA).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hfilt : (S.powerset.filter (fun A => A.card < m)).filter (fun A => A.card = k) =
        S.powerset.filter (fun A => A.card = k) := by
      ext A; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hk'⟩, h.2⟩⟩
    rw [hfilt, ← hsum_eq k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAk := (Finset.mem_filter.mp hA).2
    rw [hAk]; split_ifs <;> ring
  rw [hlt_eq, hsum_eq m]
  have hH0 : H = ∅ ↔ H.card = 0 := Finset.card_eq_zero.symm
  simp only [hH0]
  exact alternating_choose_sum_le H.card m

/-! ### Part 6: Multiplicative expansion of union-of-lifts sets (Lemma 3.3) -/

/-- Upper-bound valuation indicator `f_{ℓ, r}(n) = 1_{n ≠ 0 ∧ v_ℓ(n) ≤ r}` is bounded
multiplicative! -/
def valLeIndicator (ℓ r : ℕ) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ n.factorization ℓ ≤ r then 1 else 0

theorem valLeIndicator_isBoundedMult (ℓ r : ℕ) : IsBoundedMult (valLeIndicator ℓ r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [valLeIndicator]
  · intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp [valLeIndicator]
    by_cases hb : b = 0
    · subst hb; simp [valLeIndicator]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hfac : (a * b).factorization ℓ = a.factorization ℓ + b.factorization ℓ := by
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hzero : a.factorization ℓ = 0 ∨ b.factorization ℓ = 0 := by
      by_contra h
      push Not at h
      have hpr : ℓ.Prime := Nat.prime_of_mem_primeFactors
        (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h.1)
      have haℓ : ℓ ∣ a := (hpr.dvd_iff_one_le_factorization ha).mpr (by omega)
      have hbℓ : ℓ ∣ b := (hpr.dvd_iff_one_le_factorization hb).mpr (by omega)
      exact hpr.not_dvd_one ((Nat.dvd_gcd haℓ hbℓ).trans (by rw [hcop.gcd_eq_one]))
    simp only [valLeIndicator, ha, hb, hab, ne_eq, not_false_eq_true, true_and, hfac]
    rcases hzero with ha0 | hb0
    · rw [ha0, zero_add]; simp only [Nat.zero_le, ↓reduceIte, one_mul]
    · rw [hb0, add_zero]; simp only [Nat.zero_le, ↓reduceIte, mul_one]
  · intro n
    dsimp only [valLeIndicator]
    split_ifs <;> simp

/-- Exact valuation indicator `1_{n ≠ 0 ∧ v_ℓ(n) = r}` is a difference of at most two
bounded multiplicative functions (one if `r = 0`, two if `r ≥ 1`). -/
theorem valEqIndicator_expansion (ℓ r : ℕ) :
    ∃ (c : Bool → ℂ) (f : Bool → ℕ → ℂ),
      (∀ b, IsBoundedMult (f b)) ∧
      (∑ b : Bool, ‖c b‖) ≤ 2 ∧
      ∀ n : ℕ, (if n ≠ 0 ∧ n.factorization ℓ = r then (1 : ℂ) else 0) =
        ∑ b : Bool, c b * f b n := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨fun b => if b then 1 else 0, fun _ => valLeIndicator ℓ 0,
      fun _ => valLeIndicator_isBoundedMult ℓ 0, by simp, fun n => ?_⟩
    simp [valLeIndicator]
  · refine ⟨fun b => if b then 1 else -1,
      fun b => if b then valLeIndicator ℓ r else valLeIndicator ℓ (r - 1),
      fun b => by cases b <;> exact valLeIndicator_isBoundedMult ℓ _,
      by simp; norm_num, fun n => ?_⟩
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, valLeIndicator]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ne_eq, not_false_eq_true, true_and]
      by_cases h1 : n.factorization ℓ = r
      · rw [if_pos h1, if_pos h1.le, if_neg (by omega)]; ring
      · rw [if_neg h1]
        by_cases h2 : n.factorization ℓ ≤ r
        · rw [if_pos h2, if_pos (by omega)]; ring
        · rw [if_neg h2, if_neg (by omega)]; ring

/-- The `S`-free part `n ↦ n / ∏_{ℓ ∈ S} ℓ^(v_ℓ(n))` is completely multiplicative on `ℕ`,
and equals `n / g` whenever `v_ℓ(n) = v_ℓ(g)` for all `ℓ ∈ S` (with `g` supported on `S`). -/
def sFreePart (S : Finset ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else n / sPart S n

theorem sFreePart_mul (S : Finset ℕ) (a b : ℕ) :
    sFreePart S (a * b) = sFreePart S a * sFreePart S b := by
  by_cases ha : a = 0
  · subst ha; simp [sFreePart]
  by_cases hb : b = 0
  · subst hb; simp [sFreePart]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [sFreePart, ha, hb, hab, ↓reduceIte]
  have hda : sPart S a ∣ a := Williams.Progressions.sPart_dvd S ha
  have hdb : sPart S b ∣ b := Williams.Progressions.sPart_dvd S hb
  have hsp : sPart S (a * b) = sPart S a * sPart S b := by
    unfold Williams.Progressions.sPart
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]
  rw [hsp]
  have hpos : 0 < sPart S a * sPart S b :=
    Nat.mul_pos (Williams.Progressions.sPart_pos S a) (Williams.Progressions.sPart_pos S b)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (sPart S a * sPart S b) * (a * b / (sPart S a * sPart S b))
      = a * b := Nat.mul_div_cancel' (Nat.mul_dvd_mul hda hdb)
    _ = (sPart S a * (a / sPart S a)) * (sPart S b * (b / sPart S b)) := by
        rw [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb]
    _ = (sPart S a * sPart S b) * ((a / sPart S a) * (b / sPart S b)) := by ring

theorem sFreePart_one (S : Finset ℕ) : sFreePart S 1 = 1 := by
  simp [sFreePart, Williams.Progressions.sPart]

theorem sFreePart_eq_div_of_val {S : Finset ℕ} {g n : ℕ} (hg : 0 < g)
    (hgS : g.primeFactors ⊆ S) (hn : n ≠ 0)
    (hval : ∀ ℓ ∈ S, ℓ.Prime → n.factorization ℓ = g.factorization ℓ) :
    sFreePart S n = n / g := by
  simp only [sFreePart, hn, ↓reduceIte]
  congr 1
  have hprod_g : g = ∏ ℓ ∈ g.primeFactors, ℓ ^ (g.factorization ℓ) := by
    have h := Nat.prod_factorization_pow_eq_self hg.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  unfold Williams.Progressions.sPart
  have hsub : g.primeFactors ⊆ S.filter Nat.Prime := fun ℓ hℓ =>
    mem_filter.mpr ⟨hgS hℓ, Nat.prime_of_mem_primeFactors hℓ⟩
  calc ∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ (n.factorization ℓ)
      = ∏ ℓ ∈ S.filter Nat.Prime, ℓ ^ (g.factorization ℓ) :=
        Finset.prod_congr rfl fun ℓ hℓ => by rw [hval ℓ (mem_filter.mp hℓ).1 (mem_filter.mp hℓ).2]
    _ = ∏ ℓ ∈ g.primeFactors, ℓ ^ (g.factorization ℓ) := by
        symm
        refine Finset.prod_subset hsub fun ℓ _ hnot => ?_
        have h0 : g.factorization ℓ = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
        rw [h0, pow_zero]
    _ = g := hprod_g.symm

/-- Every complex Dirichlet character takes unit-norm values on units of `ZMod q`. -/
theorem dirichlet_norm_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {u : ZMod q} (hu : IsUnit u) : ‖χ u‖ = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have hpow : (v : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hχpow : χ (v : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, hpow, map_one]
  have hnorm : ‖χ (v : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hχpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  nlinarith [pow_eq_one_iff_of_nonneg (norm_nonneg (χ (v : ZMod q))) hpos.ne' |>.mp hnorm]

/-- Dirichlet character orthogonality for a single unit residue `a` modulo `q > 0`:
`1_{x ≡ a [MOD q]} = (1 / φ(q)) * ∑_{χ mod q} χ(a⁻¹) χ(x)` for all `x : ℕ`, with
sum of absolute coefficients equal to `1`. -/
theorem unit_class_char_expansion {q : ℕ} [NeZero q] (a : ℕ) (ha : Nat.Coprime a q) :
    ∃ c : DirichletCharacter ℂ q → ℂ,
      (∑ χ : DirichletCharacter ℂ q, ‖c χ‖) = 1 ∧
      ∀ x : ℕ, (if x ≡ a [MOD q] then (1 : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ q, c χ * χ (x : ZMod q) := by
  classical
  have hq_pos : 0 < q := NeZero.pos q
  have hφ_pos : 0 < q.totient := Nat.totient_pos.mpr hq_pos
  have hφ_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  let c : DirichletCharacter ℂ q → ℂ := fun χ => (q.totient : ℂ)⁻¹ * χ ((a : ZMod q)⁻¹)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  refine ⟨c, ?_, ?_⟩
  · have hnorm : ∀ χ : DirichletCharacter ℂ q, ‖c χ‖ = (q.totient : ℝ)⁻¹ := by
      intro χ
      dsimp only [c]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hunitInv : IsUnit ((a : ZMod q)⁻¹) :=
        isUnit_iff_exists.mpr ⟨(a : ZMod q), ZMod.inv_mul_of_unit _ hunit, ZMod.mul_inv_of_unit _ hunit⟩
      rw [dirichlet_norm_of_isUnit χ hunitInv, mul_one]
    rw [Finset.sum_congr rfl fun χ _ => hnorm χ, Finset.sum_const, Finset.card_univ,
      hcard, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hφ_pos.ne')]
  · intro x
    dsimp only [c]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := q) hunit (x : ZMod q)]
    have hiff : (a : ZMod q) = (x : ZMod q) ↔ x ≡ a [MOD q] := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm]
    by_cases h : x ≡ a [MOD q]
    · rw [if_pos h, if_pos (hiff.mpr h), inv_mul_cancel₀ hφ_ne]
    · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]

/-- **Local allowed-set character expansion (Lemma 3.3)**: for a modulus `q > 0`, divisor `d ∣ q`,
unit class `r mod d`, and excluded set `E` of at most `2` units modulo `q` (each lifting `r mod d`),
the indicator of `{x : Coprime x q ∧ x ≡ r [MOD d] ∧ x % q ∉ E}` expands as a `ℂ`-linear
combination of Dirichlet characters modulo `q` with `ℓ¹`-coefficient norm at most `3`. -/
theorem local_allowed_char_expansion {q d r : ℕ} [NeZero q] (hdq : d ∣ q) (hd : 0 < d)
    (hr : Nat.Coprime r d) (E : Finset ℕ) (hE_card : E.card ≤ 2)
    (hE_lift : ∀ e ∈ E, e < q ∧ Nat.Coprime e q ∧ e ≡ r [MOD d]) :
    ∃ c : DirichletCharacter ℂ q → ℂ,
      (∑ χ : DirichletCharacter ℂ q, ‖c χ‖) ≤ 3 ∧
      ∀ x : ℕ,
        (if Nat.Coprime x q ∧ x ≡ r [MOD d] ∧ x % q ∉ E then (1 : ℂ) else 0) =
          ∑ χ : DirichletCharacter ℂ q, c χ * χ (x : ZMod q) := by
  classical
  haveI : NeZero d := ⟨hd.ne'⟩
  -- Pull back the expansion of x ≡ r [MOD d] from mod d to mod q via changeLevel hdq
  obtain ⟨cd, hcd_norm, hcd_eval⟩ := unit_class_char_expansion (q := d) r hr
  let φ : DirichletCharacter ℂ d → DirichletCharacter ℂ q :=
    DirichletCharacter.changeLevel hdq
  have hφ_apply : ∀ (ψ : DirichletCharacter ℂ d) (x : ℕ),
      φ ψ (x : ZMod q) = if Nat.Coprime x q then ψ (x : ZMod d) else 0 := by
    intro ψ x
    by_cases hcop : Nat.Coprime x q
    · rw [if_pos hcop]
      have hu : IsUnit (x : ZMod q) := (ZMod.isUnit_iff_coprime x q).mpr hcop
      obtain ⟨v, hv⟩ := hu
      have h1 : (φ ψ).toUnitHom v = ψ.toUnitHom (ZMod.unitsMap hdq v) := by
        dsimp only [φ]
        rw [DirichletCharacter.changeLevel_toUnitHom]
        rfl
      have hcast : ((ZMod.unitsMap hdq v : (ZMod d)ˣ) : ZMod d) = (x : ZMod d) := by
        change ZMod.castHom hdq (ZMod d) (v : ZMod q) = (x : ZMod d)
        rw [hv, map_natCast]
      calc φ ψ (x : ZMod q) = ((φ ψ).toUnitHom v : ℂ) := by rw [← hv]; rfl
        _ = (ψ.toUnitHom (ZMod.unitsMap hdq v) : ℂ) := congrArg Units.val h1
        _ = ψ ((ZMod.unitsMap hdq v : (ZMod d)ˣ) : ZMod d) := rfl
        _ = ψ (x : ZMod d) := by rw [hcast]
    · rw [if_neg hcop]
      exact MulChar.map_nonunit (φ ψ) (mt (ZMod.isUnit_iff_coprime x q).mp hcop)
  -- For each e ∈ E, expand 1_{x ≡ e [MOD q]}
  have hce : ∀ e ∈ E, ∃ ce : DirichletCharacter ℂ q → ℂ,
      (∑ χ, ‖ce χ‖) = 1 ∧ ∀ x : ℕ, (if x ≡ e [MOD q] then (1 : ℂ) else 0) =
        ∑ χ, ce χ * χ (x : ZMod q) :=
    fun e he => unit_class_char_expansion e (hE_lift e he).2.1
  let cMain (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => φ ψ = χ), cd ψ
  let cExcl (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ e ∈ E.attach, (hce e.1 e.2).choose χ
  let c (χ : DirichletCharacter ℂ q) : ℂ := cMain χ - cExcl χ
  refine ⟨c, ?_, ?_⟩
  · -- ℓ¹ norm bound: ∑ ‖cMain‖ ≤ 1 and ∑ ‖cExcl‖ ≤ |E| ≤ 2, total ≤ 3
    have h1 : ∑ χ : DirichletCharacter ℂ q, ‖cMain χ‖ ≤ 1 := by
      calc ∑ χ, ‖cMain χ‖
          ≤ ∑ χ, ∑ ψ ∈ Finset.univ.filter (fun ψ => φ ψ = χ), ‖cd ψ‖ :=
            Finset.sum_le_sum fun χ _ => norm_sum_le _ _
        _ = ∑ ψ : DirichletCharacter ℂ d, ‖cd ψ‖ :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        _ = 1 := hcd_norm
    have h2 : ∑ χ : DirichletCharacter ℂ q, ‖cExcl χ‖ ≤ (E.card : ℝ) := by
      calc ∑ χ, ‖cExcl χ‖
          ≤ ∑ χ, ∑ e ∈ E.attach, ‖(hce e.1 e.2).choose χ‖ :=
            Finset.sum_le_sum fun χ _ => norm_sum_le _ _
        _ = ∑ e ∈ E.attach, ∑ χ, ‖(hce e.1 e.2).choose χ‖ := Finset.sum_comm
        _ = ∑ _e ∈ E.attach, (1 : ℝ) :=
            Finset.sum_congr rfl fun e _ => (hce e.1 e.2).choose_spec.1
        _ = (E.card : ℝ) := by simp
    have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast hE_card
    calc ∑ χ, ‖c χ‖
        ≤ ∑ χ, (‖cMain χ‖ + ‖cExcl χ‖) := Finset.sum_le_sum fun χ _ => norm_sub_le _ _
      _ = (∑ χ, ‖cMain χ‖) + (∑ χ, ‖cExcl χ‖) := Finset.sum_add_distrib
      _ ≤ 3 := by linarith
  · intro x
    -- Evaluate main sum
    have hevalMain : ∑ χ, cMain χ * χ (x : ZMod q) =
        if Nat.Coprime x q ∧ x ≡ r [MOD d] then (1 : ℂ) else 0 := by
      calc ∑ χ, cMain χ * χ (x : ZMod q)
          = ∑ χ, ∑ ψ ∈ Finset.univ.filter (fun ψ => φ ψ = χ), cd ψ * φ ψ (x : ZMod q) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            dsimp only [cMain]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ψ hψ => by rw [(mem_filter.mp hψ).2]
        _ = ∑ ψ : DirichletCharacter ℂ d, cd ψ * φ ψ (x : ZMod q) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        _ = if Nat.Coprime x q then ∑ ψ, cd ψ * ψ (x : ZMod d) else 0 := by
            by_cases hcop : Nat.Coprime x q
            · rw [if_pos hcop]
              refine Finset.sum_congr rfl fun ψ _ => by rw [hφ_apply ψ x, if_pos hcop]
            · rw [if_neg hcop]
              refine Finset.sum_eq_zero fun ψ _ => by rw [hφ_apply ψ x, if_neg hcop, mul_zero]
        _ = if Nat.Coprime x q ∧ x ≡ r [MOD d] then 1 else 0 := by
            rw [← hcd_eval x]; split_ifs <;> simp_all
    -- Evaluate excluded sum
    have hevalExcl : ∑ χ, cExcl χ * χ (x : ZMod q) =
        if x % q ∈ E then (1 : ℂ) else 0 := by
      calc ∑ χ, cExcl χ * χ (x : ZMod q)
          = ∑ e ∈ E.attach, ∑ χ, (hce e.1 e.2).choose χ * χ (x : ZMod q) := by
            simp_rw [cExcl, Finset.sum_mul]; rw [Finset.sum_comm]
        _ = ∑ e ∈ E.attach, if x ≡ e.1 [MOD q] then (1 : ℂ) else 0 :=
            Finset.sum_congr rfl fun e _ => ((hce e.1 e.2).choose_spec.2 x).symm
        _ = ∑ e ∈ E, if x % q = e then (1 : ℂ) else 0 := by
            rw [← Finset.sum_attach E (fun e => if x % q = e then (1 : ℂ) else 0)]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hlt := (hE_lift e.1 e.2).1
            simp only [Nat.ModEq, Nat.mod_eq_of_lt hlt]
        _ = if x % q ∈ E then 1 else 0 := by
            rw [Finset.sum_ite_eq]
    symm
    calc ∑ χ, c χ * χ (x : ZMod q)
        = (∑ χ, cMain χ * χ (x : ZMod q)) - (∑ χ, cExcl χ * χ (x : ZMod q)) := by
          simp_rw [c, sub_mul]; rw [Finset.sum_sub_distrib]
      _ = (if Nat.Coprime x q ∧ x ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if x % q ∈ E then (1 : ℂ) else 0) := by rw [hevalMain, hevalExcl]
      _ = if Nat.Coprime x q ∧ x ≡ r [MOD d] ∧ x % q ∉ E then 1 else 0 := by
          by_cases hmem : x % q ∈ E
          · have hlift := hE_lift (x % q) hmem
            have hcop_x : Nat.Coprime x q :=
              Nat.coprime_iff_gcd_eq_one.mpr
                (((Nat.mod_modEq x q).gcd_eq).symm.trans hlift.2.1.gcd_eq_one)
            have hmod_x : x ≡ r [MOD d] :=
              ((Nat.mod_modEq x q).of_dvd hdq).symm.trans hlift.2.2
            rw [if_pos ⟨hcop_x, hmod_x⟩, if_pos hmem, if_neg (fun h => h.2.2 hmem), sub_self]
          · simp [hmem]

/-- **Global `6^ω(D)` bounded-multiplicative expansion (Lemma 3.3 core)**:
given `g, D > 0` with `g.primeFactors ⊆ D.primeFactors` and local allowed residue data at each
prime `ℓ ∣ D` (`dLoc ℓ ∣ ℓ^(v_ℓ(D))`, unit class `rLoc ℓ mod dLoc ℓ`, and `≤ 2` excluded lifts
`exclLoc ℓ`), the indicator of
`{v ≥ 1 : (∀ ℓ ∣ D, v_ℓ(v) = v_ℓ(g)) ∧ (∀ ℓ ∣ D, let q = ℓ^(v_ℓ(D)); Coprime (v/g) q ∧ (v/g) ≡ rLoc ℓ [MOD dLoc ℓ] ∧ (v/g) % q ∉ exclLoc ℓ)}`
is a finite linear combination of bounded multiplicative functions `f_j : ℕ → ℂ` with
`ℓ¹`-coefficient norm at most `6 ^ D.primeFactors.card`! -/
theorem global_allowed_mult_expansion {g D : ℕ} (hg : 0 < g) (hD : 1 < D)
    (hgD : g.primeFactors ⊆ D.primeFactors)
    (dLoc rLoc : ℕ → ℕ) (exclLoc : ℕ → Finset ℕ)
    (hlocal : ∀ ℓ ∈ D.primeFactors,
      let q := ℓ ^ (D.factorization ℓ)
      dLoc ℓ ∣ q ∧ 0 < dLoc ℓ ∧ Nat.Coprime (rLoc ℓ) (dLoc ℓ) ∧ (exclLoc ℓ).card ≤ 2 ∧
      ∀ e ∈ exclLoc ℓ, e < q ∧ Nat.Coprime e q ∧ e ≡ rLoc ℓ [MOD dLoc ℓ]) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (f : ι → ℕ → ℂ),
      (∀ i : ι, IsBoundedMult (f i)) ∧
      (∑ i : ι, ‖c i‖) ≤ (6 : ℝ) ^ D.primeFactors.card ∧
      ∀ v : ℕ,
        (if v ≠ 0 ∧ (∀ ℓ ∈ D.primeFactors, v.factorization ℓ = g.factorization ℓ) ∧
            (∀ ℓ ∈ D.primeFactors,
              let q := ℓ ^ (D.factorization ℓ)
              Nat.Coprime (v / g) q ∧ (v / g) ≡ rLoc ℓ [MOD dLoc ℓ] ∧
              (v / g) % q ∉ exclLoc ℓ)
          then (1 : ℂ) else 0) =
        ∑ i : ι, c i * f i v := by
  classical
  set S := D.primeFactors
  have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hq_pos : ∀ ℓ : S, 0 < ℓ.1 ^ (D.factorization ℓ.1) := fun ℓ => pow_pos (hS_pr ℓ.1 ℓ.2).pos _
  -- At each ℓ : S, combine the valuation expansion (norm ≤ 2) and character expansion (norm ≤ 3)
  let Q (ℓ : S) : ℕ := ℓ.1 ^ (D.factorization ℓ.1)
  haveI : ∀ ℓ : S, NeZero (Q ℓ) := fun ℓ => ⟨(hq_pos ℓ).ne'⟩
  -- For each ℓ : S, extract local valuation expansion (Bool) and local character expansion (DirichletCharacter)
  let locVal (ℓ : S) := valEqIndicator_expansion ℓ.1 (g.factorization ℓ.1)
  let locChar (ℓ : S) :=
    local_allowed_char_expansion (q := Q ℓ) (d := dLoc ℓ.1) (r := rLoc ℓ.1)
      (hlocal ℓ.1 ℓ.2).1 (hlocal ℓ.1 ℓ.2).2.1 (hlocal ℓ.1 ℓ.2).2.2.1 (exclLoc ℓ.1)
      (hlocal ℓ.1 ℓ.2).2.2.2.1 (hlocal ℓ.1 ℓ.2).2.2.2.2
  let ι : Type := ∀ ℓ : S, Bool × DirichletCharacter ℂ (Q ℓ)
  let cLoc (ℓ : S) (p : Bool × DirichletCharacter ℂ (Q ℓ)) : ℂ :=
    (locVal ℓ).choose p.1 * (locChar ℓ).choose p.2
  let fLoc (ℓ : S) (p : Bool × DirichletCharacter ℂ (Q ℓ)) (v : ℕ) : ℂ :=
    (locVal ℓ).choose_spec.choose p.1 v * (p.2 (sFreePart S v : ZMod (Q ℓ)))
  let c (i : ι) : ℂ := ∏ ℓ : S, cLoc ℓ (i ℓ)
  let f (i : ι) (v : ℕ) : ℂ := ∏ ℓ : S, fLoc ℓ (i ℓ) v
  -- Each fLoc ℓ p is bounded multiplicative
  have hfLoc_mult : ∀ (ℓ : S) (p : Bool × DirichletCharacter ℂ (Q ℓ)),
      IsBoundedMult (fLoc ℓ p) := by
    intro ℓ p
    have hv := (locVal ℓ).choose_spec.choose_spec.1 p.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fLoc]
      rw [hv.1, sFreePart_one, Nat.cast_one, map_one, mul_one]
    · intro a b hcop
      simp only [fLoc, hv.2.1 a b hcop, sFreePart_mul, Nat.cast_mul, map_mul]
      ring
    · intro n
      dsimp only [fLoc]
      rw [norm_mul]
      have h1 := hv.2.2 n
      have h2 : ‖p.2 (sFreePart S n : ZMod (Q ℓ))‖ ≤ 1 := by
        by_cases hu : IsUnit (sFreePart S n : ZMod (Q ℓ))
        · rw [dirichlet_norm_of_isUnit p.2 hu]
        · rw [MulChar.map_nonunit p.2 hu, norm_zero]; norm_num
      calc ‖(locVal ℓ).choose_spec.choose p.1 n‖ * ‖p.2 (sFreePart S n : ZMod (Q ℓ))‖
          ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  -- Product of bounded multiplicative functions is bounded multiplicative
  have hf_mult : ∀ i : ι, IsBoundedMult (f i) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · simp [f, fun ℓ => (hfLoc_mult ℓ (i ℓ)).1]
    · intro a b hcop
      dsimp only [f]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ℓ _ => (hfLoc_mult ℓ (i ℓ)).2.1 a b hcop
    · intro n
      dsimp only [f]
      rw [norm_prod]
      exact Finset.prod_le_one (fun ℓ _ => norm_nonneg _) (fun ℓ _ => (hfLoc_mult ℓ (i ℓ)).2.2 n)
  -- Norm bound: ∑ i, ‖c i‖ = ∏ ℓ : S, ∑ p, ‖cLoc ℓ p‖ ≤ ∏ ℓ : S, 6 = 6 ^ |S|
  have hc_norm : ∑ i : ι, ‖c i‖ ≤ (6 : ℝ) ^ S.card := by
    have hprod_sum : ∑ i : ι, ‖c i‖ = ∏ ℓ : S, ∑ p : Bool × DirichletCharacter ℂ (Q ℓ), ‖cLoc ℓ p‖ := by
      calc ∑ i : ι, ‖c i‖
          = ∑ i : ι, ∏ ℓ : S, ‖cLoc ℓ (i ℓ)‖ :=
            Finset.sum_congr rfl fun i _ => norm_prod _ _
        _ = ∏ ℓ : S, ∑ p : Bool × DirichletCharacter ℂ (Q ℓ), ‖cLoc ℓ p‖ :=
            (Fintype.prod_sum (fun ℓ p => ‖cLoc ℓ p‖)).symm
    rw [hprod_sum]
    have hloc6 : ∀ ℓ : S, ∑ p : Bool × DirichletCharacter ℂ (Q ℓ), ‖cLoc ℓ p‖ ≤ 6 := by
      intro ℓ
      calc ∑ p : Bool × DirichletCharacter ℂ (Q ℓ), ‖cLoc ℓ p‖
          = (∑ b : Bool, ‖(locVal ℓ).choose b‖) *
              (∑ χ : DirichletCharacter ℂ (Q ℓ), ‖(locChar ℓ).choose χ‖) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun χ _ => norm_mul _ _
        _ ≤ 2 * 3 := mul_le_mul (locVal ℓ).choose_spec.choose_spec.2.1 (locChar ℓ).choose_spec.1
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
        _ = 6 := by norm_num
    calc ∏ ℓ : S, ∑ p : Bool × DirichletCharacter ℂ (Q ℓ), ‖cLoc ℓ p‖
        ≤ ∏ _ℓ : S, (6 : ℝ) :=
          Finset.prod_le_prod (fun ℓ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (fun ℓ _ => hloc6 ℓ)
      _ = (6 : ℝ) ^ S.card := by simp
  -- Pointwise identity
  refine ⟨ι, inferInstance, c, f, hf_mult, hc_norm, fun v => ?_⟩
  have hrhs : ∑ i : ι, c i * f i v =
      ∏ ℓ : S, ((if v ≠ 0 ∧ v.factorization ℓ.1 = g.factorization ℓ.1 then (1 : ℂ) else 0) *
        (if Nat.Coprime (sFreePart S v) (Q ℓ) ∧ sFreePart S v ≡ rLoc ℓ.1 [MOD dLoc ℓ.1] ∧
            sFreePart S v % Q ℓ ∉ exclLoc ℓ.1 then (1 : ℂ) else 0)) := by
    calc ∑ i : ι, c i * f i v
        = ∑ i : ι, ∏ ℓ : S, (cLoc ℓ (i ℓ) * fLoc ℓ (i ℓ) v) :=
          Finset.sum_congr rfl fun i _ => (Finset.prod_mul_distrib).symm
      _ = ∏ ℓ : S, ∑ p : Bool × DirichletCharacter ℂ (Q ℓ), cLoc ℓ p * fLoc ℓ p v :=
          (Fintype.prod_sum (fun ℓ p => cLoc ℓ p * fLoc ℓ p v)).symm
      _ = ∏ ℓ : S, ((∑ b : Bool, (locVal ℓ).choose b * (locVal ℓ).choose_spec.choose b v) *
            (∑ χ : DirichletCharacter ℂ (Q ℓ), (locChar ℓ).choose χ * χ (sFreePart S v : ZMod (Q ℓ)))) := by
          refine Finset.prod_congr rfl fun ℓ _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by dsimp only [cLoc, fLoc]; ring
      _ = _ := by
          refine Finset.prod_congr rfl fun ℓ _ => ?_
          rw [← (locVal ℓ).choose_spec.choose_spec.2.2 v,
            ← (locChar ℓ).choose_spec.2 (sFreePart S v)]
  rw [hrhs]
  by_cases hv : v ≠ 0 ∧ (∀ ℓ ∈ S, v.factorization ℓ = g.factorization ℓ)
  · have hsf : sFreePart S v = v / g :=
      sFreePart_eq_div_of_val hg hgD hv.1 (fun ℓ hℓ _ => hv.2 ℓ hℓ)
    by_cases hres : ∀ ℓ ∈ S,
        Nat.Coprime (v / g) (ℓ ^ D.factorization ℓ) ∧
        (v / g) ≡ rLoc ℓ [MOD dLoc ℓ] ∧
        (v / g) % (ℓ ^ D.factorization ℓ) ∉ exclLoc ℓ
    · rw [if_pos ⟨hv.1, hv.2, hres⟩]
      symm
      refine Finset.prod_eq_one fun ℓ _ => ?_
      rw [if_pos ⟨hv.1, hv.2 ℓ.1 ℓ.2⟩, hsf, if_pos (hres ℓ.1 ℓ.2), one_mul]
    · rw [if_neg (fun h => hres h.2.2)]
      push Not at hres
      obtain ⟨ℓ, hℓ, hbad⟩ := hres
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓ⟩ : S)) ?_
      rw [if_pos ⟨hv.1, hv.2 ℓ hℓ⟩, hsf, if_neg (fun h => h.2.2 (hbad h.1 h.2.1)), mul_zero]
  · rw [if_neg (fun h => hv ⟨h.1, h.2.1⟩)]
    by_cases hv0 : v = 0
    · subst hv0
      obtain ⟨ℓ, hℓ⟩ := Nat.nonempty_primeFactors.mpr hD
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓ⟩ : S)) ?_
      simp
    · push Not at hv
      obtain ⟨ℓ, hℓ, hne⟩ := hv hv0
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓ⟩ : S)) ?_
      rw [if_neg (fun h => hne h.2), zero_mul]

end

end Williams.Analytic
