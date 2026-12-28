/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import Mathlib
import AstraWilliamsSieve
import WilliamsConditioning
import WilliamsAnalyticInputs
import WilliamsSmooth

/-!
# Section 3.4: Selberg upper sieve with polynomial observables (Lemma 3.4)

This module proves **Lemma 3.4** (`lem:sieve`, eq. (3.9)) of the manuscript:
for a finite family of pairwise disjoint prime intervals `(x^{a_i}, x^{b_i}]`
with `α < a_i < b_i ≤ β ≤ 10⁻⁴`, letting `B_i(p)` count distinct prime divisors
in the `i`-th interval of either `p + 1` or `p^2 + 1`, and for any fixed nonnegative
polynomial `F` in the falling-factorial basis with `β · deg F ≤ 10⁻³`,
```
  ∑_{u ≡ a [MOD D], p = g u + 1 prime} W_α(u) (log p) F(B(p))
    ≤ (4000 · E[F(Z)] + o(1)) V
```
where `Z_i` are independent Poisson variables with means `log(b_i / a_i)`.

The proof combines:
* `AstraShunia.sieve_markov_cut`, `sieve_normalizer_identity`, `sieve_mask_mass`,
  `sieve_square_error`, `masked_mixture_moment` (`AstraWilliamsSieve`),
* `AstraShunia.sieve_conditioning` (`WilliamsConditioning`),
* `Williams.Analytic.selberg_prod_log_bound` (`WilliamsAnalyticInputs`),
* `Williams.Smooth.smooth_ap_equidistribution`, `divisor_cost_sum_bound`,
  `selberg_sieve_constant_4000` (`WilliamsSmooth`),
* a finite 3-state product model on primes `ℓ > x^α` proving nonnegativity of the
  recombined high-prime conditional expectation `Q(h_lo) ≥ 0`.
-/

namespace Williams.SieveBound

open Finset BigOperators AstraShunia Williams.Analytic Williams.Smooth
open Classical

noncomputable section

/-! ### Part 1: Prime-interval counts and falling-factorial polynomials -/

/-- Primes in the half-open interval `(x^a, x^b]`. -/
def intervalPrimes (x a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime

/-- Divisibility event at prime `ℓ`: `ℓ ∣ p^2 + 1` if `isQ = true`, else `ℓ ∣ p + 1`. -/
def primeDivEvent (isQ : Bool) (ℓ p : ℕ) : Prop :=
  if isQ then ℓ ∣ p ^ 2 + 1 else ℓ ∣ p + 1

/-- Number of distinct primes in `(x^a, x^b]` satisfying `primeDivEvent isQ ℓ p`. -/
def divCount (x a b : ℝ) (isQ : Bool) (p : ℕ) : ℕ :=
  ((intervalPrimes x a b).filter (fun ℓ => primeDivEvent isQ ℓ p)).card

/-- Vector `B(p) = (B_i(p))_i` of interval divisor counts. -/
def Bvec {m : ℕ} (x : ℝ) (aExp bExp : Fin m → ℝ) (isQuad : Fin m → Bool) (p : ℕ) :
    Fin m → ℕ :=
  fun i => divCount x (aExp i) (bExp i) (isQuad i) p

/-- Multi-indices `r : Fin m → ℕ` of total degree `∑ i, r i ≤ deg`. -/
def MultiIdx (m deg : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (deg + 1))).filter
    (fun r => (∑ i : Fin m, r i) ≤ deg)

/-- Evaluation of a polynomial represented in the falling-factorial basis. -/
def evalFalling {m : ℕ} (coeff : (Fin m → ℕ) → ℝ) (deg : ℕ) (v : Fin m → ℕ) : ℝ :=
  ∑ r ∈ MultiIdx m deg, coeff r * ∏ i : Fin m, ((v i).descFactorial (r i) : ℝ)

/-- Exact expectation `E[F(Z)]` for independent Poisson variables `Z_i ~ Pois(log(b_i/a_i))`. -/
def poissonExpect {m : ℕ} (coeff : (Fin m → ℕ) → ℝ) (deg : ℕ) (aExp bExp : Fin m → ℝ) : ℝ :=
  ∑ r ∈ MultiIdx m deg, coeff r * ∏ i : Fin m, (Real.log (bExp i / aExp i)) ^ (r i)

/-- Number of reduced residue classes of `u mod ℓ` witnessing `primeDivEvent isQ ℓ (g u + 1)`. -/
def eventRootCount (isQ : Bool) (ℓ : ℕ) : ℕ :=
  if isQ then (if ℓ % 4 = 1 then 2 else 0) else 1

/-- Local probability `n_ℓ / (ℓ - 1)` in the auxiliary unit-residue model. -/
def eventProb (isQ : Bool) (ℓ : ℕ) : ℝ :=
  (eventRootCount isQ ℓ : ℝ) / ((ℓ : ℝ) - 1)

/-- The set of nonzero residues `r ∈ [1, ℓ)` satisfying `primeDivEvent isQ ℓ (g r + 1)`. -/
def eventResidues (isQ : Bool) (g ℓ : ℕ) : Finset ℕ :=
  (Finset.Ico 1 ℓ).filter (fun r => primeDivEvent isQ ℓ (g * r + 1))

lemma mem_intervalPrimes_iff {x a b : ℝ} (hx : 0 < x) {ℓ : ℕ} :
    ℓ ∈ intervalPrimes x a b ↔ ℓ.Prime ∧ x ^ a < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x ^ b := by
  simp only [intervalPrimes, Finset.mem_filter, Finset.mem_Ioc]
  have ha : 0 ≤ x ^ a := (Real.rpow_pos_of_pos hx a).le
  have hb : 0 ≤ x ^ b := (Real.rpow_pos_of_pos hx b).le
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto

lemma disjoint_intervalPrimes {x a₁ b₁ a₂ b₂ : ℝ} (hx : 1 ≤ x)
    (hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    Disjoint (intervalPrimes x a₁ b₁) (intervalPrimes x a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  have hx0 : 0 < x := by linarith
  have h1' := (mem_intervalPrimes_iff hx0).mp h1
  have h2' := (mem_intervalPrimes_iff hx0).mp h2
  rcases hdisj with h | h
  · have hpow : x ^ b₁ ≤ x ^ a₂ := Real.rpow_le_rpow_of_exponent_le hx h
    linarith
  · have hpow : x ^ b₂ ≤ x ^ a₁ := Real.rpow_le_rpow_of_exponent_le hx h
    linarith

/-! ### Part 2: Local residue characterization for `p + 1` and `p^2 + 1` -/

/-- For a prime `ℓ ≥ 5` not dividing `g`, `eventResidues isQ g ℓ` has exact cardinality
`eventRootCount isQ ℓ`, consists of reduced residues mod `ℓ` with `ℓ ∤ g r + 1`, and
detects `primeDivEvent isQ ℓ (g u + 1)` on all `u` coprime to `ℓ`. -/
lemma eventResidues_spec {isQ : Bool} {g ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hng : ¬ ℓ ∣ g) :
    (eventResidues isQ g ℓ).card = eventRootCount isQ ℓ ∧
    (∀ r ∈ eventResidues isQ g ℓ, 1 ≤ r ∧ r < ℓ ∧ Nat.Coprime r ℓ ∧ ¬ ℓ ∣ g * r + 1) ∧
    (∀ u : ℕ, (¬ ℓ ∣ u ∧ primeDivEvent isQ ℓ (g * u + 1)) ↔
      ∃ r ∈ eventResidues isQ g ℓ, u ≡ r [MOD ℓ]) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hg_ne : (g : ZMod ℓ) ≠ 0 := by
    intro h; exact hng ((ZMod.natCast_eq_zero_iff g ℓ).mp h)
  have h2_ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hd; omega
  have hmem_iff : ∀ r ∈ Finset.Ico 1 ℓ,
      r ∈ eventResidues isQ g ℓ ↔
        if isQ then ((g : ZMod ℓ) * (r : ZMod ℓ) + 1) ^ 2 = -1
        else (g : ZMod ℓ) * (r : ZMod ℓ) + 2 = 0 := by
    intro r hr
    simp only [eventResidues, Finset.mem_filter, hr, true_and, primeDivEvent]
    cases isQ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show g * r + 1 + 1 = g * r + 2 by omega, ← ZMod.natCast_eq_zero_iff]
      push_cast; rfl
    · simp only [↓reduceIte]
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      exact add_eq_zero_iff_eq_neg
  have hgood : ∀ r ∈ eventResidues isQ g ℓ,
      1 ≤ r ∧ r < ℓ ∧ Nat.Coprime r ℓ ∧ ¬ ℓ ∣ g * r + 1 := by
    intro r hr
    have hIco := (Finset.mem_filter.mp hr).1
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hIco).1
    have hrlt : r < ℓ := (Finset.mem_Ico.mp hIco).2
    have hcop : Nat.Coprime r ℓ := (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr1 hrlt)).symm
    have hnd : ¬ ℓ ∣ g * r + 1 := by
      intro hd
      have hz : (g : ZMod ℓ) * (r : ZMod ℓ) + 1 = 0 := by
        have := (ZMod.natCast_eq_zero_iff (g * r + 1) ℓ).mpr hd
        simpa using this
      have hev := (hmem_iff r hIco).mp hr
      cases isQ
      · simp only [Bool.false_eq_true, ↓reduceIte] at hev
        have h10 : (1 : ZMod ℓ) = 0 := by
          have : ((g : ZMod ℓ) * (r : ZMod ℓ) + 1) + 1 = (g : ZMod ℓ) * (r : ZMod ℓ) + 2 := by ring
          rw [hz, zero_add] at this
          exact this.trans hev
        exact one_ne_zero h10
      · simp only [↓reduceIte] at hev
        rw [hz, zero_pow (by norm_num)] at hev
        have : (1 : ZMod ℓ) = 0 := by
          have := neg_eq_zero.mp hev.symm; exact this
        exact one_ne_zero this
    exact ⟨hr1, hrlt, hcop, hnd⟩
  have hdetect : ∀ u : ℕ, (¬ ℓ ∣ u ∧ primeDivEvent isQ ℓ (g * u + 1)) ↔
      ∃ r ∈ eventResidues isQ g ℓ, u ≡ r [MOD ℓ] := by
    intro u
    constructor
    · rintro ⟨hnu, hev⟩
      refine ⟨u % ℓ, ?_, (Nat.mod_modEq u ℓ).symm⟩
      have hpos : 0 < u % ℓ := Nat.pos_of_ne_zero (fun h => hnu (Nat.dvd_of_mod_eq_zero h))
      have hlt : u % ℓ < ℓ := Nat.mod_lt u hℓ.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hlt⟩, ?_⟩
      have hmod : g * (u % ℓ) + 1 ≡ g * u + 1 [MOD ℓ] :=
        ((Nat.mod_modEq u ℓ).mul_left g).add_right 1
      cases isQ
      · simp only [primeDivEvent, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        exact ((hmod.add_right 1).dvd_iff (dvd_refl ℓ)).mpr hev
      · simp only [primeDivEvent, ↓reduceIte] at hev ⊢
        exact (((hmod.pow 2).add_right 1).dvd_iff (dvd_refl ℓ)).mpr hev
    · rintro ⟨r, hr, hmod⟩
      have hg' := hgood r hr
      have hnu : ¬ ℓ ∣ u := by
        intro hd
        have : ℓ ∣ r := (hmod.dvd_iff (dvd_refl ℓ)).mp hd
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      refine ⟨hnu, ?_⟩
      have hev := (Finset.mem_filter.mp hr).2
      have hmod2 : g * u + 1 ≡ g * r + 1 [MOD ℓ] := (hmod.mul_left g).add_right 1
      cases isQ
      · simp only [primeDivEvent, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        exact ((hmod2.add_right 1).dvd_iff (dvd_refl ℓ)).mpr hev
      · simp only [primeDivEvent, ↓reduceIte] at hev ⊢
        exact (((hmod2.pow 2).add_right 1).dvd_iff (dvd_refl ℓ)).mpr hev
  refine ⟨?_, hgood, hdetect⟩
  -- Compute exact cardinality
  cases isQ
  · -- Linear case: unique solution r₀ = -2 * g⁻¹ in ZMod ℓ
    simp only [eventRootCount, Bool.false_eq_true, ↓reduceIte]
    let z : ZMod ℓ := (-2 : ZMod ℓ) * (g : ZMod ℓ)⁻¹
    have hz_ne : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2_ne) (inv_ne_zero hg_ne)
    have hz_val_pos : 1 ≤ z.val := by
      have : z.val ≠ 0 := fun h => hz_ne (by rw [← ZMod.natCast_zmod_val z, h]; simp)
      omega
    have hz_val_lt : z.val < ℓ := ZMod.val_lt z
    have hset : eventResidues false g ℓ = {z.val} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        have hIco := (Finset.mem_filter.mp hr).1
        have heq := (hmem_iff r hIco).mp hr
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
        have hrz : (r : ZMod ℓ) = z := by
          have h1 : (g : ZMod ℓ) * (r : ZMod ℓ) = -2 := eq_neg_of_add_eq_zero_left heq
          calc (r : ZMod ℓ) = ((g : ZMod ℓ) * (r : ZMod ℓ)) * (g : ZMod ℓ)⁻¹ := by
                rw [mul_comm (g : ZMod ℓ), mul_assoc, mul_inv_cancel₀ hg_ne, mul_one]
            _ = z := by rw [h1]
        have hr_lt := (Finset.mem_Ico.mp hIco).2
        have := congrArg ZMod.val hrz
        rwa [ZMod.val_natCast_of_lt hr_lt] at this
      · rintro rfl
        have hIco : z.val ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨hz_val_pos, hz_val_lt⟩
        rw [hmem_iff z.val hIco]
        simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val]
        dsimp only [z]
        rw [mul_left_comm, mul_inv_cancel₀ hg_ne, mul_one]; ring
    rw [hset, Finset.card_singleton]
  · -- Quadratic case: ℓ % 4 = 1 → 2 roots; else 0 roots
    simp only [eventRootCount, ↓reduceIte]
    by_cases hmod4 : ℓ % 4 = 1
    · rw [if_pos hmod4]
      have hex : ∃ y : ZMod ℓ, y ^ 2 = -1 := by
        have hsq : IsSquare (-1 : ZMod ℓ) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
        obtain ⟨y, hy⟩ := hsq
        exact ⟨y, by rw [sq, ← hy]⟩
      obtain ⟨y, hy⟩ := hex
      have hy_ne0 : y ≠ 0 := by
        intro h; rw [h, zero_pow (by norm_num)] at hy
        exact one_ne_zero (neg_eq_zero.mp hy.symm)
      have hy_ne1 : y ≠ 1 := by
        intro h; rw [h, one_pow] at hy
        have : (2 : ZMod ℓ) = 0 := by
          calc (2 : ZMod ℓ) = 1 + 1 := by ring
            _ = 1 + (-1) := by rw [← hy]
            _ = 0 := by ring
        exact h2_ne this
      have hny_ne1 : -y ≠ 1 := by
        intro h
        have hy' : y = -1 := neg_eq_iff_eq_neg.mp h
        rw [hy', neg_one_sq] at hy
        have : (2 : ZMod ℓ) = 0 := by
          calc (2 : ZMod ℓ) = 1 + 1 := by ring
            _ = 1 + (-1) := by rw [← hy]
            _ = 0 := by ring
        exact h2_ne this
      let z₁ : ZMod ℓ := (y - 1) * (g : ZMod ℓ)⁻¹
      let z₂ : ZMod ℓ := (-y - 1) * (g : ZMod ℓ)⁻¹
      have hz₁_ne0 : z₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hy_ne1) (inv_ne_zero hg_ne)
      have hz₂_ne0 : z₂ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hny_ne1) (inv_ne_zero hg_ne)
      have hz₁₂ : z₁ ≠ z₂ := by
        intro h
        have h1 : y - 1 = -y - 1 := mul_right_cancel₀ (inv_ne_zero hg_ne) h
        have h2 : (2 : ZMod ℓ) * y = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h2 with h20 | hy0
        · exact h2_ne h20
        · exact hy_ne0 hy0
      have hz₁_pos : 1 ≤ z₁.val := by
        have : z₁.val ≠ 0 := fun h => hz₁_ne0 (by rw [← ZMod.natCast_zmod_val z₁, h]; simp)
        omega
      have hz₂_pos : 1 ≤ z₂.val := by
        have : z₂.val ≠ 0 := fun h => hz₂_ne0 (by rw [← ZMod.natCast_zmod_val z₂, h]; simp)
        omega
      have hval_ne : z₁.val ≠ z₂.val := fun h => hz₁₂ (by
        rw [← ZMod.natCast_zmod_val z₁, ← ZMod.natCast_zmod_val z₂, h])
      have hset : eventResidues true g ℓ = {z₁.val, z₂.val} := by
        ext r
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hr
          have hIco := (Finset.mem_filter.mp hr).1
          have heq := (hmem_iff r hIco).mp hr
          simp only [↓reduceIte] at heq
          have hsq : ((g : ZMod ℓ) * (r : ZMod ℓ) + 1) ^ 2 = y ^ 2 := heq.trans hy.symm
          have hr_lt := (Finset.mem_Ico.mp hIco).2
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · left
            have hrz : (r : ZMod ℓ) = z₁ := by
              have h1 : (g : ZMod ℓ) * (r : ZMod ℓ) = y - 1 := eq_sub_of_add_eq hpos
              calc (r : ZMod ℓ) = ((g : ZMod ℓ) * (r : ZMod ℓ)) * (g : ZMod ℓ)⁻¹ := by
                    rw [mul_comm (g : ZMod ℓ), mul_assoc, mul_inv_cancel₀ hg_ne, mul_one]
                _ = z₁ := by rw [h1]
            have := congrArg ZMod.val hrz
            rwa [ZMod.val_natCast_of_lt hr_lt] at this
          · right
            have hrz : (r : ZMod ℓ) = z₂ := by
              have h1 : (g : ZMod ℓ) * (r : ZMod ℓ) = -y - 1 := eq_sub_of_add_eq hneg
              calc (r : ZMod ℓ) = ((g : ZMod ℓ) * (r : ZMod ℓ)) * (g : ZMod ℓ)⁻¹ := by
                    rw [mul_comm (g : ZMod ℓ), mul_assoc, mul_inv_cancel₀ hg_ne, mul_one]
                _ = z₂ := by rw [h1]
            have := congrArg ZMod.val hrz
            rwa [ZMod.val_natCast_of_lt hr_lt] at this
        · rintro (rfl | rfl)
          · have hIco : z₁.val ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨hz₁_pos, ZMod.val_lt z₁⟩
            rw [hmem_iff z₁.val hIco]
            simp only [↓reduceIte, ZMod.natCast_zmod_val]
            dsimp only [z₁]
            rw [mul_left_comm, mul_inv_cancel₀ hg_ne, mul_one, sub_add_cancel]; exact hy
          · have hIco : z₂.val ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨hz₂_pos, ZMod.val_lt z₂⟩
            rw [hmem_iff z₂.val hIco]
            simp only [↓reduceIte, ZMod.natCast_zmod_val]
            dsimp only [z₂]
            rw [mul_left_comm, mul_inv_cancel₀ hg_ne, mul_one, sub_add_cancel, neg_sq]; exact hy
      rw [hset, Finset.card_pair hval_ne]
    · rw [if_neg hmod4]
      have hmod3 : ℓ % 4 = 3 := by
        have h2 : ℓ % 2 = 1 := by
          rcases hℓ.eq_two_or_odd with rfl | hodd
          · omega
          · exact hodd
        omega
      have hno : ¬ ∃ y : ZMod ℓ, y ^ 2 = -1 := by
        rintro ⟨y, hy⟩
        have hsq : IsSquare (-1 : ZMod ℓ) := ⟨y, by rw [← sq, hy]⟩
        rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
        omega
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr
      have heq := (hmem_iff r (Finset.mem_filter.mp hr).1).mp hr
      simp only [↓reduceIte] at heq
      exact hno ⟨_, heq⟩

/-! ### Part 3: Injective tuples and falling-factorial expansion -/

/-- Ordered `k`-tuples of distinct elements in `S`. -/
def injTuples (S : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => S)).filter Function.Injective

/-- Exact cardinality of `injTuples S k` equals `S.card.descFactorial k`. -/
lemma card_injTuples_eq_descFactorial (S : Finset ℕ) (k : ℕ) :
    (injTuples S k).card = S.card.descFactorial k := by
  induction k generalizing S with
  | zero =>
    have h1 : injTuples S 0 = {Fin.elim0} := by
      ext t
      simp only [injTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · rintro rfl; exact ⟨fun j => j.elim0, fun j => j.elim0⟩
    rw [h1, Finset.card_singleton, Nat.descFactorial_zero]
  | succ k ih =>
    -- Fiber over the last coordinate t (Fin.last k) ∈ S
    have hfib : (injTuples S (k + 1)).card =
        ∑ a ∈ S, ((injTuples S (k + 1)).filter (fun t => t (Fin.last k) = a)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (s := injTuples S (k + 1)) (t := S) (g := fun t : Fin (k + 1) → ℕ => t (Fin.last k))
        (fun t ht => (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1) (Fin.last k))]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_eq_sum_ones]
    rw [hfib]
    have hcard_a : ∀ a ∈ S,
        ((injTuples S (k + 1)).filter (fun t => t (Fin.last k) = a)).card =
          (injTuples (S.erase a) k).card := by
      intro a ha
      refine Finset.card_bij (fun t _ => fun j : Fin k => t j.castSucc) ?_ ?_ ?_
      · intro t ht
        obtain ⟨ht_inj, hlast⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht_pi, hinj⟩ := Finset.mem_filter.mp ht_inj
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mp ht_pi j.castSucc⟩
          intro hEq
          have := hinj (hEq.trans hlast.symm)
          exact Fin.castSucc_ne_last j this
        · intro j₁ j₂ hEq
          exact Fin.castSucc_injective k (hinj hEq)
      · intro t₁ ht₁ t₂ ht₂ hEq
        have hl1 := (Finset.mem_filter.mp ht₁).2
        have hl2 := (Finset.mem_filter.mp ht₂).2
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact hl1.trans hl2.symm
        · intro j; exact congrFun hEq j
      · intro u hu
        obtain ⟨hu_pi, hu_inj⟩ := Finset.mem_filter.mp hu
        refine ⟨Fin.snoc u a, ?_, by ext j; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using ha
          · intro j; simpa using Finset.erase_subset a S (Fintype.mem_piFinset.mp hu_pi j)
        · intro i₁ i₂
          refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
          · intro _; rfl
          · intro j hEq
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact absurd hEq.symm (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hu_pi j)).1
          · intro j hEq
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact absurd hEq (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hu_pi j)).1
          · intro j₁ j₂ hEq
            simp only [Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (hu_inj hEq)
        · simp
    calc ∑ a ∈ S, ((injTuples S (k + 1)).filter (fun t => t (Fin.last k) = a)).card
        = ∑ a ∈ S, (injTuples (S.erase a) k).card := Finset.sum_congr rfl hcard_a
      _ = ∑ a ∈ S, (S.erase a).card.descFactorial k :=
          Finset.sum_congr rfl fun a _ => ih (S.erase a)
      _ = ∑ a ∈ S, (S.card - 1).descFactorial k :=
          Finset.sum_congr rfl fun a ha => by rw [Finset.card_erase_of_mem ha]
      _ = S.card * (S.card - 1).descFactorial k := by rw [Finset.sum_const, smul_eq_mul]
      _ = S.card.descFactorial (k + 1) := by
          cases h : S.card with
          | zero =>
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos k)]
            simp
          | succ n =>
            simp only [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]

/-- Falling factorial of a filtered cardinality as a sum of indicators over `injTuples`. -/
lemma descFactorial_filter_eq_sum (S : Finset ℕ) (P : ℕ → Prop) (k : ℕ) :
    (((S.filter P).card.descFactorial k : ℕ) : ℝ) =
      ∑ t ∈ injTuples S k, if (∀ j : Fin k, P (t j)) then (1 : ℝ) else 0 := by
  have hfilt : (injTuples S k).filter (fun t => ∀ j : Fin k, P (t j)) =
      injTuples (S.filter P) k := by
    ext t
    simp only [injTuples, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hpi, hinj⟩, hP⟩
      exact ⟨fun j => ⟨hpi j, hP j⟩, hinj⟩
    · rintro ⟨hpi, hinj⟩
      exact ⟨⟨fun j => (hpi j).1, hinj⟩, fun j => (hpi j).2⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_injTuples_eq_descFactorial]

/-- Product of `injTuples` weights vs power of the single sum:
`0 ≤ (∑ ℓ ∈ S, p ℓ)^k - ∑ t ∈ injTuples S k, ∏ j, p (t j) ≤ k^2 * (∑ ℓ ∈ S, p ℓ^2) * (max 1 (∑ ℓ ∈ S, p ℓ))^k`. -/
lemma injTuples_prod_approx (S : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ ℓ ∈ S, 0 ≤ p ℓ) (k : ℕ) :
    (∑ t ∈ injTuples S k, ∏ j : Fin k, p (t j)) ≤ (∑ ℓ ∈ S, p ℓ) ^ k ∧
    (∑ ℓ ∈ S, p ℓ) ^ k - (∑ t ∈ injTuples S k, ∏ j : Fin k, p (t j)) ≤
      ((k : ℝ) ^ 2) * (∑ ℓ ∈ S, (p ℓ) ^ 2) * (max 1 (∑ ℓ ∈ S, p ℓ)) ^ k := by
  set M := ∑ ℓ ∈ S, p ℓ
  set Q := ∑ ℓ ∈ S, (p ℓ) ^ 2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg hp
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun ℓ _ => sq_nonneg (p ℓ)
  have hle_all : ∀ n : ℕ, (∑ t ∈ injTuples S n, ∏ j : Fin n, p (t j)) ≤ M ^ n := by
    intro n
    have hall : (∑ t ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ j : Fin n, p (t j)) = M ^ n := by
      rw [← Finset.prod_univ_sum (fun _ : Fin n => S) (fun _ ℓ => p ℓ)]
      simp [M]
    rw [← hall]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun t ht _ => Finset.prod_nonneg fun j _ => hp (t j) (Fintype.mem_piFinset.mp ht j)
  refine ⟨hle_all k, ?_⟩
  induction k with
  | zero =>
    have h1 : injTuples S 0 = {Fin.elim0} := by
      ext t
      simp only [injTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · rintro rfl; exact ⟨fun j => j.elim0, fun j => j.elim0⟩
    simp [h1]
  | succ k ih =>
    -- Split injTuples S (k + 1) by truncating to Fin k + picking a distinct last element
    have hstep : (∑ t ∈ injTuples S (k + 1), ∏ j : Fin (k + 1), p (t j)) =
        ∑ u ∈ injTuples S k, (∏ j : Fin k, p (u j)) *
          (∑ a ∈ S \ (Finset.univ.image u), p a) := by
      have hbij : ∑ t ∈ injTuples S (k + 1), ∏ j : Fin (k + 1), p (t j) =
          ∑ u ∈ injTuples S k,
            ∑ t ∈ (injTuples S (k + 1)).filter (fun t => (fun j : Fin k => t j.castSucc) = u),
              ∏ j : Fin (k + 1), p (t j) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := injTuples S k)
          (g := fun t : Fin (k + 1) → ℕ => fun j : Fin k => t j.castSucc)]
        intro t ht
        obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
          Fintype.mem_piFinset.mp hpi j.castSucc,
          fun j₁ j₂ h => Fin.castSucc_injective k (hinj h)⟩
      rw [hbij]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t (Fin.last k)) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨ht_inj, htrunc⟩ := Finset.mem_filter.mp ht
        obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp ht_inj
        refine Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hpi (Fin.last k), ?_⟩
        intro himg
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
        have h1 : t j.castSucc = t (Fin.last k) := (congrFun htrunc j).trans hj
        exact Fin.castSucc_ne_last j (hinj h1)
      · intro t₁ ht₁ t₂ ht₂ hlast
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        ext i
        refine Fin.lastCases hlast ?_ i
        intro j; exact (congrFun h1 j).trans (congrFun h2 j).symm
      · intro a ha
        obtain ⟨haS, haNot⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hu_pi, hu_inj⟩ := Finset.mem_filter.mp hu
        refine ⟨Fin.snoc u a, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases (by simpa using haS) (fun j => by simpa using Fintype.mem_piFinset.mp hu_pi j) i
        · intro i₁ i₂
          refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
          · intro _; rfl
          · intro j hEq
            rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩) haNot
          · intro j hEq
            rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq⟩) haNot
          · intro j₁ j₂ hEq
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (hu_inj hEq)
        · ext j; simp
      · intro t ht
        have h1 := (Finset.mem_filter.mp ht).2
        rw [Fin.prod_univ_castSucc]
        congr 1
        refine Finset.prod_congr rfl fun j _ => by rw [congrFun h1 j]
    -- Bound the collision defect: ∑ u ∈ injTuples S k, (∏ j, p (u j)) * (∑ j, p (u j)) ≤ k * Q * M^(k - 1)
    have hsub_eq : ∀ u ∈ injTuples S k,
        (∑ a ∈ S \ (Finset.univ.image u), p a) = M - ∑ j : Fin k, p (u j) := by
      intro u hu
      obtain ⟨hu_pi, hu_inj⟩ := Finset.mem_filter.mp hu
      have hsub : Finset.univ.image u ⊆ S := by
        intro a ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
        exact Fintype.mem_piFinset.mp hu_pi j
      have h1 := Finset.sum_sdiff hsub (f := p)
      have h2 : ∑ a ∈ Finset.univ.image u, p a = ∑ j : Fin k, p (u j) :=
        Finset.sum_image (fun a _ b _ h => hu_inj h)
      linarith
    have hdefect : (∑ u ∈ injTuples S k, (∏ j : Fin k, p (u j)) * (∑ j : Fin k, p (u j))) ≤
        (k : ℝ) * Q * (max 1 M) ^ k := by
      calc ∑ u ∈ injTuples S k, (∏ j : Fin k, p (u j)) * (∑ j : Fin k, p (u j))
          ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S),
              (∏ j : Fin k, p (u j)) * (∑ j : Fin k, p (u j)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
              mul_nonneg (Finset.prod_nonneg fun j _ => hp (u j) (Fintype.mem_piFinset.mp hu j))
                (Finset.sum_nonneg fun j _ => hp (u j) (Fintype.mem_piFinset.mp hu j))
        _ = ∑ j₀ : Fin k, ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S),
              (∏ j : Fin k, p (u j)) * p (u j₀) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ j₀ : Fin k, Q * M ^ (k - 1) := by
            refine Finset.sum_congr rfl fun j₀ _ => ?_
            have hfac : ∀ u : Fin k → ℕ,
                (∏ j : Fin k, p (u j)) * p (u j₀) =
                  ∏ j : Fin k, if j = j₀ then (p (u j)) ^ 2 else p (u j) := by
              intro u
              rw [← Finset.mul_prod_erase Finset.univ (fun j => p (u j)) (Finset.mem_univ j₀),
                ← Finset.mul_prod_erase Finset.univ (fun j => if j = j₀ then (p (u j)) ^ 2 else p (u j))
                  (Finset.mem_univ j₀)]
              simp only [↓reduceIte, pow_two]
              have hrest : ∏ j ∈ Finset.univ.erase j₀, (if j = j₀ then p (u j) * p (u j) else p (u j)) =
                  ∏ j ∈ Finset.univ.erase j₀, p (u j) :=
                Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
              rw [hrest]; ring
            simp_rw [hfac]
            rw [← Finset.prod_univ_sum (fun _ : Fin k => S) (fun j ℓ => if j = j₀ then (p ℓ) ^ 2 else p ℓ)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
            simp only [↓reduceIte]
            have hrest : ∏ j ∈ Finset.univ.erase j₀, (∑ ℓ ∈ S, if j = j₀ then (p ℓ) ^ 2 else p ℓ) =
                M ^ (k - 1) := by
              calc ∏ j ∈ Finset.univ.erase j₀, (∑ ℓ ∈ S, if j = j₀ then (p ℓ) ^ 2 else p ℓ)
                  = ∏ _j ∈ Finset.univ.erase j₀, M :=
                    Finset.prod_congr rfl fun j hj => by
                      simp only [if_neg (Finset.mem_erase.mp hj).1]; rfl
                _ = M ^ (Finset.univ.erase j₀).card := Finset.prod_const M
                _ = M ^ (k - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
            rw [hrest]
        _ = (k : ℝ) * Q * M ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (k : ℝ) * Q * (max 1 M) ^ k := by
            have h1 : M ^ (k - 1) ≤ (max 1 M) ^ (k - 1) := pow_le_pow_left₀ hM_nn (le_max_right 1 M) _
            have h2 : (max 1 M) ^ (k - 1) ≤ (max 1 M) ^ k :=
              pow_le_pow_right₀ (le_max_left 1 M) (Nat.sub_le k 1)
            exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have hstep2 : (∑ t ∈ injTuples S (k + 1), ∏ j : Fin (k + 1), p (t j)) =
        (∑ u ∈ injTuples S k, ∏ j : Fin k, p (u j)) * M -
          ∑ u ∈ injTuples S k, (∏ j : Fin k, p (u j)) * (∑ j : Fin k, p (u j)) := by
      rw [hstep, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu => by rw [hsub_eq u hu, mul_sub]
    rw [hstep2, pow_succ]
    have hmul : (M ^ k - ∑ u ∈ injTuples S k, ∏ j : Fin k, p (u j)) * M ≤
        ((k : ℝ) ^ 2 * Q * (max 1 M) ^ k) * (max 1 M) :=
      mul_le_mul ih (le_max_right 1 M) hM_nn (by positivity)
    have hM1 : (1 : ℝ) ≤ max 1 M := le_max_left 1 M
    have hpow_le : (max 1 M) ^ k ≤ (max 1 M) ^ (k + 1) :=
      pow_le_pow_right₀ hM1 (Nat.le_succ k)
    have hdef2 : (k : ℝ) * Q * (max 1 M) ^ k ≤ (k : ℝ) * Q * (max 1 M) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hcoef : ((k : ℝ) ^ 2 + (k : ℝ)) * Q * (max 1 M) ^ (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * Q * (max 1 M) ^ (k + 1) := by
      have h1 : (k : ℝ) ^ 2 + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hnn : 0 ≤ Q * (max 1 M) ^ (k + 1) := by positivity
      calc ((k : ℝ) ^ 2 + (k : ℝ)) * Q * (max 1 M) ^ (k + 1)
          = ((k : ℝ) ^ 2 + (k : ℝ)) * (Q * (max 1 M) ^ (k + 1)) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (Q * (max 1 M) ^ (k + 1)) := mul_le_mul_of_nonneg_right h1 hnn
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * Q * (max 1 M) ^ (k + 1) := by ring
    have hpow_succ : (max 1 M) ^ k * max 1 M = (max 1 M) ^ (k + 1) := (pow_succ _ k).symm
    have hre1 : (M ^ k - ∑ u ∈ injTuples S k, ∏ j : Fin k, p (u j)) * M =
        M ^ k * M - (∑ u ∈ injTuples S k, ∏ j : Fin k, p (u j)) * M := by ring
    have hre2 : ((k : ℝ) ^ 2 * Q * (max 1 M) ^ k) * max 1 M =
        (k : ℝ) ^ 2 * Q * (max 1 M) ^ (k + 1) := by rw [mul_assoc, hpow_succ]
    have hre3 : (k : ℝ) ^ 2 * Q * (max 1 M) ^ (k + 1) + (k : ℝ) * Q * (max 1 M) ^ (k + 1) =
        ((k : ℝ) ^ 2 + (k : ℝ)) * Q * (max 1 M) ^ (k + 1) := by ring
    linarith only [hmul, hre1, hre2, hre3, hdefect, hdef2, hcoef]

/-! ### Part 4: 3-state (`Fin 3`) high-prime product model for nonnegativity -/

/-- Exact marginal identity for the 3-state product model on `L_hi`:
conditioning `ω ℓ = 1` on a prescribed subset `S ⊆ L_hi` gives
`(∏ ℓ ∈ S, pEvent ℓ)` times the masked Bernoulli sieve mass over `h_hi ⊆ L_hi`. -/
private lemma hi_model_marginal
    (L_hi : Finset ℕ) (g pEvent : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ L_hi)
    (ψ : Finset ℕ → ℝ) :
    let stateProb : ℕ → Fin 3 → ℝ := fun ℓ c =>
      match c with
      | ⟨0, _⟩ => g ℓ
      | ⟨1, _⟩ => pEvent ℓ
      | ⟨2, _⟩ => 1 - g ℓ - pEvent ℓ
    let hiProb : (L_hi → Fin 3) → ℝ := fun ω => ∏ ℓ : L_hi, stateProb ℓ.1 (ω ℓ)
    let hiHit : (L_hi → Fin 3) → Finset ℕ := fun ω =>
      (Finset.univ.filter (fun ℓ : L_hi => ω ℓ = 0)).image Subtype.val
    (∑ ω : L_hi → Fin 3,
      hiProb ω * (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0) * ψ (hiHit ω)) =
    (∏ ℓ ∈ S, pEvent ℓ) *
      ∑ h_hi ∈ L_hi.powerset,
        sieveMass L_hi (fun ℓ => if ℓ ∈ S then 0 else g ℓ) h_hi * ψ h_hi := by
  intro stateProb hiProb hiHit
  -- Fiber LHS over hiHit ω ∈ L_hi.powerset
  have hfib : (∑ ω : L_hi → Fin 3,
      hiProb ω * (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0) * ψ (hiHit ω)) =
      ∑ h_hi ∈ L_hi.powerset,
        (∑ ω ∈ Finset.univ.filter (fun ω : L_hi → Fin 3 => hiHit ω = h_hi),
          hiProb ω * (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0)) * ψ h_hi := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := L_hi.powerset) (g := hiHit)]
    · refine Finset.sum_congr rfl fun h_hi _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    · intro ω _
      refine Finset.mem_powerset.mpr ?_
      intro ℓ hℓ
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hℓ
      exact x.2
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h_hi hh_hi => ?_
  rw [← mul_assoc]
  congr 1
  have hh_sub : h_hi ⊆ L_hi := Finset.mem_powerset.mp hh_hi
  by_cases hdisj : Disjoint S h_hi
  · -- Disjoint case: factor over L_hi using Fintype.prod_sum!
    have hchar : ∀ ω : L_hi → Fin 3,
        (if hiHit ω = h_hi then (1 : ℝ) else 0) *
          (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0) =
        ∏ ℓ : L_hi,
          if ℓ.1 ∈ h_hi then (if ω ℓ = 0 then (1 : ℝ) else 0)
          else if ℓ.1 ∈ S then (if ω ℓ = 1 then (1 : ℝ) else 0)
          else (if ω ℓ ≠ 0 then (1 : ℝ) else 0) := by
      intro ω
      have hhit_iff : hiHit ω = h_hi ↔ ∀ ℓ : L_hi, (ω ℓ = 0 ↔ ℓ.1 ∈ h_hi) := by
        constructor
        · intro heq ℓ
          rw [← heq]
          simp only [hiHit, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h0 => ⟨ℓ, h0, rfl⟩, fun ⟨x, hx0, hxv⟩ => by
            have : x = ℓ := Subtype.ext hxv; rwa [← this]⟩
        · intro hall
          ext x
          simp only [hiHit, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ℓ, h0, rfl⟩; exact (hall ℓ).mp h0
          · intro hx; exact ⟨⟨x, hh_sub hx⟩, (hall ⟨x, hh_sub hx⟩).mpr hx, rfl⟩
      by_cases hgood : hiHit ω = h_hi ∧ (∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1)
      · rw [if_pos hgood.1, if_pos hgood.2, mul_one]
        symm
        refine Finset.prod_eq_one fun ℓ _ => ?_
        have h0 := (hhit_iff.mp hgood.1) ℓ
        by_cases h1 : ℓ.1 ∈ h_hi
        · rw [if_pos h1, if_pos (h0.mpr h1)]
        · rw [if_neg h1]
          by_cases h2 : ℓ.1 ∈ S
          · obtain ⟨_, hω1⟩ := hgood.2 ℓ.1 h2
            rw [if_pos h2, if_pos hω1]
          · rw [if_neg h2, if_pos (fun hz => h1 (h0.mp hz))]
      · have hL0 : (if hiHit ω = h_hi then (1 : ℝ) else 0) *
            (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0) = 0 := by
          by_cases hA : hiHit ω = h_hi
          · have hB : ¬ (∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1) := fun h => hgood ⟨hA, h⟩
            simp [hA, hB]
          · simp [hA]
        rw [hL0]
        symm
        by_cases hA : hiHit ω = h_hi
        · have hB : ¬ (∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1) := fun h => hgood ⟨hA, h⟩
          push Not at hB
          obtain ⟨x, hxS, hxne⟩ := hB
          have hxL : x ∈ L_hi := hS hxS
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨x, hxL⟩) ?_
          rw [if_neg (Finset.disjoint_left.mp hdisj hxS), if_pos hxS, if_neg (hxne hxL)]
        · rw [hhit_iff] at hA
          push Not at hA
          obtain ⟨ℓ, hℓ⟩ := hA
          refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
          by_cases h1 : ℓ.1 ∈ h_hi
          · have hne0 : ω ℓ ≠ 0 := by tauto
            rw [if_pos h1, if_neg hne0]
          · have heq0 : ω ℓ = 0 := by tauto
            rw [if_neg h1]
            by_cases h2 : ℓ.1 ∈ S
            · rw [if_pos h2, if_neg (by rw [heq0]; decide)]
            · rw [if_neg h2, if_neg (by simp [heq0])]
    have hsum_prod : (∑ ω ∈ Finset.univ.filter (fun ω : L_hi → Fin 3 => hiHit ω = h_hi),
        hiProb ω * (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0)) =
        ∏ ℓ : L_hi, ∑ c : Fin 3, stateProb ℓ.1 c *
          (if ℓ.1 ∈ h_hi then (if c = 0 then (1 : ℝ) else 0)
           else if ℓ.1 ∈ S then (if c = 1 then (1 : ℝ) else 0)
           else (if c ≠ 0 then (1 : ℝ) else 0)) := by
      rw [Fintype.prod_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.prod_mul_distrib]
      have hfactor : hiProb ω *
          ((if hiHit ω = h_hi then (1 : ℝ) else 0) *
            (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0)) =
          (∏ ℓ : L_hi, stateProb ℓ.1 (ω ℓ)) *
            (∏ ℓ : L_hi, if ℓ.1 ∈ h_hi then (if ω ℓ = 0 then (1 : ℝ) else 0)
              else if ℓ.1 ∈ S then (if ω ℓ = 1 then (1 : ℝ) else 0)
              else (if ω ℓ ≠ 0 then (1 : ℝ) else 0)) := by
        rw [← hchar ω]
      rw [← hfactor]
      by_cases hA : hiHit ω = h_hi <;> simp [hA]
    rw [hsum_prod]
    have hcoord : ∀ ℓ : L_hi,
        (∑ c : Fin 3, stateProb ℓ.1 c *
          (if ℓ.1 ∈ h_hi then (if c = 0 then (1 : ℝ) else 0)
           else if ℓ.1 ∈ S then (if c = 1 then (1 : ℝ) else 0)
           else (if c ≠ 0 then (1 : ℝ) else 0))) =
        (if ℓ.1 ∈ S then pEvent ℓ.1 else 1) *
          (if ℓ.1 ∈ h_hi then (if ℓ.1 ∈ S then 0 else g ℓ.1)
           else 1 - (if ℓ.1 ∈ S then 0 else g ℓ.1)) := by
      intro ℓ
      rw [Fin.sum_univ_three]
      by_cases h1 : ℓ.1 ∈ h_hi
      · have hnotS : ℓ.1 ∉ S := Finset.disjoint_right.mp hdisj h1
        simp [stateProb, h1, hnotS]
      · by_cases h2 : ℓ.1 ∈ S
        · simp [stateProb, h1, h2]
        · simp only [stateProb, h1, h2, ↓reduceIte, Fin.isValue]
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          simp only [ne_eq, not_true_eq_false, h10, h20, not_false_eq_true, ↓reduceIte]
          ring
    simp_rw [hcoord]
    rw [Finset.prod_mul_distrib, Finset.prod_coe_sort L_hi (fun ℓ => if ℓ ∈ S then pEvent ℓ else 1),
      Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS,
      Finset.prod_coe_sort L_hi (fun ℓ => if ℓ ∈ h_hi then (if ℓ ∈ S then 0 else g ℓ)
        else 1 - (if ℓ ∈ S then 0 else g ℓ))]
    rfl
  · -- Non-disjoint case: both sides vanish
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨x, hxS, hxh⟩ := hdisj
    have hL : (∑ ω ∈ Finset.univ.filter (fun ω : L_hi → Fin 3 => hiHit ω = h_hi),
        hiProb ω * (if ∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hhit := (Finset.mem_filter.mp hω).2
      have hx0 : ω ⟨x, hS hxS⟩ = 0 := by
        rw [← hhit] at hxh
        obtain ⟨y, hy0, hyx⟩ := Finset.mem_image.mp hxh
        have hy_eq0 : ω y = 0 := (Finset.mem_filter.mp hy0).2
        have : y = ⟨x, hS hxS⟩ := Subtype.ext hyx
        rwa [← this]
      have hfalse : ¬ (∀ ℓ ∈ S, ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1) := by
        intro hall
        obtain ⟨_, h1⟩ := hall x hxS
        rw [hx0] at h1
        exact absurd h1 (by decide)
      rw [if_neg hfalse, mul_zero]
    have hR : sieveMass L_hi (fun ℓ => if ℓ ∈ S then 0 else g ℓ) h_hi = 0 :=
      Finset.prod_eq_zero (hS hxS) (by simp [hxh, hxS])
    rw [hL, hR, mul_zero]

/-- Recombination & nonnegativity of the high-prime conditional expectation `Q(h_lo)`. -/
private lemma hi_model_recombined_nonneg
    {m deg : ℕ} (L_hi : Finset ℕ) (I : Fin m → Finset ℕ)
    (hI_sub : ∀ i, I i ⊆ L_hi) (_hI_disj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (g : ℕ → ℝ) (pEvent : ℕ → ℝ)
    (hg_nn : ∀ ℓ ∈ L_hi, 0 ≤ g ℓ) (hp_nn : ∀ ℓ ∈ L_hi, 0 ≤ pEvent ℓ)
    (hsum_le1 : ∀ ℓ ∈ L_hi, g ℓ + pEvent ℓ ≤ 1)
    (coeff : (Fin m → ℕ) → ℝ)
    (hF_nn : ∀ v : Fin m → ℕ, 0 ≤ evalFalling coeff deg v)
    (P : Finset ℕ → ℝ) (h_lo : Finset ℕ) :
    0 ≤ ∑ r ∈ MultiIdx m deg, coeff r *
      ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
        (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
          ∑ h_hi ∈ L_hi.powerset,
            sieveMass L_hi (fun ℓ =>
              if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
              then 0 else g ℓ) h_hi *
              (P (h_lo ∪ h_hi)) ^ 2 := by
  let stateProb : ℕ → Fin 3 → ℝ := fun ℓ c =>
    match c with
    | ⟨0, _⟩ => g ℓ
    | ⟨1, _⟩ => pEvent ℓ
    | ⟨2, _⟩ => 1 - g ℓ - pEvent ℓ
  let hiProb : (L_hi → Fin 3) → ℝ := fun ω => ∏ ℓ : L_hi, stateProb ℓ.1 (ω ℓ)
  let hiHit : (L_hi → Fin 3) → Finset ℕ := fun ω =>
    (Finset.univ.filter (fun ℓ : L_hi => ω ℓ = 0)).image Subtype.val
  let hiB : (L_hi → Fin 3) → Fin m → ℕ := fun ω i =>
    ((I i).filter (fun ℓ => ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1)).card
  have hprob_nn : ∀ ω : L_hi → Fin 3, 0 ≤ hiProb ω := fun ω =>
    Finset.prod_nonneg fun ℓ _ => by
      match h : ω ℓ with
      | ⟨0, _⟩ => exact hg_nn ℓ.1 ℓ.2
      | ⟨1, _⟩ => exact hp_nn ℓ.1 ℓ.2
      | ⟨2, _⟩ => dsimp only [stateProb]; linarith [hsum_le1 ℓ.1 ℓ.2]
  have hnonneg : 0 ≤ ∑ ω : L_hi → Fin 3,
      hiProb ω * evalFalling coeff deg (hiB ω) * (P (h_lo ∪ hiHit ω)) ^ 2 :=
    Finset.sum_nonneg fun ω _ =>
      mul_nonneg (mul_nonneg (hprob_nn ω) (hF_nn (hiB ω))) (sq_nonneg _)
  refine hnonneg.trans_eq ?_
  -- Expand evalFalling and swap sums using hi_model_marginal
  have hexp : ∀ ω : L_hi → Fin 3,
      evalFalling coeff deg (hiB ω) =
        ∑ r ∈ MultiIdx m deg, coeff r *
          ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            if ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1
            then (1 : ℝ) else 0 := by
    intro ω
    unfold evalFalling
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hprod : ∏ i : Fin m, ((hiB ω i).descFactorial (r i) : ℝ) =
        ∏ i : Fin m, ∑ ti ∈ injTuples (I i) (r i),
          if (∀ j : Fin (r i), ∃ hℓ : ti j ∈ L_hi, ω ⟨ti j, hℓ⟩ = 1) then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun i _ => by
        dsimp only [hiB]
        convert descFactorial_filter_eq_sum (I i) (fun ℓ => ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1) (r i)
    rw [hprod]
    refine (Finset.prod_univ_sum (t := fun i : Fin m => injTuples (I i) (r i))
      (f := fun i ti => if (∀ j : Fin (r i), ∃ hℓ : ti j ∈ L_hi, ω ⟨ti j, hℓ⟩ = 1) then (1 : ℝ) else 0)).trans ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hall : ∀ i : Fin m, ∀ j : Fin (r i), ∃ hℓ : t i j ∈ L_hi, ω ⟨t i j, hℓ⟩ = 1
    · have hS : ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
          ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 := by
        intro ℓ hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact hall i j
      rw [if_pos hS]
      exact Finset.prod_eq_one fun i _ => if_pos (hall i)
    · have hS : ¬ (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
          ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1) := by
        intro h; apply hall; intro i j
        exact h (t i j) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
      rw [if_neg hS]
      push Not at hall
      obtain ⟨i, j, hj⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => ?_)
      obtain ⟨hℓ, hω⟩ := h j
      exact hj hℓ hω
  have hrew : (∑ ω : L_hi → Fin 3,
      hiProb ω * evalFalling coeff deg (hiB ω) * (P (h_lo ∪ hiHit ω)) ^ 2) =
      ∑ ω : L_hi → Fin 3, ∑ r ∈ MultiIdx m deg,
        coeff r * ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          hiProb ω * (if ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
              ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0) * (P (h_lo ∪ hiHit ω)) ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hexp ω, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm (hiProb ω), mul_assoc (coeff r), Finset.mul_sum, Finset.sum_mul]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  let body : (L_hi → Fin 3) → ((i : Fin m) → Fin (r i) → ℕ) → ℝ := fun ω t =>
    hiProb ω * (if ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
        ∃ hℓ : ℓ ∈ L_hi, ω ⟨ℓ, hℓ⟩ = 1 then (1 : ℝ) else 0) * (P (h_lo ∪ hiHit ω)) ^ 2
  refine (Finset.sum_comm (s := (Finset.univ : Finset (L_hi → Fin 3)))
    (t := Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i))) (f := body)).trans ?_
  refine Finset.sum_congr rfl fun t ht => ?_
  have hS_sub : Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)) ⊆ L_hi := by
    intro ℓ hℓ
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hI_sub i (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
  have hmarg := hi_model_marginal L_hi g pEvent
    (Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))) hS_sub
    (fun h_hi => (P (h_lo ∪ h_hi)) ^ 2)
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans hmarg
  dsimp only [body, hiProb, stateProb, hiHit]
  congr 2
  split_ifs <;> rfl

/-- Factorization of `sieveMass` across a disjoint union `L_lo ∪ L_hi`. -/
private lemma sieveMass_union_sum
    (L_lo L_hi : Finset ℕ) (hdisj : Disjoint L_lo L_hi)
    (g : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    (∑ h ∈ (L_lo ∪ L_hi).powerset, sieveMass (L_lo ∪ L_hi) g h * f h) =
    ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo g h_lo *
      ∑ h_hi ∈ L_hi.powerset, sieveMass L_hi g h_hi * f (h_lo ∪ h_hi) := by
  have hsplit : ∀ h_lo ∈ L_lo.powerset, ∀ h_hi ∈ L_hi.powerset,
      sieveMass (L_lo ∪ L_hi) g (h_lo ∪ h_hi) =
        sieveMass L_lo g h_lo * sieveMass L_hi g h_hi := by
    intro h_lo hlo h_hi hhi
    unfold sieveMass
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hnot : ℓ ∉ h_hi := fun h => Finset.disjoint_left.mp hdisj hℓ (Finset.mem_powerset.mp hhi h)
      simp [Finset.mem_union, hnot]
    · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hnot : ℓ ∉ h_lo := fun h => Finset.disjoint_right.mp hdisj hℓ (Finset.mem_powerset.mp hlo h)
      simp [Finset.mem_union, hnot]
  have hrhs_pull : (∑ h_lo ∈ L_lo.powerset, sieveMass L_lo g h_lo *
        ∑ h_hi ∈ L_hi.powerset, sieveMass L_hi g h_hi * f (h_lo ∪ h_hi)) =
      ∑ p ∈ L_lo.powerset ×ˢ L_hi.powerset,
        sieveMass L_lo g p.1 * (sieveMass L_hi g p.2 * f (p.1 ∪ p.2)) := by
    symm
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun h_lo _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  rw [hrhs_pull]
  refine Finset.sum_bij (fun h _ => (h ∩ L_lo, h ∩ L_hi)) ?_ ?_ ?_ ?_
  · intro h _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro h₁ hh₁ h₂ hh₂ hEq
    have h1 : h₁ ∩ L_lo = h₂ ∩ L_lo := congrArg Prod.fst hEq
    have h2 : h₁ ∩ L_hi = h₂ ∩ L_hi := congrArg Prod.snd hEq
    have hu1 : h₁ = (h₁ ∩ L_lo) ∪ (h₁ ∩ L_hi) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hh₁)]
    have hu2 : h₂ = (h₂ ∩ L_lo) ∪ (h₂ ∩ L_hi) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hh₂)]
    rw [hu1, hu2, h1, h2]
  · intro p hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_product.mp hp
    refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp hlo) (Finset.mem_powerset.mp hhi)), ?_⟩
    ext1 <;> dsimp only
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hlo),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left (Finset.mem_powerset.mp hhi)),
        Finset.union_empty]
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hhi),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left (Finset.mem_powerset.mp hlo)),
        Finset.empty_union]
  · intro h hh
    dsimp only
    have hu : (h ∩ L_lo) ∪ (h ∩ L_hi) = h := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hh)]
    have hsp := hsplit (h ∩ L_lo) (Finset.mem_powerset.mpr Finset.inter_subset_right)
      (h ∩ L_hi) (Finset.mem_powerset.mpr Finset.inter_subset_right)
    rw [hu] at hsp
    rw [hsp, hu, mul_assoc]

/-! ### Part 5: Mertens interval sums and Selberg normalizer bounds -/

/-- Telescoping tail bound: `∑_{k ∈ Ioc A B} 1 / (k * (k - 1)) ≤ 1 / A` for `1 ≤ A`. -/
private lemma sum_inv_mul_pred_le {A B : ℕ} (hA : 1 ≤ A) :
    (∑ k ∈ Finset.Ioc A B, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 / (A : ℝ) := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · obtain ⟨d, rfl⟩ : ∃ d, B = A + d := ⟨B - A, by omega⟩
    have htele : ∀ n : ℕ,
        (∑ k ∈ Finset.Ioc A (A + n), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) =
          1 / (A : ℝ) - 1 / ((A + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show A + (n + 1) = (A + n) + 1 by omega,
          Finset.sum_Ioc_succ_top (by omega : A ≤ A + n), ih]
        have h1 : ((A + n : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((A + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hstep : (1 : ℝ) / (((A + n + 1 : ℕ) : ℝ) * (((A + n + 1 : ℕ) : ℝ) - 1)) =
            1 / ((A + n : ℕ) : ℝ) - 1 / ((A + n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [show (A : ℝ) + n ≠ 0 by positivity, show (A : ℝ) + n + 1 ≠ 0 by positivity]; ring
        rw [hstep]; ring
    rw [htele d]
    have hnn : (0 : ℝ) ≤ 1 / ((A + d : ℕ) : ℝ) := by positivity
    linarith

/-- Mertens estimate for `∑_{ℓ ∈ intervalPrimes x a b} eventProb isQ ℓ = log(b/a) + O(1/log x)`. -/
private lemma interval_prob_sum_approx (hPM : HasPNTAndMertens)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (isQ : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |(∑ ℓ ∈ intervalPrimes x a b, eventProb isQ ℓ) - Real.log (b / a)| ≤ C / Real.log x ∧
        (∑ ℓ ∈ intervalPrimes x a b, (eventProb isQ ℓ) ^ 2) ≤ 16 / x ^ a := by
  obtain ⟨_, ⟨cM, C₂, hC₂, hM2⟩, ⟨c₁, C₃, hC₃, hM3⟩, _⟩ := hPM
  let x₀ : ℝ := max 10 (max ((4 : ℝ) ^ (1 / a)) (Real.exp (2 / a)))
  let C : ℝ := 4 * (C₂ + C₃) / a + 4 / a
  refine ⟨C, by positivity, x₀, le_max_left _ _, fun x hx => ?_⟩
  have hx10 : 10 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxa_ge4 : 4 ≤ x ^ a := by
    have h1 : (4 : ℝ) ^ (1 / a) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / a)) ^ a := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel ha.ne', Real.rpow_one]
      _ ≤ x ^ a := Real.rpow_le_rpow (by positivity) h1 ha.le
  have hxb_ge4 : 4 ≤ x ^ b := hxa_ge4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hab.le)
  have hxa_ge_log : Real.log x ≤ (1 / a) * x ^ a := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos a)
    rw [Real.log_rpow hxpos] at h1
    calc Real.log x = (1 / a) * (a * Real.log x) := by field_simp [ha.ne']
      _ ≤ (1 / a) * x ^ a := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Tail sum bound: ∑_{ℓ ∈ intervalPrimes} 1/(ℓ(ℓ-1)) ≤ 1/⌊x^a⌋₊ ≤ 2/x^a
  have hfl_a_ge2 : 2 ≤ ⌊x ^ a⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl_a_half : x ^ a / 2 ≤ (⌊x ^ a⌋₊ : ℝ) := by
    have h1 := (Nat.lt_floor_add_one (x ^ a)).le
    linarith
  have htail_1 : (∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ≤ 2 / x ^ a := by
    have hsub : intervalPrimes x a b ⊆ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ := Finset.filter_subset _ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_of_lt (lt_of_le_of_lt hfl_a_ge2 (Finset.mem_Ioc.mp hk).1)
      have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      exact div_nonneg zero_le_one hpos.le
    refine (h1.trans (sum_inv_mul_pred_le (by omega))).trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    linarith
  -- Second assertion: ∑ (eventProb)^2 ≤ 16 / x^a
  have hsq_bd : (∑ ℓ ∈ intervalPrimes x a b, (eventProb isQ ℓ) ^ 2) ≤ 16 / x ^ a := by
    have hterm : ∀ ℓ ∈ intervalPrimes x a b,
        (eventProb isQ ℓ) ^ 2 ≤ 8 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
      intro ℓ hℓ
      have hℓ4 : (4 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hxa_ge4 ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1
      have hnum : (eventRootCount isQ ℓ : ℝ) ≤ 2 := by
        unfold eventRootCount; cases isQ <;> split_ifs <;> norm_num
      have hnum_nn : 0 ≤ (eventRootCount isQ ℓ : ℝ) := Nat.cast_nonneg _
      have hden_pos : 0 < (ℓ : ℝ) - 1 := by linarith
      have h1 : (eventProb isQ ℓ) ^ 2 ≤ (2 / ((ℓ : ℝ) - 1)) ^ 2 := by
        unfold eventProb
        exact pow_le_pow_left₀ (div_nonneg hnum_nn hden_pos.le)
          (div_le_div_of_nonneg_right hnum hden_pos.le) 2
      refine h1.trans ?_
      rw [div_pow, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hden_pos) (mul_pos (by linarith) hden_pos)]
      nlinarith
    calc (∑ ℓ ∈ intervalPrimes x a b, (eventProb isQ ℓ) ^ 2)
        ≤ ∑ ℓ ∈ intervalPrimes x a b, 8 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) :=
          Finset.sum_le_sum hterm
      _ = 8 * ∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ 8 * (2 / x ^ a) := mul_le_mul_of_nonneg_left htail_1 (by norm_num)
      _ = 16 / x ^ a := by ring
  refine ⟨?_, hsq_bd⟩
  -- First assertion: Mertens difference on (x^a, x^b]
  have hlog_a : Real.log (x ^ a) = a * Real.log x := Real.log_rpow hxpos a
  have hlog_b : Real.log (x ^ b) = b * Real.log x := Real.log_rpow hxpos b
  have hlog_ratio : Real.log (Real.log (x ^ b)) - Real.log (Real.log (x ^ a)) =
      Real.log (b / a) := by
    rw [hlog_b, hlog_a, Real.log_mul (by linarith) hlogx_pos.ne',
      Real.log_mul ha.ne' hlogx_pos.ne', Real.log_div (by linarith) ha.ne']
    ring
  have hinv_xa : 2 / x ^ a ≤ (2 / a) / Real.log x := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos a) hlogx_pos]
    calc 2 * Real.log x ≤ 2 * ((1 / a) * x ^ a) := mul_le_mul_of_nonneg_left hxa_ge_log (by norm_num)
      _ = 2 / a * x ^ a := by ring
  have hsub_set : (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime ⊆
      (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime := by
    intro ℓ hℓ
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hℓ
    have hfl : ⌊x ^ a⌋₊ ≤ ⌊x ^ b⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hab.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hp⟩
  have hsdiff_eq : intervalPrimes x a b =
      (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime \
        (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime := by
    have hfl : ⌊x ^ a⌋₊ ≤ ⌊x ^ b⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hab.le)
    ext ℓ
    simp only [intervalPrimes, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    by_cases hp : ℓ.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  cases isQ
  · -- Linear case: eventProb false ℓ = 1 / (ℓ - 1) = 1 / ℓ + 1 / (ℓ (ℓ - 1))
    have hsplit : (∑ ℓ ∈ intervalPrimes x a b, eventProb false ℓ) =
        (∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / (ℓ : ℝ)) +
          ∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ4 : (4 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hxa_ge4 ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1
      unfold eventProb eventRootCount
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
      field_simp [show (ℓ : ℝ) ≠ 0 by linarith, show (ℓ : ℝ) - 1 ≠ 0 by linarith]
      ring
    have hsum_diff : (∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / (ℓ : ℝ)) =
        (∑ ℓ ∈ (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
          ∑ ℓ ∈ (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ) := by
      rw [hsdiff_eq, Finset.sum_sdiff_eq_sub hsub_set]
    have hMb := hM2 (x ^ b) (by linarith)
    have hMa := hM2 (x ^ a) (by linarith)
    have hC2_b : C₂ / Real.log (x ^ b) ≤ (C₂ / a) / Real.log x := by
      rw [hlog_b, div_div]
      exact div_le_div_of_nonneg_left hC₂.le (mul_pos ha hlogx_pos)
        (mul_le_mul_of_nonneg_right hab.le hlogx_pos.le)
    have hC2_a : C₂ / Real.log (x ^ a) = (C₂ / a) / Real.log x := by
      rw [hlog_a, div_div]
    have htail_nn : 0 ≤ ∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) :=
      Finset.sum_nonneg fun ℓ hℓ => by
        have hℓ4 : (4 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hxa_ge4 ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1
        have : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
        positivity
    rw [hsplit, hsum_diff]
    have hM_diff : |((∑ ℓ ∈ (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
          ∑ ℓ ∈ (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
          Real.log (b / a)| ≤ (2 * C₂ / a) / Real.log x := by
      have hre : ((∑ ℓ ∈ (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
            ∑ ℓ ∈ (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
            Real.log (b / a) =
          ((∑ ℓ ∈ (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
            (Real.log (Real.log (x ^ b)) + cM)) -
          ((∑ ℓ ∈ (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
            (Real.log (Real.log (x ^ a)) + cM)) := by
        rw [← hlog_ratio]; ring
      rw [hre]
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ C₂ / Real.log (x ^ b) + C₂ / Real.log (x ^ a) := add_le_add hMb hMa
        _ ≤ (C₂ / a) / Real.log x + (C₂ / a) / Real.log x := add_le_add hC2_b hC2_a.le
        _ = (2 * C₂ / a) / Real.log x := by ring
    have htri : |((∑ ℓ ∈ (Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
          ∑ ℓ ∈ (Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) +
          (∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) - Real.log (b / a)| ≤
        (2 * C₂ / a) / Real.log x + (2 / a) / Real.log x := by
      rw [show ∀ u v w : ℝ, u + v - w = (u - w) + v by intros; ring]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ = |_| + _ := by rw [abs_of_nonneg htail_nn]
        _ ≤ (2 * C₂ / a) / Real.log x + (2 / a) / Real.log x :=
            add_le_add hM_diff (htail_1.trans hinv_xa)
    refine htri.trans ?_
    have hC_ge : 2 * C₂ / a + 2 / a ≤ C := by
      have hCeq : C = 4 * (C₂ / a) + 4 * (C₃ / a) + 4 * (1 / a) := by dsimp only [C]; ring
      have hL : 2 * C₂ / a + 2 / a = 2 * (C₂ / a) + 2 * (1 / a) := by ring
      have h1 : 0 < C₂ / a := div_pos hC₂ ha
      have h2 : 0 < C₃ / a := div_pos hC₃ ha
      have h3 : 0 < 1 / a := div_pos one_pos ha
      linarith only [hCeq, hL, h1, h2, h3]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hC_ge hlogx_pos.le
  · -- Quadratic case: eventProb true ℓ = (if ℓ % 4 = 1 then 2 / ℓ + 2 / (ℓ (ℓ - 1)) else 0)
    have hsplit : (∑ ℓ ∈ intervalPrimes x a b, eventProb true ℓ) =
        2 * (∑ ℓ ∈ (intervalPrimes x a b).filter (fun ℓ => ℓ % 4 = 1), (1 : ℝ) / (ℓ : ℝ)) +
          ∑ ℓ ∈ intervalPrimes x a b,
            if ℓ % 4 = 1 then 2 * ((1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ4 : (4 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hxa_ge4 ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1
      unfold eventProb eventRootCount
      by_cases hm4 : ℓ % 4 = 1
      · simp only [↓reduceIte, hm4, Nat.cast_ofNat]
        field_simp [show (ℓ : ℝ) ≠ 0 by linarith, show (ℓ : ℝ) - 1 ≠ 0 by linarith]
        ring
      · simp [hm4]
    have hsub4 : ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1) ⊆
        ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1) :=
      Finset.filter_subset_filter _ hsub_set
    have hsdiff4 : (intervalPrimes x a b).filter (fun ℓ => ℓ % 4 = 1) =
        ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1) \
          ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1) := by
      ext ℓ
      simp only [hsdiff_eq, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    have hsum_diff : (∑ ℓ ∈ (intervalPrimes x a b).filter (fun ℓ => ℓ % 4 = 1), (1 : ℝ) / (ℓ : ℝ)) =
        (∑ ℓ ∈ ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
            (1 : ℝ) / (ℓ : ℝ)) -
          ∑ ℓ ∈ ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
            (1 : ℝ) / (ℓ : ℝ) := by
      rw [hsdiff4, Finset.sum_sdiff_eq_sub hsub4]
    have hMb := hM3 (x ^ b) (by linarith)
    have hMa := hM3 (x ^ a) (by linarith)
    have hC3_b : C₃ / Real.log (x ^ b) ≤ (C₃ / a) / Real.log x := by
      rw [hlog_b, div_div]
      exact div_le_div_of_nonneg_left hC₃.le (mul_pos ha hlogx_pos)
        (mul_le_mul_of_nonneg_right hab.le hlogx_pos.le)
    have hC3_a : C₃ / Real.log (x ^ a) = (C₃ / a) / Real.log x := by
      rw [hlog_a, div_div]
    have htail_nn : 0 ≤ ∑ ℓ ∈ intervalPrimes x a b,
        if ℓ % 4 = 1 then 2 * ((1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) else 0 :=
      Finset.sum_nonneg fun ℓ hℓ => by
        split_ifs
        · have hℓ4 : (4 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hxa_ge4 ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1
          have : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
          positivity
        · exact le_rfl
    have htail_le : (∑ ℓ ∈ intervalPrimes x a b,
        if ℓ % 4 = 1 then 2 * ((1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) else 0) ≤ (4 / a) / Real.log x := by
      calc _ ≤ ∑ ℓ ∈ intervalPrimes x a b, 2 * ((1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) :=
            Finset.sum_le_sum fun ℓ hℓ => by
              split_ifs
              · exact le_rfl
              · have hℓ4 : (4 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt hxa_ge4 ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1
                have : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
                positivity
        _ = 2 * ∑ ℓ ∈ intervalPrimes x a b, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (2 / x ^ a) := mul_le_mul_of_nonneg_left htail_1 (by norm_num)
        _ ≤ 2 * ((2 / a) / Real.log x) := mul_le_mul_of_nonneg_left hinv_xa (by norm_num)
        _ = (4 / a) / Real.log x := by ring
    rw [hsplit, hsum_diff]
    have hM_diff : |2 * ((∑ ℓ ∈ ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
          (1 : ℝ) / (ℓ : ℝ)) -
        ∑ ℓ ∈ ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
          (1 : ℝ) / (ℓ : ℝ)) - Real.log (b / a)| ≤ (4 * C₃ / a) / Real.log x := by
      have hre : 2 * ((∑ ℓ ∈ ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
            (1 : ℝ) / (ℓ : ℝ)) -
          ∑ ℓ ∈ ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
            (1 : ℝ) / (ℓ : ℝ)) - Real.log (b / a) =
          2 * (((∑ ℓ ∈ ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
              (1 : ℝ) / (ℓ : ℝ)) - ((1 / 2 : ℝ) * Real.log (Real.log (x ^ b)) + c₁)) -
            ((∑ ℓ ∈ ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
              (1 : ℝ) / (ℓ : ℝ)) - ((1 / 2 : ℝ) * Real.log (Real.log (x ^ a)) + c₁))) := by
        rw [← hlog_ratio]; ring
      rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |_ - _| ≤ 2 * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
        _ ≤ 2 * (C₃ / Real.log (x ^ b) + C₃ / Real.log (x ^ a)) :=
            mul_le_mul_of_nonneg_left (add_le_add hMb hMa) (by norm_num)
        _ ≤ 2 * ((C₃ / a) / Real.log x + (C₃ / a) / Real.log x) :=
            mul_le_mul_of_nonneg_left (add_le_add hC3_b hC3_a.le) (by norm_num)
        _ = (4 * C₃ / a) / Real.log x := by ring
    -- Note: C = 4*(C₂+C₃)/a + 4/a ≥ (4*C₃+4)/a
    have htri : |2 * ((∑ ℓ ∈ ((Finset.range (⌊x ^ b⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
          (1 : ℝ) / (ℓ : ℝ)) -
        ∑ ℓ ∈ ((Finset.range (⌊x ^ a⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ % 4 = 1),
          (1 : ℝ) / (ℓ : ℝ)) +
        (∑ ℓ ∈ intervalPrimes x a b,
          if ℓ % 4 = 1 then 2 * ((1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) else 0) - Real.log (b / a)| ≤
        (4 * C₃ / a) / Real.log x + (4 / a) / Real.log x := by
      rw [show ∀ u v w : ℝ, u + v - w = (u - w) + v by intros; ring]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ = |_| + _ := by rw [abs_of_nonneg htail_nn]
        _ ≤ (4 * C₃ / a) / Real.log x + (4 / a) / Real.log x := add_le_add hM_diff htail_le
    refine htri.trans ?_
    rw [← add_div]
    have hC_ge : 4 * C₃ / a + 4 / a ≤ C := by
      have hCeq : C = 4 * C₂ / a + 4 * C₃ / a + 4 / a := by dsimp only [C]; ring
      have : 0 < 4 * C₂ / a := by positivity
      linarith
    exact div_le_div_of_nonneg_right hC_ge hlogx_pos.le

/-- Unique-factorization injectivity of `J ↦ ∏ ℓ ∈ J, ℓ` on sets of primes. -/
private lemma primeFactors_prod_primes (J : Finset ℕ) (hJ : ∀ ℓ ∈ J, ℓ.Prime) :
    (∏ ℓ ∈ J, ℓ).primeFactors = J := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hJ p (Finset.mem_insert_self p s)
    have hs : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hJ ℓ (Finset.mem_insert_of_mem hℓ)
    have hprod_ne : (∏ ℓ ∈ s, ℓ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => (hs ℓ hℓ).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hprod_ne,
      hp.primeFactors, ih hs, Finset.singleton_union]

/-- Selberg sieve prime set `L_set = {ℓ ≤ x^(1/1000) : ℓ prime ∧ ¬ ℓ ∣ D}`. -/
def selbergPrimes (x : ℝ) (D : ℕ) : Finset ℕ :=
  ((Finset.range (⌊x ^ (1 / 1000 : ℝ)⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ¬ ℓ ∣ D)

/-- Local unit-residue hit probability `g_ℓ = 1 / (ℓ - 1)`. -/
def gProb (ℓ : ℕ) : ℝ := (1 : ℝ) / ((ℓ : ℝ) - 1)

/-- Truncated Selberg sieve family `K_fam = {J ⊆ L_set : ∏ ℓ ∈ J, ℓ ≤ x^(1/100)}`. -/
def selbergFamily (x : ℝ) (D : ℕ) : Finset (Finset ℕ) :=
  (selbergPrimes x D).powerset.filter (fun J => ((∏ ℓ ∈ J, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 100 : ℝ))

/-- Normalized Selberg sieve linear form `P(h) = (∑_{J ∈ K_fam} sieveTerm gProb J h) / G`. -/
def selbergP (x : ℝ) (D : ℕ) (h : Finset ℕ) : ℝ :=
  (∑ J ∈ selbergFamily x D, sieveTerm gProb J h) / sieveNormalizer (selbergFamily x D) gProb

/-- Selberg sieve family `K_fam = {J ⊆ L_set : ∏ ℓ ∈ J, ℓ ≤ R}` satisfies:
downward closure, `1 ≤ G`, `∑_{J ∈ K_fam} 3^|J| ≤ R^2`, and eq. (3.10) `1/G ≤ 2 D / (φ(D) log z)`. -/
private lemma selberg_family_bounds (hPM : HasPNTAndMertens) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ D : ℕ, 0 < D → 30 ∣ D →
        (∀ ℓ ∈ D.primeFactors, (ℓ : ℝ) ≤ x ^ (1 / 1000 : ℝ)) →
        (∀ ℓ ∈ selbergPrimes x D, ℓ.Prime ∧ 7 ≤ ℓ ∧ 0 ≤ gProb ℓ ∧ gProb ℓ ≤ 1 / 6) ∧
        (∅ ∈ selbergFamily x D) ∧
        (∀ J ∈ selbergFamily x D, ∀ S : Finset ℕ, J \ S ∈ selbergFamily x D) ∧
        (1 ≤ sieveNormalizer (selbergFamily x D) gProb) ∧
        ((∑ J ∈ selbergFamily x D, (3 : ℝ) ^ J.card) ≤ (x ^ (1 / 100 : ℝ)) ^ 2) ∧
        (1 / sieveNormalizer (selbergFamily x D) gProb ≤
          2 * (D : ℝ) / ((D.totient : ℝ) * Real.log (x ^ (1 / 1000 : ℝ)))) := by
  obtain ⟨⟨C₁, hC₁, hM1⟩, _, _, _⟩ := hPM
  let x₀ : ℝ := max 100 (max ((2 : ℝ) ^ (1000 : ℝ)) (Real.exp (250 * C₁ + 1000)))
  refine ⟨x₀, le_max_left _ _, fun x hx D hD h30D hD_le => ?_⟩
  set z : ℝ := x ^ (1 / 1000 : ℝ)
  set R : ℝ := x ^ (1 / 100 : ℝ)
  set L_set := selbergPrimes x D
  set g_prob := gProb
  set K_fam := selbergFamily x D
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hz2 : 2 ≤ z := by
    have h1 : (2 : ℝ) ^ (1000 : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) (by norm_num)
  have hL_props : ∀ ℓ ∈ L_set, ℓ.Prime ∧ 7 ≤ ℓ ∧ 0 ≤ g_prob ℓ ∧ g_prob ℓ ≤ 1 / 6 := by
    intro ℓ hℓ
    obtain ⟨h1, hnd⟩ := Finset.mem_filter.mp hℓ
    have hp : ℓ.Prime := (Finset.mem_filter.mp h1).2
    have h7 : 7 ≤ ℓ := by
      have h2 : 2 ≠ ℓ := fun h => hnd (h ▸ (by omega : 2 ∣ 30).trans h30D)
      have h3 : 3 ≠ ℓ := fun h => hnd (h ▸ (by omega : 3 ∣ 30).trans h30D)
      have h5 : 5 ≠ ℓ := fun h => hnd (h ▸ (by omega : 5 ∣ 30).trans h30D)
      have hge2 := hp.two_le
      have h4 : ℓ ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      have h6 : ℓ ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
      omega
    have h7R : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h7
    refine ⟨hp, h7, ?_, ?_⟩
    · dsimp only [g_prob, gProb]; exact div_nonneg zero_le_one (by linarith)
    · dsimp only [g_prob, gProb]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hempty : ∅ ∈ K_fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    rw [Finset.prod_empty, Nat.cast_one]
    exact hR1
  have hdown : ∀ J ∈ K_fam, ∀ S : Finset ℕ, J \ S ∈ K_fam := by
    intro J hJ S
    obtain ⟨hJsub, hJle⟩ := Finset.mem_filter.mp hJ
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hJsub)), ?_⟩
    have hprod_le : (∏ ℓ ∈ J \ S, ℓ) ≤ ∏ ℓ ∈ J, ℓ := by
      have hpos : 0 < ∏ ℓ ∈ J, ℓ := Finset.prod_pos fun ℓ hℓ => (hL_props ℓ (Finset.mem_powerset.mp hJsub hℓ)).1.pos
      exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset (J \ S) J id Finset.sdiff_subset)
    exact (by exact_mod_cast hprod_le : ((∏ ℓ ∈ J \ S, ℓ : ℕ) : ℝ) ≤ ((∏ ℓ ∈ J, ℓ : ℕ) : ℝ)).trans hJle
  have hG_ge1 : 1 ≤ sieveNormalizer K_fam g_prob := by
    have hnn : ∀ J ∈ K_fam, 0 ≤ ∏ ℓ ∈ J, sieveOdds g_prob ℓ := fun J hJ =>
      Finset.prod_nonneg fun ℓ hℓ => by
        have h := hL_props ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hℓ)
        unfold sieveOdds; exact div_nonneg h.2.2.1 (by linarith [h.2.2.2])
    have h1 := Finset.single_le_sum hnn hempty
    simpa [sieveNormalizer] using h1
  have hsum3 : (∑ J ∈ K_fam, (3 : ℝ) ^ J.card) ≤ R ^ 2 := by
    have hterm : ∀ J ∈ K_fam, (3 : ℝ) ^ J.card ≤ R := by
      intro J hJ
      obtain ⟨hJsub, hJle⟩ := Finset.mem_filter.mp hJ
      calc (3 : ℝ) ^ J.card = ∏ _ℓ ∈ J, (3 : ℝ) := (Finset.prod_const _).symm
        _ ≤ ∏ ℓ ∈ J, (ℓ : ℝ) := Finset.prod_le_prod (fun _ _ => by norm_num) fun ℓ hℓ => by
            have := (hL_props ℓ (Finset.mem_powerset.mp hJsub hℓ)).2.1; exact_mod_cast (by omega : 3 ≤ ℓ)
        _ = ((∏ ℓ ∈ J, ℓ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ R := hJle
    have hcard : (K_fam.card : ℝ) ≤ R := by
      have hinj : Set.InjOn (fun J : Finset ℕ => ∏ ℓ ∈ J, ℓ) (K_fam : Set (Finset ℕ)) := by
        intro J₁ h₁ J₂ h₂ hEq
        have hp1 : ∀ ℓ ∈ J₁, ℓ.Prime := fun ℓ hℓ =>
          (hL_props ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1 hℓ)).1
        have hp2 : ∀ ℓ ∈ J₂, ℓ.Prime := fun ℓ hℓ =>
          (hL_props ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1 hℓ)).1
        have := congrArg Nat.primeFactors hEq
        rwa [primeFactors_prod_primes J₁ hp1, primeFactors_prod_primes J₂ hp2] at this
      have himg : K_fam.image (fun J : Finset ℕ => ∏ ℓ ∈ J, ℓ) ⊆ Finset.Icc 1 ⌊R⌋₊ := by
        intro n hn
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hJsub, hJle⟩ := Finset.mem_filter.mp hJ
        refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun ℓ hℓ =>
          (hL_props ℓ (Finset.mem_powerset.mp hJsub hℓ)).1.pos, Nat.le_floor hJle⟩
      have hnat : K_fam.card ≤ ⌊R⌋₊ := by
        calc K_fam.card = (K_fam.image (fun J : Finset ℕ => ∏ ℓ ∈ J, ℓ)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 ⌊R⌋₊).card := Finset.card_le_card himg
          _ = ⌊R⌋₊ := by simp
      exact (by exact_mod_cast hnat : (K_fam.card : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    calc (∑ J ∈ K_fam, (3 : ℝ) ^ J.card) ≤ ∑ _J ∈ K_fam, R := Finset.sum_le_sum hterm
      _ = (K_fam.card : ℝ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * R := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = R ^ 2 := (pow_two R).symm
  -- Prove 1 / G ≤ 2 * D / (φ(D) * log z) via sieve_markov_cut + selberg_prod_log_bound
  have hG_inv : 1 / sieveNormalizer K_fam g_prob ≤
      2 * (D : ℝ) / ((D.totient : ℝ) * Real.log z) := by
    have hg_lt1 : ∀ ℓ ∈ L_set, 0 ≤ g_prob ℓ ∧ g_prob ℓ < 1 := fun ℓ hℓ =>
      ⟨(hL_props ℓ hℓ).2.2.1, lt_of_le_of_lt (hL_props ℓ hℓ).2.2.2 (by norm_num)⟩
    have hcost_nn : ∀ ℓ ∈ L_set, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ hℓ =>
      Real.log_nonneg (by exact_mod_cast (by have := (hL_props ℓ hℓ).2.1; omega : 1 ≤ ℓ))
    have hlogR : Real.log R = (1 / 100 : ℝ) * Real.log x := Real.log_rpow hxpos _
    have hlogz : Real.log z = (1 / 1000 : ℝ) * Real.log x := Real.log_rpow hxpos _
    have hlogx_ge : 250 * C₁ + 1000 ≤ Real.log x := by
      have h1 : Real.exp (250 * C₁ + 1000) ≤ x :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hx
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hmean : ∑ ℓ ∈ L_set, g_prob ℓ * Real.log (ℓ : ℝ) ≤ Real.log R / 2 := by
      have hsub : L_set ⊆ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime := Finset.filter_subset _ _
      have hle_all : (∑ ℓ ∈ L_set, g_prob ℓ * Real.log (ℓ : ℝ)) ≤
          ∑ ℓ ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime,
            Real.log (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by
        have h1 : (∑ ℓ ∈ L_set, g_prob ℓ * Real.log (ℓ : ℝ)) =
            ∑ ℓ ∈ L_set, Real.log (ℓ : ℝ) / ((ℓ : ℝ) - 1) :=
          Finset.sum_congr rfl fun ℓ _ => by unfold g_prob gProb; ring
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ => by
          have hp2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2.two_le
          exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      have hM := (abs_le.mp (hM1 z hz2)).2
      linarith
    have hcut : ∀ t ⊆ L_set, (∑ ℓ ∈ t, Real.log (ℓ : ℝ)) ≤ Real.log R → t ∈ K_fam := by
      intro t ht hle
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, ?_⟩
      have hpos : (0 : ℝ) < ((∏ ℓ ∈ t, ℓ : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun ℓ hℓ => (hL_props ℓ (ht hℓ)).1.pos)
      have hlog_prod : Real.log ((∏ ℓ ∈ t, ℓ : ℕ) : ℝ) = ∑ ℓ ∈ t, Real.log (ℓ : ℝ) := by
        push_cast
        exact Real.log_prod fun ℓ hℓ => Nat.cast_ne_zero.mpr (hL_props ℓ (ht hℓ)).1.ne_zero
      have hexp := Real.exp_le_exp.mpr (hlog_prod.symm ▸ hle)
      rwa [Real.exp_log hpos, Real.exp_log (by linarith)] at hexp
    have hhalf : (1 : ℝ) / 2 ≤ sieveNormalizer K_fam g_prob * ∏ ℓ ∈ L_set, (1 - g_prob ℓ) := by
      have hKsub : K_fam ⊆ L_set.powerset := Finset.filter_subset _ _
      rw [sieve_normalizer_identity hg_lt1 hKsub]
      exact sieve_markov_cut hg_lt1 hcost_nn (by linarith [Real.log_pos (by linarith : (1 : ℝ) < x)])
        hmean hKsub hcut
    have hprod_le : ∏ ℓ ∈ L_set, (1 - g_prob ℓ) ≤ (D : ℝ) / ((D.totient : ℝ) * Real.log z) :=
      selberg_prod_log_bound hD hz2 hD_le
    have hG_pos : 0 < sieveNormalizer K_fam g_prob := by linarith
    have h1 : 1 / sieveNormalizer K_fam g_prob ≤ 2 * ∏ ℓ ∈ L_set, (1 - g_prob ℓ) := by
      rw [div_le_iff₀ hG_pos]; linarith
    calc 1 / sieveNormalizer K_fam g_prob ≤ 2 * ∏ ℓ ∈ L_set, (1 - g_prob ℓ) := h1
      _ ≤ 2 * ((D : ℝ) / ((D.totient : ℝ) * Real.log z)) :=
          mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ = 2 * (D : ℝ) / ((D.totient : ℝ) * Real.log z) := by ring
  exact ⟨hL_props, hempty, hdown, hG_ge1, hsum3, hG_inv⟩

/-! ### Part 6: CRT joint-hit moment comparison via `smooth_ap_equidistribution` -/

/-- Chinese remainder combination for `D` together with a finite set `P` of primes `∤ D`:
any choice of reduced residues `ρ ℓ` at `ℓ ∈ P` lifts uniquely to a reduced residue `b`
modulo `D * ∏ ℓ ∈ P, ℓ` detecting `u ≡ a [MOD D] ∧ ∀ ℓ ∈ P, u ≡ ρ ℓ [MOD ℓ]`. -/
private lemma crt_primes_coprime {D a : ℕ} (haD : Nat.Coprime a D)
    (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ ¬ ℓ ∣ D)
    (ρ : ℕ → ℕ) (hρ : ∀ ℓ ∈ P, Nat.Coprime (ρ ℓ) ℓ) :
    ∃ b : ℕ, Nat.Coprime b (D * ∏ ℓ ∈ P, ℓ) ∧
      ∀ u : ℕ, u ≡ b [MOD D * ∏ ℓ ∈ P, ℓ] ↔
        (u ≡ a [MOD D] ∧ ∀ ℓ ∈ P, u ≡ ρ ℓ [MOD ℓ]) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨a, by simpa using haD, fun u => by simp⟩
  | @insert p s hps ih =>
    have hp : p.Prime := (hP p (Finset.mem_insert_self p s)).1
    have hpD : ¬ p ∣ D := (hP p (Finset.mem_insert_self p s)).2
    have hs : ∀ ℓ ∈ s, ℓ.Prime ∧ ¬ ℓ ∣ D := fun ℓ hℓ => hP ℓ (Finset.mem_insert_of_mem hℓ)
    have hρs : ∀ ℓ ∈ s, Nat.Coprime (ρ ℓ) ℓ := fun ℓ hℓ => hρ ℓ (Finset.mem_insert_of_mem hℓ)
    obtain ⟨b₀, hb₀_cop, hb₀_iff⟩ := ih hs hρs
    have hp_cop_Ds : Nat.Coprime p (D * ∏ ℓ ∈ s, ℓ) := by
      refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hpD) ?_
      refine Nat.Coprime.prod_right fun ℓ hℓ => ?_
      have hℓp := (hs ℓ hℓ).1
      exact (Nat.coprime_primes hp hℓp).mpr (fun h => hps (h ▸ hℓ))
    let c := Nat.chineseRemainder hp_cop_Ds.symm b₀ (ρ p)
    refine ⟨c.val, ?_, fun u => ?_⟩
    · rw [Finset.prod_insert hps, show D * (p * ∏ ℓ ∈ s, ℓ) = (D * ∏ ℓ ∈ s, ℓ) * p by ring]
      refine Nat.Coprime.mul_right ?_ ?_
      · have h1 := c.property.1
        rw [Nat.Coprime, h1.gcd_eq]; exact hb₀_cop
      · have h2 := c.property.2
        rw [Nat.Coprime, h2.gcd_eq]; exact hρ p (Finset.mem_insert_self p s)
    · rw [Finset.prod_insert hps, show D * (p * ∏ ℓ ∈ s, ℓ) = (D * ∏ ℓ ∈ s, ℓ) * p by ring,
        ← Nat.modEq_and_modEq_iff_modEq_mul hp_cop_Ds.symm]
      have hc1 : u ≡ c.val [MOD D * ∏ ℓ ∈ s, ℓ] ↔ u ≡ b₀ [MOD D * ∏ ℓ ∈ s, ℓ] :=
        ⟨fun h => h.trans c.property.1, fun h => h.trans c.property.1.symm⟩
      have hc2 : u ≡ c.val [MOD p] ↔ u ≡ ρ p [MOD p] :=
        ⟨fun h => h.trans c.property.2, fun h => h.trans c.property.2.symm⟩
      rw [hc1, hc2, hb₀_iff u]
      constructor
      · rintro ⟨⟨hD_mod, hs_mod⟩, hp_mod⟩
        refine ⟨hD_mod, fun ℓ hℓ => ?_⟩
        rcases Finset.mem_insert.mp hℓ with rfl | hℓs
        · exact hp_mod
        · exact hs_mod ℓ hℓs
      · rintro ⟨hD_mod, hall⟩
        exact ⟨⟨hD_mod, fun ℓ hℓ => hall ℓ (Finset.mem_insert_of_mem hℓ)⟩,
          hall p (Finset.mem_insert_self p s)⟩

/-- Totient of `D * ∏ ℓ ∈ P, ℓ` when `P` is a set of primes not dividing `D`. -/
private lemma totient_mul_prod_primes {D : ℕ} (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ ¬ ℓ ∣ D) :
    (D * ∏ ℓ ∈ P, ℓ).totient = D.totient * ∏ ℓ ∈ P, (ℓ - 1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := (hP p (Finset.mem_insert_self p s)).1
    have hpD := (hP p (Finset.mem_insert_self p s)).2
    have hs : ∀ ℓ ∈ s, ℓ.Prime ∧ ¬ ℓ ∣ D := fun ℓ hℓ => hP ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (D * ∏ ℓ ∈ s, ℓ) := by
      refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hpD) ?_
      refine Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes hp (hs ℓ hℓ).1).mpr (fun h => hps (h ▸ hℓ))
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      show D * (p * ∏ ℓ ∈ s, ℓ) = (D * ∏ ℓ ∈ s, ℓ) * p by ring,
      Nat.totient_mul hcop.symm, ih hs, Nat.totient_prime hp]
    ring

/-- Joint-hit moment comparison between actual smooth integers in `u ≡ a [MOD D]`
with prescribed `S_t`-events and the masked Bernoulli mixture `m_t`. -/
private lemma crt_residue_tuple_moment
    (win : SmoothWindow) {α x Cap : ℝ} (hxpos : 0 < x) (hCap : 0 ≤ Cap)
    {g D a : ℕ} (_hg : 0 < g) (hD : 0 < D) (haD : Nat.Coprime a D)
    (L_set S_t w : Finset ℕ) (isQ_of : ℕ → Bool)
    (hL : ∀ ℓ ∈ L_set, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ D ∧ ¬ ℓ ∣ g)
    (hSt_sub : S_t ⊆ L_set)
    (hSt_gt : ∀ ℓ ∈ S_t, x ^ α < (ℓ : ℝ))
    (hw_sub : w ⊆ L_set)
    (hap : ∀ (M b : ℕ), 0 < M → M = D * ∏ ℓ ∈ w ∪ S_t, ℓ → Nat.Coprime b M →
      |(∑ u ∈ Finset.range (⌊x / g⌋₊ + 1), if u ≡ b [MOD M] then smoothWeight win α x g u else 0) -
        (1 / (M.totient : ℝ)) *
          (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1), if Nat.Coprime u M then smoothWeight win α x g u else 0)| ≤
        Cap * x ^ (2 / 3 : ℝ) * (M : ℝ)) :
    let N := Finset.range (⌊x / g⌋₊ + 1)
    let hitSet : ℕ → Finset ℕ := fun u => L_set.filter (fun ℓ => ℓ ∣ g * u + 1)
    let g_prob : ℕ → ℝ := fun ℓ => (1 : ℝ) / ((ℓ : ℝ) - 1)
    let μ_t : Finset ℕ → ℝ := fun h =>
      ∑ u ∈ N, if u ≡ a [MOD D] ∧ hitSet u = h ∧
          (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
        then smoothWeight win α x g u else 0
    let m_t : Finset ℕ → ℝ := fun h =>
      (∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ)) *
        ∑ u ∈ N, if Nat.Coprime u D then
          smoothWeight win α x g u *
            sieveMass L_set (fun ℓ => if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then 0 else g_prob ℓ) h
        else 0
    |sieveMoment L_set μ_t w - sieveMoment L_set m_t w| ≤
      (2 : ℝ) ^ S_t.card * Cap * x ^ (2 / 3 : ℝ) * ((D * (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) : ℕ) : ℝ) := by
  intro N hitSet g_prob μ_t m_t
  -- Compute sieveMoment L_set μ_t w directly as a sum over u ∈ N
  have hμ_mom : sieveMoment L_set μ_t w =
      ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ w, ℓ ∣ g * u + 1) ∧
          (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
        then smoothWeight win α x g u else 0 := by
    unfold sieveMoment μ_t
    have hsw : ∀ u ∈ N,
        (∑ h ∈ L_set.powerset,
          if w ⊆ h then
            (if u ≡ a [MOD D] ∧ hitSet u = h ∧
                (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
              then smoothWeight win α x g u else 0)
          else 0) =
        if u ≡ a [MOD D] ∧ (∀ ℓ ∈ w, ℓ ∣ g * u + 1) ∧
            (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
          then smoothWeight win α x g u else 0 := by
      intro u _
      have hhit_mem : hitSet u ∈ L_set.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      rw [Finset.sum_eq_single_of_mem (hitSet u) hhit_mem]
      · have hsub_iff : w ⊆ hitSet u ↔ ∀ ℓ ∈ w, ℓ ∣ g * u + 1 := by
          constructor
          · intro h ℓ hℓ; exact (Finset.mem_filter.mp (h hℓ)).2
          · intro h ℓ hℓ; exact Finset.mem_filter.mpr ⟨hw_sub hℓ, h ℓ hℓ⟩
        by_cases h1 : u ≡ a [MOD D]
        · by_cases h2 : w ⊆ hitSet u
          · by_cases h3 : ∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)
            · rw [if_pos h2, if_pos ⟨h1, rfl, h3⟩, if_pos ⟨h1, hsub_iff.mp h2, h3⟩]
            · rw [if_pos h2, if_neg (fun h => h3 h.2.2), if_neg (fun h => h3 h.2.2)]
          · rw [if_neg h2, if_neg (fun h => h2 (hsub_iff.mpr h.2.1))]
        · by_cases h2 : w ⊆ hitSet u
          · rw [if_pos h2, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]
          · rw [if_neg h2, if_neg (fun h => h1 h.1)]
      · intro h _ hne
        have : ¬ hitSet u = h := fun he => hne he.symm
        simp [this]
    have hpull : (∑ h ∈ L_set.powerset, if w ⊆ h then
        ∑ u ∈ N, (if u ≡ a [MOD D] ∧ hitSet u = h ∧
          (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)) then smoothWeight win α x g u else 0) else 0) =
        ∑ h ∈ L_set.powerset, ∑ u ∈ N,
          if w ⊆ h then (if u ≡ a [MOD D] ∧ hitSet u = h ∧
            (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)) then smoothWeight win α x g u else 0) else 0 :=
      Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    rw [hpull, Finset.sum_comm]
    exact Finset.sum_congr rfl hsw
  -- Compute sieveMoment L_set m_t w via masked_mixture_moment
  have hm_mom : sieveMoment L_set m_t w =
      (∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ)) *
        ∑ u ∈ N, if Nat.Coprime u D then
          smoothWeight win α x g u *
            ∏ ℓ ∈ w, (if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob ℓ)
        else 0 := by
    have hfactor : m_t = fun h =>
        ((∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ))) *
          maskedMixture L_set g_prob (N.filter (fun u => Nat.Coprime u D))
            (fun u => smoothWeight win α x g u)
            (fun u => L_set.filter (· ∣ u) ∪ S_t) h := by
      ext h; dsimp only [m_t, maskedMixture]
      rw [← Finset.sum_filter]
    rw [hfactor]
    have hscale : sieveMoment L_set (fun h =>
        ((∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ))) *
          maskedMixture L_set g_prob (N.filter (fun u => Nat.Coprime u D))
            (fun u => smoothWeight win α x g u)
            (fun u => L_set.filter (· ∣ u) ∪ S_t) h) w =
        ((∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ))) *
          sieveMoment L_set (maskedMixture L_set g_prob (N.filter (fun u => Nat.Coprime u D))
            (fun u => smoothWeight win α x g u)
            (fun u => L_set.filter (· ∣ u) ∪ S_t)) w := by
      unfold sieveMoment; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [hscale, masked_mixture_moment L_set g_prob _ _ _ hw_sub, Finset.sum_filter]
  -- Split into Disjoint w S_t vs non-disjoint
  by_cases hdisj : Disjoint w S_t
  · -- Disjoint case: expand over residue choices ρ ∈ S_t.pi (eventResidues)
    set M := D * ∏ ℓ ∈ w ∪ S_t, ℓ
    have hM_eq : M = D * (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) := by
      dsimp only [M]; rw [Finset.prod_union hdisj, mul_assoc]
    have hM_pos : 0 < M := Nat.mul_pos hD (Finset.prod_pos fun ℓ hℓ =>
      (hL ℓ (Finset.union_subset hw_sub hSt_sub hℓ)).1.pos)
    -- For each ℓ ∈ w, pick the unique reduced residue solving g * r + 1 ≡ 0 [MOD ℓ]
    have hw_res : ∀ ℓ ∈ w, ∃ r : ℕ, Nat.Coprime r ℓ ∧
        (∀ u : ℕ, ℓ ∣ g * u + 1 ↔ u ≡ r [MOD ℓ]) := by
      intro ℓ hℓ
      have hℓL := hL ℓ (hw_sub hℓ)
      haveI : Fact ℓ.Prime := ⟨hℓL.1⟩
      have hg_ne : (g : ZMod ℓ) ≠ 0 := fun h => hℓL.2.2.2 ((ZMod.natCast_eq_zero_iff g ℓ).mp h)
      let z : ZMod ℓ := -(g : ZMod ℓ)⁻¹
      have hz_ne : z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hg_ne)
      have hz_pos : 1 ≤ z.val := by
        have : z.val ≠ 0 := fun h => hz_ne (by rw [← ZMod.natCast_zmod_val z, h]; simp)
        omega
      refine ⟨z.val, (hℓL.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz_pos (ZMod.val_lt z))).symm,
        fun u => ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
      constructor
      · intro h
        have h1 : (g : ZMod ℓ) * (u : ZMod ℓ) = -1 := eq_neg_of_add_eq_zero_left h
        calc (u : ZMod ℓ) = ((g : ZMod ℓ) * (u : ZMod ℓ)) * (g : ZMod ℓ)⁻¹ := by
              rw [mul_comm (g : ZMod ℓ), mul_assoc, mul_inv_cancel₀ hg_ne, mul_one]
          _ = z := by rw [h1]; dsimp only [z]; ring
      · intro h
        rw [h]; dsimp only [z]
        rw [mul_neg, mul_inv_cancel₀ hg_ne, neg_add_cancel]
    choose rW hrW_cop hrW_iff using hw_res
    -- Build the finite set of residue tuples ρ on S_t
    set Choices := S_t.pi (fun ℓ => eventResidues (isQ_of ℓ) g ℓ)
    have hChoices_card : Choices.card = ∏ ℓ ∈ S_t, eventRootCount (isQ_of ℓ) ℓ := by
      rw [Finset.card_pi]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hℓL := hL ℓ (hSt_sub hℓ)
      exact (eventResidues_spec hℓL.1 hℓL.2.1 hℓL.2.2.2).1
    have hChoices_le : (Choices.card : ℝ) ≤ (2 : ℝ) ^ S_t.card := by
      rw [hChoices_card]
      calc ((∏ ℓ ∈ S_t, eventRootCount (isQ_of ℓ) ℓ : ℕ) : ℝ)
          = ∏ ℓ ∈ S_t, (eventRootCount (isQ_of ℓ) ℓ : ℝ) := by push_cast; rfl
        _ ≤ ∏ _ℓ ∈ S_t, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun ℓ _ => by
            unfold eventRootCount; cases isQ_of ℓ <;> split_ifs <;> norm_num
        _ = (2 : ℝ) ^ S_t.card := Finset.prod_const _
    -- For each ρ ∈ Choices, CRT gives a unique coprime residue b_ρ mod M
    have hCRT_ρ : ∀ ρ ∈ Choices, ∃ b : ℕ, Nat.Coprime b M ∧
        ∀ u : ℕ, u ≡ b [MOD M] ↔
          (u ≡ a [MOD D] ∧ (∀ ℓ ∈ w, ℓ ∣ g * u + 1) ∧
            ∀ ℓ (hℓ : ℓ ∈ S_t), u ≡ ρ ℓ hℓ [MOD ℓ]) := by
      intro ρ hρ
      let f : ℕ → ℕ := fun ℓ => if h : ℓ ∈ w then rW ℓ h else if h' : ℓ ∈ S_t then ρ ℓ h' else 1
      have hP : ∀ ℓ ∈ w ∪ S_t, ℓ.Prime ∧ ¬ ℓ ∣ D := fun ℓ hℓ =>
        let h := hL ℓ (Finset.union_subset hw_sub hSt_sub hℓ); ⟨h.1, h.2.2.1⟩
      have hf_cop : ∀ ℓ ∈ w ∪ S_t, Nat.Coprime (f ℓ) ℓ := by
        intro ℓ hℓ
        by_cases hw : ℓ ∈ w
        · simp only [f, dif_pos hw]; exact hrW_cop ℓ hw
        · have hS : ℓ ∈ S_t := (Finset.mem_union.mp hℓ).resolve_left hw
          simp only [f, dif_neg hw, dif_pos hS]
          have hℓL := hL ℓ (hSt_sub hS)
          exact ((eventResidues_spec hℓL.1 hℓL.2.1 hℓL.2.2.2).2.1 _ (Finset.mem_pi.mp hρ ℓ hS)).2.2.1
      obtain ⟨b, hb_cop, hb_iff⟩ := crt_primes_coprime haD (w ∪ S_t) hP f hf_cop
      refine ⟨b, hb_cop, fun u => ?_⟩
      rw [hb_iff u]
      constructor
      · rintro ⟨huD, hall⟩
        refine ⟨huD, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
        · have h1 := hall ℓ (Finset.mem_union_left S_t hℓ)
          simp only [f, dif_pos hℓ] at h1
          exact (hrW_iff ℓ hℓ u).mpr h1
        · have h1 := hall ℓ (Finset.mem_union_right w hℓ)
          have hnw : ℓ ∉ w := Finset.disjoint_right.mp hdisj hℓ
          simp only [f, dif_neg hnw, dif_pos hℓ] at h1
          exact h1
      · rintro ⟨huD, hw_all, hS_all⟩
        refine ⟨huD, fun ℓ hℓ => ?_⟩
        by_cases hw : ℓ ∈ w
        · simp only [f, dif_pos hw]; exact (hrW_iff ℓ hw u).mp (hw_all ℓ hw)
        · have hS : ℓ ∈ S_t := (Finset.mem_union.mp hℓ).resolve_left hw
          simp only [f, dif_neg hw, dif_pos hS]; exact hS_all ℓ hS
    choose bOf hbOf_cop hbOf_iff using hCRT_ρ
    -- Decompose sieveMoment L_set μ_t w = ∑ ρ ∈ Choices, ∑ u ≡ bOf ρ [MOD M], smoothWeight
    have hμ_decomp : sieveMoment L_set μ_t w =
        ∑ ρ ∈ Choices.attach,
          ∑ u ∈ N, if u ≡ bOf ρ.1 ρ.2 [MOD M] then smoothWeight win α x g u else 0 := by
      rw [hμ_mom, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hsm : isSmooth (x ^ α) u
      · -- u is x^α-smooth, so no ℓ ∈ S_t divides u!
        have hu_nd_St : ∀ ℓ ∈ S_t, ¬ ℓ ∣ u := by
          intro ℓ hℓ hd
          have hℓp := (hL ℓ (hSt_sub hℓ)).1
          have hmem : ℓ ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓp, hd, hsm.1.ne'⟩
          linarith [hsm.2 ℓ hmem, hSt_gt ℓ hℓ]
        by_cases hcond : u ≡ a [MOD D] ∧ (∀ ℓ ∈ w, ℓ ∣ g * u + 1) ∧
            (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
        · rw [if_pos hcond]
          -- Unique ρ₀ ∈ Choices matching u mod ℓ for each ℓ ∈ S_t is ρ₀ ℓ = u % ℓ!
          let ρ₀ : ∀ ℓ ∈ S_t, ℕ := fun ℓ _ => u % ℓ
          have hρ₀_mem : ρ₀ ∈ Choices := by
            rw [Finset.mem_pi]
            intro ℓ hℓ
            have hℓL := hL ℓ (hSt_sub hℓ)
            have hspec := eventResidues_spec (isQ := isQ_of ℓ) hℓL.1 hℓL.2.1 hℓL.2.2.2
            obtain ⟨r, hr, hmod⟩ := (hspec.2.2 u).mp ⟨hu_nd_St ℓ hℓ, hcond.2.2 ℓ hℓ⟩
            have hr_lt := (hspec.2.1 r hr).2.1
            have hEq : u % ℓ = r := by
              calc u % ℓ = r % ℓ := hmod
                _ = r := Nat.mod_eq_of_lt hr_lt
            simpa only [ρ₀, hEq] using hr
          symm
          rw [Finset.sum_eq_single_of_mem ⟨ρ₀, hρ₀_mem⟩ (Finset.mem_attach _ _)]
          · rw [if_pos ((hbOf_iff ρ₀ hρ₀_mem u).mpr ⟨hcond.1, hcond.2.1,
              fun ℓ hℓ => (Nat.mod_modEq u ℓ).symm⟩)]
          · intro ρ _ hne
            rw [if_neg]
            intro hmod
            apply hne
            apply Subtype.ext
            ext ℓ hℓ
            have h1 := ((hbOf_iff ρ.1 ρ.2 u).mp hmod).2.2 ℓ hℓ
            have hℓL := hL ℓ (hSt_sub hℓ)
            have hr_lt := ((eventResidues_spec hℓL.1 hℓL.2.1 hℓL.2.2.2).2.1
              (ρ.1 ℓ hℓ) (Finset.mem_pi.mp ρ.2 ℓ hℓ)).2.1
            have : u % ℓ = ρ.1 ℓ hℓ := by
              calc u % ℓ = (ρ.1 ℓ hℓ) % ℓ := h1
                _ = ρ.1 ℓ hℓ := Nat.mod_eq_of_lt hr_lt
            exact this.symm
        · rw [if_neg hcond]
          symm
          refine Finset.sum_eq_zero fun ρ _ => ?_
          rw [if_neg]
          intro hmod
          apply hcond
          have h1 := (hbOf_iff ρ.1 ρ.2 u).mp hmod
          refine ⟨h1.1, h1.2.1, fun ℓ hℓ => ?_⟩
          have hℓL := hL ℓ (hSt_sub hℓ)
          exact (((eventResidues_spec hℓL.1 hℓL.2.1 hℓL.2.2.2).2.2 u).mpr
            ⟨ρ.1 ℓ hℓ, Finset.mem_pi.mp ρ.2 ℓ hℓ, h1.2.2 ℓ hℓ⟩).2
      · -- u not smooth: smoothWeight = 0 on both sides
        have h0 : smoothWeight win α x g u = 0 := by simp [smoothWeight, hsm]
        simp [h0]
    -- Show the main term matches sieveMoment L_set m_t w!
    have hM_tot : (M.totient : ℝ) =
        (D.totient : ℝ) * (∏ ℓ ∈ w, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ S_t, ((ℓ : ℝ) - 1)) := by
      have hP : ∀ ℓ ∈ w ∪ S_t, ℓ.Prime ∧ ¬ ℓ ∣ D := fun ℓ hℓ =>
        let h := hL ℓ (Finset.union_subset hw_sub hSt_sub hℓ); ⟨h.1, h.2.2.1⟩
      have hnat := totient_mul_prod_primes (D := D) (w ∪ S_t) hP
      have hcast : ∀ S : Finset ℕ, (∀ ℓ ∈ S, 1 ≤ ℓ) →
          ((∏ ℓ ∈ S, (ℓ - 1) : ℕ) : ℝ) = ∏ ℓ ∈ S, ((ℓ : ℝ) - 1) := by
        intro S hS; push_cast
        refine Finset.prod_congr rfl fun ℓ hℓ => by simpa using Nat.cast_sub (hS ℓ hℓ)
      dsimp only [M]
      rw [hnat, Finset.prod_union hdisj, Nat.cast_mul, Nat.cast_mul,
        hcast w (fun ℓ hℓ => by have := (hL ℓ (hw_sub hℓ)).2.1; omega),
        hcast S_t (fun ℓ hℓ => by have := (hL ℓ (hSt_sub hℓ)).2.1; omega), mul_assoc]
    have hm_eq_sum : sieveMoment L_set m_t w =
        ∑ _ρ ∈ Choices.attach,
          (1 / (M.totient : ℝ)) *
            (∑ u ∈ N, if Nat.Coprime u M then smoothWeight win α x g u else 0) := by
      rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, hChoices_card, hm_mom]
      have hsum_u : (∑ u ∈ N, if Nat.Coprime u D then
            smoothWeight win α x g u *
              ∏ ℓ ∈ w, (if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob ℓ)
            else 0) =
          (1 / ∏ ℓ ∈ w, ((ℓ : ℝ) - 1)) *
            (∑ u ∈ N, if Nat.Coprime u M then smoothWeight win α x g u else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hsm : isSmooth (x ^ α) u
        · have hu_nd_St : ∀ ℓ ∈ S_t, ¬ ℓ ∣ u := by
            intro ℓ hℓ hd
            have hℓp := (hL ℓ (hSt_sub hℓ)).1
            linarith [hsm.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓp, hd, hsm.1.ne'⟩), hSt_gt ℓ hℓ]
          have hcopM_iff : Nat.Coprime u M ↔ Nat.Coprime u D ∧ ∀ ℓ ∈ w, ¬ ℓ ∣ u := by
            dsimp only [M]
            rw [Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h1, fun ℓ hℓ => (hL ℓ (hw_sub hℓ)).1.coprime_iff_not_dvd.mp
                (h2 ℓ (Finset.mem_union_left S_t hℓ)).symm⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, fun ℓ hℓ => ?_⟩
              rcases Finset.mem_union.mp hℓ with hℓw | hℓS
              · exact ((hL ℓ (hw_sub hℓw)).1.coprime_iff_not_dvd.mpr (h2 ℓ hℓw)).symm
              · exact ((hL ℓ (hSt_sub hℓS)).1.coprime_iff_not_dvd.mpr (hu_nd_St ℓ hℓS)).symm
          by_cases huD : Nat.Coprime u D
          · rw [if_pos huD]
            by_cases huw : ∀ ℓ ∈ w, ¬ ℓ ∣ u
            · rw [if_pos (hcopM_iff.mpr ⟨huD, huw⟩)]
              have hprod_g : ∏ ℓ ∈ w, (if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob ℓ) =
                  1 / ∏ ℓ ∈ w, ((ℓ : ℝ) - 1) := by
                have h1 : ∏ ℓ ∈ w, (if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob ℓ) =
                    ∏ ℓ ∈ w, g_prob ℓ := by
                  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
                  have hnot : ℓ ∉ L_set.filter (· ∣ u) ∪ S_t := by
                    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
                    exact ⟨fun _ => huw ℓ hℓ, Finset.disjoint_left.mp hdisj hℓ⟩
                  rw [if_neg hnot]
                rw [h1]
                simp only [g_prob, one_div, Finset.prod_inv_distrib]
              rw [hprod_g]; ring
            · rw [if_neg (fun h => huw (hcopM_iff.mp h).2), mul_zero]
              push Not at huw
              obtain ⟨ℓ, hℓw, hℓd⟩ := huw
              have hprod0 : ∏ x ∈ w, (if x ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob x) = 0 :=
                Finset.prod_eq_zero hℓw (if_pos (Finset.mem_union_left S_t
                  (Finset.mem_filter.mpr ⟨hw_sub hℓw, hℓd⟩)))
              rw [hprod0, mul_zero]
          · rw [if_neg huD, if_neg (fun h => huD (hcopM_iff.mp h).1), mul_zero]
        · have h0 : smoothWeight win α x g u = 0 := by simp [smoothWeight, hsm]
          simp [h0]
      rw [hsum_u, hM_tot]
      have hev_prod : ∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ =
          ((∏ ℓ ∈ S_t, eventRootCount (isQ_of ℓ) ℓ : ℕ) : ℝ) / ∏ ℓ ∈ S_t, ((ℓ : ℝ) - 1) := by
        unfold eventProb
        rw [Finset.prod_div_distrib]
        congr 1; push_cast; rfl
      rw [hev_prod]
      ring
    -- Apply hap to each ρ ∈ Choices and sum!
    rw [hμ_decomp, hm_eq_sum, ← Finset.sum_sub_distrib]
    calc |∑ ρ ∈ Choices.attach, _|
        ≤ ∑ ρ ∈ Choices.attach, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ρ ∈ Choices.attach, Cap * x ^ (2 / 3 : ℝ) * (M : ℝ) :=
          Finset.sum_le_sum fun ρ _ => hap M (bOf ρ.1 ρ.2) hM_pos rfl (hbOf_cop ρ.1 ρ.2)
      _ = (Choices.card : ℝ) * (Cap * x ^ (2 / 3 : ℝ) * (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ S_t.card * (Cap * x ^ (2 / 3 : ℝ) * (M : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hChoices_le (by positivity)
      _ = (2 : ℝ) ^ S_t.card * Cap * x ^ (2 / 3 : ℝ) * ((D * (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) : ℕ) : ℝ) := by
          rw [hM_eq]; ring
  · -- Non-disjoint case: both moments are 0!
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨ℓ₀, hℓ₀w, hℓ₀S⟩ := hdisj
    have hμ0 : sieveMoment L_set μ_t w = 0 := by
      rw [hμ_mom]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hsm : isSmooth (x ^ α) u
      · rw [if_neg]
        rintro ⟨_, hw_all, hS_all⟩
        have hℓL := hL ℓ₀ (hSt_sub hℓ₀S)
        have hu_nd : ¬ ℓ₀ ∣ u := fun hd => by
          linarith [hsm.2 ℓ₀ (Nat.mem_primeFactors.mpr ⟨hℓL.1, hd, hsm.1.ne'⟩), hSt_gt ℓ₀ hℓ₀S]
        have hspec := eventResidues_spec (isQ := isQ_of ℓ₀) hℓL.1 hℓL.2.1 hℓL.2.2.2
        obtain ⟨r, hr, hmod⟩ := (hspec.2.2 u).mp ⟨hu_nd, hS_all ℓ₀ hℓ₀S⟩
        have hnd := (hspec.2.1 r hr).2.2.2
        have hmod2 : g * u + 1 ≡ g * r + 1 [MOD ℓ₀] := (hmod.mul_left g).add_right 1
        exact hnd ((hmod2.dvd_iff (dvd_refl ℓ₀)).mp (hw_all ℓ₀ hℓ₀w))
      · have h0 : smoothWeight win α x g u = 0 := by simp [smoothWeight, hsm]
        simp [h0]
    have hm0 : sieveMoment L_set m_t w = 0 := by
      rw [hm_mom]
      have hinner : (∑ u ∈ N, if Nat.Coprime u D then
            smoothWeight win α x g u *
              ∏ ℓ ∈ w, (if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob ℓ)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hprod0 : ∏ ℓ ∈ w, (if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then (0 : ℝ) else g_prob ℓ) = 0 :=
          Finset.prod_eq_zero hℓ₀w (if_pos (Finset.mem_union_right _ hℓ₀S))
        by_cases huD : Nat.Coprime u D
        · rw [if_pos huD, hprod0, mul_zero]
        · rw [if_neg huD]
      rw [hinner, mul_zero]
    rw [hμ0, hm0, sub_self, abs_zero]
    positivity

/-! ### Part 7: Model-moment convergence (eq. (3.12)) and full Lemma 3.4 -/

/-- Auxiliary product-approximation lemma: if `|x_i - y_i| ≤ δ` and `|x_i|, |y_i| ≤ M` on `Fin m`,
then `|∏_i x_i - ∏_i y_i| ≤ m * δ * M ^ m` (for `1 ≤ M`). -/
private lemma abs_prod_sub_prod_le {m : ℕ} (f g : Fin m → ℝ) {δ M : ℝ}
    (hM1 : 1 ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ M) (hfg : ∀ i, |f i - g i| ≤ δ) :
    |(∏ i : Fin m, f i) - (∏ i : Fin m, g i)| ≤ (m : ℝ) * δ * M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => hf i.castSucc) (fun i => hg i.castSucc) (fun i => hfg i.castSucc)
    have hprod_g : |∏ i : Fin m, g i.castSucc| ≤ M ^ m := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin m, |g i.castSucc| ≤ ∏ _i : Fin m, M :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hg i.castSucc
        _ = M ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hre : (∏ i : Fin m, f i.castSucc) * f (Fin.last m) -
        (∏ i : Fin m, g i.castSucc) * g (Fin.last m) =
        ((∏ i : Fin m, f i.castSucc) - (∏ i : Fin m, g i.castSucc)) * f (Fin.last m) +
        (∏ i : Fin m, g i.castSucc) * (f (Fin.last m) - g (Fin.last m)) := by ring
    rw [hre]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ = |(_ : ℝ) - _| * |f (Fin.last m)| + |∏ i : Fin m, g i.castSucc| * |f (Fin.last m) - g (Fin.last m)| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((m : ℝ) * δ * M ^ m) * M + M ^ m * δ :=
          add_le_add (mul_le_mul h1 (hf _) (abs_nonneg _) (by positivity))
            (mul_le_mul hprod_g (hfg _) (abs_nonneg _) (by positivity))
      _ ≤ ((m : ℝ) * δ * M ^ m) * M + (M ^ m * M) * δ := by
          have : M ^ m ≤ M ^ m * M := le_mul_of_one_le_right (by positivity) hM1
          exact add_le_add_right (mul_le_mul_of_nonneg_right this hδ) _
      _ = ((m + 1 : ℕ) : ℝ) * δ * M ^ (m + 1) := by push_cast; ring

/-- Power perturbation bound: if `|a - b| ≤ δ` and `|a|, |b| ≤ M` (`1 ≤ M`), then
`|a^k - b^k| ≤ k * δ * M^k`. -/
private lemma abs_pow_sub_pow_le {a b δ M : ℝ} (hM1 : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hab : |a - b| ≤ δ) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * δ * M ^ k := by
  have h := abs_prod_sub_prod_le (m := k) (fun _ => a) (fun _ => b) hM1 hδ
    (fun _ => ha) (fun _ => hb) (fun _ => hab)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Conditioning product error bound: if `0 ≤ t ≤ 1/2`, then `1 - k * t ≤ (1 - t)^k` and
`(1 - t)⁻¹ ≤ 1 + 2 t`, giving `|c - 1| ≤ 4 k t` whenever `(1 - t)^k ≤ c ≤ ((1 - t)^k)⁻¹` and `4 k t ≤ 1`. -/
private lemma conditioning_ratio_approx {c t : ℝ} {k : ℕ}
    (ht0 : 0 ≤ t) (ht_small : 4 * (k : ℝ) * t ≤ 1)
    (hlo : (1 - t) ^ k ≤ c) (hhi : c ≤ ((1 - t) ^ k)⁻¹) :
    |c - 1| ≤ 4 * (k : ℝ) * t := by
  have hbern_all : ∀ n : ℕ, 4 * (n : ℝ) * t ≤ 1 → 1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn_le : 4 * (n : ℝ) * t ≤ 1 := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      have h1 : 1 - (n : ℝ) * t ≤ (1 - t) ^ n := ih hn_le
      have ht1 : t ≤ 1 := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      rw [pow_succ]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - t)
      have hsq : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
      push_cast; nlinarith
  have hbern : 1 - (k : ℝ) * t ≤ (1 - t) ^ k := hbern_all k ht_small
  have hkt_nn : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht0
  have hkt_le : (k : ℝ) * t ≤ 1 / 4 := by linarith
  have hden_ge : (3 / 4 : ℝ) ≤ (1 - t) ^ k := by linarith
  have hden_pos : 0 < (1 - t) ^ k := by linarith
  rw [abs_le]
  constructor
  · linarith only [hlo, hbern, hkt_nn]
  · have hinv : ((1 - t) ^ k)⁻¹ ≤ 1 + 4 * (k : ℝ) * t := by
      rw [inv_le_iff_one_le_mul₀' hden_pos]
      have hmul : (1 - (k : ℝ) * t) * (1 + 4 * (k : ℝ) * t) ≤
          (1 - t) ^ k * (1 + 4 * (k : ℝ) * t) :=
        mul_le_mul_of_nonneg_right hbern (by linarith only [hkt_nn])
      have hquad : 1 ≤ (1 - (k : ℝ) * t) * (1 + 4 * (k : ℝ) * t) := by
        nlinarith only [hkt_nn, hkt_le]
      linarith only [hmul, hquad]
    linarith only [hhi, hinv]

/-- **Eq. (3.12) model-moment convergence**:
`G * E_model = poissonExpect coeff deg aExp bExp + o(1)` uniformly in `D` with
`30 ∣ D` and all prime factors of `D` at most `x^α`. -/
private lemma model_moment_approx
    (hPM : HasPNTAndMertens) {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ : β ≤ 1 / 10000)
    {m deg : ℕ} (aExp bExp : Fin m → ℝ) (isQuad : Fin m → Bool)
    (hintervals : ∀ i : Fin m, α < aExp i ∧ aExp i < bExp i ∧ bExp i ≤ β)
    (hdisj : ∀ i j : Fin m, i ≠ j → bExp i ≤ aExp j ∨ bExp j ≤ aExp i)
    (coeff : (Fin m → ℕ) → ℝ) :
    ∀ δ₁ : ℝ, 0 < δ₁ → ∃ x₁ : ℝ, 100 ≤ x₁ ∧
      ∀ x : ℝ, x₁ ≤ x → ∀ D : ℕ, 0 < D → 30 ∣ D →
        (∀ ℓ ∈ D.primeFactors, (ℓ : ℝ) ≤ x ^ α) →
        let L_set := selbergPrimes x D
        let K_fam := selbergFamily x D
        let G := sieveNormalizer K_fam gProb
        let P := selbergP x D
        let I : Fin m → Finset ℕ := fun i => intervalPrimes x (aExp i) (bExp i)
        let pEvent : ℕ → ℝ := fun ℓ =>
          if h : ∃ i : Fin m, ℓ ∈ I i then eventProb (isQuad (Classical.choose h)) ℓ else 0
        let E_model : ℝ :=
          ∑ r ∈ MultiIdx m deg, coeff r *
            ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
              (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
                ∑ h ∈ L_set.powerset,
                  sieveMass L_set (fun ℓ =>
                    if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                    then 0 else gProb ℓ) h * (P h) ^ 2
        |G * E_model - poissonExpect coeff deg aExp bExp| ≤ δ₁ := by
  intro δ₁ hδ₁
  obtain ⟨x_sel, hx_sel, hsel_bd⟩ := selberg_family_bounds hPM
  have hM_each : ∀ i : Fin m, ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |(∑ ℓ ∈ intervalPrimes x (aExp i) (bExp i), eventProb (isQuad i) ℓ) -
          Real.log (bExp i / aExp i)| ≤ C / Real.log x ∧
        (∑ ℓ ∈ intervalPrimes x (aExp i) (bExp i), (eventProb (isQuad i) ℓ) ^ 2) ≤ 16 / x ^ (aExp i) :=
    fun i => interval_prob_sum_approx hPM (by linarith [(hintervals i).1]) (hintervals i).2.1 (isQuad i)
  choose CM hCM_pos xM hxM_10 hM_bd using hM_each
  let C_max : ℝ := 1 + ∑ i : Fin m, CM i
  let xM_max : ℝ := 100 + ∑ i : Fin m, xM i
  let μ_max : ℝ := 2 + ∑ i : Fin m, |Real.log (bExp i / aExp i)|
  let M_bd : ℝ := μ_max ^ deg
  let coeffNorm : ℝ := 1 + ∑ r ∈ MultiIdx m deg, |coeff r|
  have hC_max_pos : 0 < C_max := by
    have : (0 : ℝ) ≤ ∑ i : Fin m, CM i := Finset.sum_nonneg fun i _ => (hCM_pos i).le
    dsimp only [C_max]; linarith
  have hμ_ge2 : 2 ≤ μ_max := by
    have : (0 : ℝ) ≤ ∑ i : Fin m, |Real.log (bExp i / aExp i)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [μ_max]; linarith
  have hM_ge1 : 1 ≤ M_bd := one_le_pow₀ (by linarith)
  have hcoeff_ge1 : 1 ≤ coeffNorm := by
    have : (0 : ℝ) ≤ ∑ r ∈ MultiIdx m deg, |coeff r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [coeffNorm]; linarith
  let K_cond : ℝ := 16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm / δ₁ + 16 * ((deg : ℝ) + 1) + 4
  let K_log : ℝ := 4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * (μ_max ^ deg) * (M_bd ^ m) *
      coeffNorm / δ₁ + C_max + 2
  let K_quad : ℝ := 64 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) ^ 2 * (μ_max ^ deg) * (M_bd ^ m) *
      coeffNorm / δ₁ + 4
  have hKc_ge4 : 4 ≤ K_cond := by
    have hnn : 0 ≤ 16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm / δ₁ + 16 * ((deg : ℝ) + 1) := by positivity
    dsimp only [K_cond]; linarith only [hnn]
  have hKc_ge16 : 16 * ((deg : ℝ) + 1) ≤ K_cond := by
    have hnn : 0 ≤ 16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm / δ₁ + 4 := by positivity
    dsimp only [K_cond]; linarith only [hnn]
  let x₁ : ℝ := max (max x_sel xM_max)
    (max ((max K_cond K_quad) ^ (1 / α)) (Real.exp K_log))
  refine ⟨x₁, le_trans (le_trans hx_sel (le_max_left _ _)) (le_max_left _ _),
    fun x hx D hD h30D hD_le => ?_⟩
  intro L_set K_fam G P I pEvent E_model
  have hx_sel' : x_sel ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
  have hx_M' : xM_max ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := hx_sel.trans hx_sel'
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have hxa_ge : max K_cond K_quad ≤ x ^ α := by
    have h1 : (max K_cond K_quad) ^ (1 / α) ≤ x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hKpos : 0 ≤ max K_cond K_quad := le_trans (by linarith only [hKc_ge4] : (0 : ℝ) ≤ K_cond) (le_max_left _ _)
    calc max K_cond K_quad = ((max K_cond K_quad) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hKpos, one_div_mul_cancel hα0.ne', Real.rpow_one]
      _ ≤ x ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
  have hxa_cond : K_cond ≤ x ^ α := (le_max_left _ _).trans hxa_ge
  have hxa_quad : K_quad ≤ x ^ α := (le_max_right _ _).trans hxa_ge
  have hxa4 : 4 ≤ x ^ α := hKc_ge4.trans hxa_cond
  have hxa16 : 16 * ((deg : ℝ) + 1) ≤ x ^ α := hKc_ge16.trans hxa_cond
  have hlogx_ge : K_log ≤ Real.log x := by
    have h1 : Real.exp K_log ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hD_le_z : ∀ ℓ ∈ D.primeFactors, (ℓ : ℝ) ≤ x ^ (1 / 1000 : ℝ) := fun ℓ hℓ =>
    (hD_le ℓ hℓ).trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hαβ, hβ]))
  obtain ⟨hL_props, hempty, hdown, hG_ge1, _, _⟩ := hsel_bd x hx_sel' D hD h30D hD_le_z
  have hG_pos : 0 < G := by linarith only [hG_ge1]
  have hg_lt1 : ∀ ℓ ∈ L_set, 0 ≤ gProb ℓ ∧ gProb ℓ < 1 := fun ℓ hℓ =>
    ⟨(hL_props ℓ hℓ).2.2.1, lt_of_le_of_lt (hL_props ℓ hℓ).2.2.2 (by norm_num)⟩
  have hI_sub : ∀ i : Fin m, I i ⊆ L_set := by
    intro i ℓ hℓ
    have hℓ' := (mem_intervalPrimes_iff hxpos).mp hℓ
    have hℓ_le_z : (ℓ : ℝ) ≤ x ^ (1 / 1000 : ℝ) := hℓ'.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [(hintervals i).2.2, hβ]))
    have hℓ_gt_xa : x ^ α < (ℓ : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).1.le) hℓ'.2.1
    have hℓ_nd_D : ¬ ℓ ∣ D := fun hd => by
      have := hD_le ℓ (Nat.mem_primeFactors.mpr ⟨hℓ'.1, hd, hD.ne'⟩); linarith only [this, hℓ_gt_xa]
    have hfl : ℓ ≤ ⌊x ^ (1 / 1000 : ℝ)⌋₊ := Nat.le_floor hℓ_le_z
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hfl), hℓ'.1⟩, hℓ_nd_D⟩
  have hI_disj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j) := fun i j hij =>
    disjoint_intervalPrimes (by linarith only [hx100]) (hdisj i j hij)
  have hpEvent_eq : ∀ (i : Fin m) (ℓ : ℕ), ℓ ∈ I i → pEvent ℓ = eventProb (isQuad i) ℓ := by
    intro i ℓ hℓ
    have hex : ∃ j : Fin m, ℓ ∈ I j := ⟨i, hℓ⟩
    simp only [pEvent, dif_pos hex]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hI_disj _ _ hne) (Classical.choose_spec hex) hℓ
    rw [hch]
  have hp_nn : ∀ (i : Fin m) (ℓ : ℕ), ℓ ∈ I i → 0 ≤ eventProb (isQuad i) ℓ := by
    intro i ℓ hℓ
    have hℓ7 := (hL_props ℓ (hI_sub i hℓ)).2.1
    have h7R : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ7
    unfold eventProb
    exact div_nonneg (Nat.cast_nonneg _) (by linarith only [h7R])
  -- Step 1: Bound each r ∈ MultiIdx m deg
  have hterm_r : ∀ r ∈ MultiIdx m deg,
      |G * (∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
            ∑ h ∈ L_set.powerset,
              sieveMass L_set (fun ℓ =>
                if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                then 0 else gProb ℓ) h * (P h) ^ 2) -
        ∏ i : Fin m, (Real.log (bExp i / aExp i)) ^ (r i)| ≤ δ₁ / coeffNorm := by
    intro r hr
    have hr_sum : (∑ i : Fin m, r i) ≤ deg := (Finset.mem_filter.mp hr).2
    have hr_le : ∀ i : Fin m, r i ≤ deg := fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hr_sum
    let T_r := Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i))
    let SOf : (∀ i : Fin m, Fin (r i) → ℕ) → Finset ℕ := fun t =>
      Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
    -- Factor ∏_{ℓ ∈ SOf t} pEvent ℓ = ∏_i ∏_j eventProb (isQuad i) (t i j)
    have hprod_t : ∀ t ∈ T_r,
        (∏ ℓ ∈ SOf t, pEvent ℓ) = ∏ i : Fin m, ∏ j : Fin (r i), eventProb (isQuad i) (t i j) := by
      intro t ht
      dsimp only [SOf]
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hti := Fintype.mem_piFinset.mp ht i
        obtain ⟨hti_pi, hti_inj⟩ := Finset.mem_filter.mp hti
        rw [Finset.prod_image (fun a _ b _ h => hti_inj h)]
        exact Finset.prod_congr rfl fun j _ => hpEvent_eq i (t i j) (Fintype.mem_piFinset.mp hti_pi j)
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun ℓ h1 h2 => ?_
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp h2
        have haI : t i a ∈ I i :=
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 a
        have hbI : t j b ∈ I j :=
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht j)).1 b
        exact Finset.disjoint_left.mp (hI_disj i j hij) haI (hEq ▸ hbI)
    let W_r : ℝ := ∑ t ∈ T_r, ∏ ℓ ∈ SOf t, pEvent ℓ
    have hWr_eq : W_r = ∏ i : Fin m, ∑ ti ∈ injTuples (I i) (r i),
        ∏ j : Fin (r i), eventProb (isQuad i) (ti j) := by
      dsimp only [W_r]
      rw [Finset.sum_congr rfl hprod_t, Finset.prod_univ_sum]
    -- Apply sieve_conditioning to each t ∈ T_r!
    have hcond_t : ∀ t ∈ T_r,
        |(G * ∑ h ∈ L_set.powerset,
            sieveMass L_set (fun ℓ => if ℓ ∈ SOf t then 0 else gProb ℓ) h * (P h) ^ 2) - 1| ≤
          8 * (deg : ℝ) / x ^ α := by
      intro t ht
      have hSt_sub : SOf t ⊆ L_set := by
        intro ℓ hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact hI_sub i (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
      have hSt_card : (SOf t).card ≤ deg := by
        calc (SOf t).card ≤ ∑ i : Fin m, (Finset.univ.image (t i)).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin m, (Finset.univ : Finset (Fin (r i))).card :=
              Finset.sum_le_sum fun i _ => Finset.card_image_le
          _ = ∑ i : Fin m, r i := Finset.sum_congr rfl fun i _ => by simp
          _ ≤ deg := hr_sum
      have hsc := sieve_conditioning hg_lt1 hSt_sub (Finset.filter_subset _ _)
        (fun J hJ => hdown J hJ (SOf t)) hG_pos
      have hg_le : ∀ ℓ ∈ SOf t, gProb ℓ ≤ 2 / x ^ α := by
        intro ℓ hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have hℓI : t i j ∈ I i :=
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j
        have hℓ_gt : x ^ α < (t i j : ℝ) :=
          lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).1.le)
            ((mem_intervalPrimes_iff hxpos).mp hℓI).2.1
        unfold gProb
        rw [div_le_div_iff₀ (by linarith only [hℓ_gt, hxa4]) (Real.rpow_pos_of_pos hxpos α)]
        linarith only [hℓ_gt, hxa4]
      have h2_div_le : 2 / x ^ α ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos α) (by norm_num)]; linarith only [hxa4]
      have h2_div_pos : 0 < 2 / x ^ α := div_pos (by norm_num) (Real.rpow_pos_of_pos hxpos α)
      have hprod_ge : (1 - 2 / x ^ α) ^ deg ≤ ∏ ℓ ∈ SOf t, (1 - gProb ℓ) := by
        have h0 : 0 ≤ 1 - 2 / x ^ α := by linarith only [h2_div_le]
        have h1 : (1 - 2 / x ^ α) ^ deg ≤ (1 - 2 / x ^ α) ^ (SOf t).card :=
          pow_le_pow_of_le_one h0 (by linarith only [h2_div_pos]) hSt_card
        refine h1.trans ?_
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => h0) fun ℓ hℓ => by linarith only [hg_le ℓ hℓ]
      have hprod_inv : (∏ ℓ ∈ SOf t, (1 - gProb ℓ))⁻¹ ≤ ((1 - 2 / x ^ α) ^ deg)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith only [h2_div_le]) deg) hprod_ge
      have hsmall : 4 * (deg : ℝ) * (2 / x ^ α) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (Real.rpow_pos_of_pos hxpos α)]
        have hdeg_nn : (0 : ℝ) ≤ (deg : ℝ) := Nat.cast_nonneg deg
        linarith only [hxa16, hdeg_nn]
      have hrat : |G * (∑ h ∈ L_set.powerset,
            sieveMass L_set (fun ℓ => if ℓ ∈ SOf t then 0 else gProb ℓ) h * (P h) ^ 2) - 1| ≤
          4 * (deg : ℝ) * (2 / x ^ α) :=
        conditioning_ratio_approx h2_div_pos.le hsmall
          (hprod_ge.trans hsc.1) (hsc.2.trans hprod_inv)
      simpa only [show 4 * (deg : ℝ) * (2 / x ^ α) = 8 * (deg : ℝ) / x ^ α by ring] using hrat
    -- Compare each coordinate i : Fin m
    have hμ_ge1 : 1 ≤ μ_max := by
      dsimp only [μ_max]
      have hsum_nn : 0 ≤ ∑ j : Fin m, |Real.log (bExp j / aExp j)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [hsum_nn]
    have hcoord_i : ∀ i : Fin m,
        let A_i := ∑ ti ∈ injTuples (I i) (r i), ∏ j : Fin (r i), eventProb (isQuad i) (ti j)
        let L_i := (Real.log (bExp i / aExp i)) ^ (r i)
        |A_i| ≤ M_bd ∧ |L_i| ≤ M_bd ∧
        |A_i - L_i| ≤ (deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg +
            16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α := by
      intro i A_i L_i
      have hxMi : xM i ≤ x := by
        have h1 : xM i ≤ ∑ j : Fin m, xM j :=
          Finset.single_le_sum (fun j _ => by linarith only [hxM_10 j]) (Finset.mem_univ i)
        have h2 : ∑ j : Fin m, xM j ≤ xM_max := by
          have hdef : xM_max = 100 + ∑ j : Fin m, xM j := rfl
          linarith only [hdef]
        linarith only [h1, h2, hx_M']
      have ⟨hM1, hM2⟩ := hM_bd i x hxMi
      set M_i := ∑ ℓ ∈ I i, eventProb (isQuad i) ℓ
      set μ_i := Real.log (bExp i / aExp i)
      have hMi_nn : 0 ≤ M_i := Finset.sum_nonneg (hp_nn i)
      have hμi_nn : 0 ≤ μ_i := Real.log_nonneg ((one_le_div (by linarith only [(hintervals i).1, hα0])).mpr (hintervals i).2.1.le)
      have hCM_le : CM i ≤ C_max := by
        have h1 : CM i ≤ ∑ j : Fin m, CM j :=
          Finset.single_le_sum (fun j _ => (hCM_pos j).le) (Finset.mem_univ i)
        have h2 : C_max = 1 + ∑ j : Fin m, CM j := rfl
        linarith only [h1, h2]
      have hM_diff : |M_i - μ_i| ≤ C_max / Real.log x :=
        hM1.trans (div_le_div_of_nonneg_right hCM_le hlogx_pos.le)
      have hC_div_le1 : C_max / Real.log x ≤ 1 := by
        rw [div_le_one hlogx_pos]
        have hterm_nn : (0 : ℝ) ≤ 4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * (μ_max ^ deg) * (M_bd ^ m) * coeffNorm / δ₁ :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) m])) (by linarith only [Nat.cast_nonneg (α := ℝ) deg])) hC_max_pos.le) (pow_nonneg (by linarith only [hμ_ge2]) _)) (pow_nonneg (by linarith only [hM_ge1]) _)) (by linarith only [hcoeff_ge1])) hδ₁.le
        have hKdef : K_log = 4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * (μ_max ^ deg) * (M_bd ^ m) * coeffNorm / δ₁ + C_max + 2 := rfl
        linarith only [hterm_nn, hKdef, hlogx_ge]
      have hμi_le_sum : |μ_i| ≤ ∑ j : Fin m, |Real.log (bExp j / aExp j)| :=
        Finset.single_le_sum (f := fun j : Fin m => |Real.log (bExp j / aExp j)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hμi_le : |μ_i| ≤ μ_max := by
        have hdef : μ_max = 2 + ∑ j : Fin m, |Real.log (bExp j / aExp j)| := rfl
        linarith only [hμi_le_sum, hdef]
      have hMi_le : |M_i| ≤ μ_max := by
        rw [abs_of_nonneg hMi_nn]
        have h1 : M_i - μ_i ≤ 1 := (abs_le.mp hM_diff).2.trans hC_div_le1
        have h2 : μ_i ≤ ∑ j : Fin m, |Real.log (bExp j / aExp j)| :=
          (le_abs_self μ_i).trans hμi_le_sum
        have hdef : μ_max = 2 + ∑ j : Fin m, |Real.log (bExp j / aExp j)| := rfl
        linarith only [h1, h2, hdef]
      have hAi_nn : 0 ≤ A_i := Finset.sum_nonneg fun ti hti =>
        Finset.prod_nonneg fun j _ => hp_nn i (ti j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hti).1 j)
      have ⟨hAi_le, hAi_gap⟩ := injTuples_prod_approx (I i) (eventProb (isQuad i)) (hp_nn i) (r i)
      have hAi_bd : |A_i| ≤ M_bd := by
        rw [abs_of_nonneg hAi_nn]
        calc A_i ≤ M_i ^ (r i) := hAi_le
          _ ≤ μ_max ^ (r i) := pow_le_pow_left₀ hMi_nn (by rwa [abs_of_nonneg hMi_nn] at hMi_le) _
          _ ≤ μ_max ^ deg := pow_le_pow_right₀ hμ_ge1 (hr_le i)
      have hLi_bd : |L_i| ≤ M_bd := by
        rw [abs_of_nonneg (pow_nonneg hμi_nn _)]
        exact (pow_le_pow_left₀ hμi_nn (by rwa [abs_of_nonneg hμi_nn] at hμi_le) _).trans
          (pow_le_pow_right₀ hμ_ge1 (hr_le i))
      have hpow_diff : |M_i ^ (r i) - μ_i ^ (r i)| ≤ (deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg := by
        have hC_nn : 0 ≤ C_max / Real.log x := div_nonneg hC_max_pos.le hlogx_pos.le
        have h1 := abs_pow_sub_pow_le hμ_ge1 hC_nn hMi_le hμi_le hM_diff (r i)
        have hri : (r i : ℝ) ≤ (deg : ℝ) := by exact_mod_cast hr_le i
        have hpow : μ_max ^ (r i) ≤ μ_max ^ deg := pow_le_pow_right₀ hμ_ge1 (hr_le i)
        calc |M_i ^ (r i) - μ_i ^ (r i)|
            ≤ (r i : ℝ) * (C_max / Real.log x) * μ_max ^ (r i) := h1
          _ ≤ (deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg :=
              mul_le_mul (mul_le_mul_of_nonneg_right hri hC_nn) hpow (pow_nonneg (by linarith only [hμ_ge1]) _)
                (mul_nonneg (Nat.cast_nonneg deg) hC_nn)
      have hgap_le : |A_i - M_i ^ (r i)| ≤ 16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAi_le)]
        have hmax_le : max 1 M_i ≤ μ_max := max_le hμ_ge1 (by rwa [abs_of_nonneg hMi_nn] at hMi_le)
        have hpow_max : (max 1 M_i) ^ (r i) ≤ μ_max ^ deg :=
          (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hmax_le _).trans (pow_le_pow_right₀ hμ_ge1 (hr_le i))
        have hri2 : ((r i : ℝ) ^ 2) ≤ ((deg : ℝ) ^ 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr_le i) 2
        have hxa_ai : x ^ α ≤ x ^ (aExp i) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).1.le
        have hM2' : (∑ ℓ ∈ I i, (eventProb (isQuad i) ℓ) ^ 2) ≤ 16 / x ^ α :=
          hM2.trans (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hxpos α) hxa_ai)
        have h16_nn : (0 : ℝ) ≤ 16 / x ^ α := div_nonneg (by norm_num) (Real.rpow_pos_of_pos hxpos α).le
        calc M_i ^ (r i) - A_i
            ≤ ((r i : ℝ) ^ 2) * (∑ ℓ ∈ I i, (eventProb (isQuad i) ℓ) ^ 2) * (max 1 M_i) ^ (r i) := hAi_gap
          _ ≤ ((deg : ℝ) ^ 2) * (16 / x ^ α) * μ_max ^ deg :=
              mul_le_mul (mul_le_mul hri2 hM2' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
                hpow_max (pow_nonneg (le_max_of_le_left zero_le_one) _) (mul_nonneg (sq_nonneg _) h16_nn)
          _ = 16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α := by ring
      refine ⟨hAi_bd, hLi_bd, ?_⟩
      calc |A_i - L_i| = |(A_i - M_i ^ (r i)) + (M_i ^ (r i) - μ_i ^ (r i))| := by
            dsimp only [L_i, μ_i]; ring_nf
        _ ≤ |A_i - M_i ^ (r i)| + |M_i ^ (r i) - μ_i ^ (r i)| := abs_add_le _ _
        _ ≤ 16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α + (deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg :=
            add_le_add hgap_le hpow_diff
        _ = (deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg + 16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α := by
            ring
    -- Bound |W_r - ∏ L_i| and |W_r|
    have hμpow_nn : 0 ≤ μ_max ^ deg := pow_nonneg (by linarith only [hμ_ge2]) deg
    have hMpow_nn : 0 ≤ M_bd ^ m := pow_nonneg (by linarith only [hM_ge1]) m
    have hcoeff_pos : 0 < coeffNorm := by linarith only [hcoeff_ge1]
    have hWr_nn : 0 ≤ W_r := Finset.sum_nonneg fun t ht => by
      rw [hprod_t t ht]
      exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
        hp_nn i (t i j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
    have hWr_le : W_r ≤ M_bd ^ m := by
      rw [hWr_eq]
      calc (∏ i : Fin m, ∑ ti ∈ injTuples (I i) (r i), ∏ j : Fin (r i), eventProb (isQuad i) (ti j))
          ≤ ∏ _i : Fin m, M_bd :=
            Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun ti hti =>
              Finset.prod_nonneg fun j _ => hp_nn i (ti j)
                (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hti).1 j))
              fun i _ => (le_abs_self _).trans (hcoord_i i).1
        _ = M_bd ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hWr_approx : |W_r - ∏ i : Fin m, (Real.log (bExp i / aExp i)) ^ (r i)| ≤
        (m : ℝ) * ((deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg +
          16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α) * M_bd ^ m := by
      have hδ_nn : 0 ≤ (deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg +
          16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α :=
        add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hC_max_pos.le hlogx_pos.le)) hμpow_nn)
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hμpow_nn) (Real.rpow_pos_of_pos hxpos α).le)
      rw [hWr_eq]
      exact abs_prod_sub_prod_le _ _ hM_ge1 hδ_nn
        (fun i => (hcoord_i i).1) (fun i => (hcoord_i i).2.1) (fun i => (hcoord_i i).2.2)
    -- Bound |G * (∑ t, ...) - W_r| ≤ (8 * deg / x^α) * M_bd ^ m
    have hG_diff : |G * (∑ t ∈ T_r, (∏ ℓ ∈ SOf t, pEvent ℓ) *
            ∑ h ∈ L_set.powerset,
              sieveMass L_set (fun ℓ => if ℓ ∈ SOf t then 0 else gProb ℓ) h * (P h) ^ 2) - W_r| ≤
        (8 * (deg : ℝ) / x ^ α) * M_bd ^ m := by
      have hre : G * (∑ t ∈ T_r, (∏ ℓ ∈ SOf t, pEvent ℓ) *
              ∑ h ∈ L_set.powerset,
                sieveMass L_set (fun ℓ => if ℓ ∈ SOf t then 0 else gProb ℓ) h * (P h) ^ 2) - W_r =
          ∑ t ∈ T_r, (∏ ℓ ∈ SOf t, pEvent ℓ) *
            ((G * ∑ h ∈ L_set.powerset,
                sieveMass L_set (fun ℓ => if ℓ ∈ SOf t then 0 else gProb ℓ) h * (P h) ^ 2) - 1) := by
        dsimp only [W_r]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hre]
      have h8_nn : 0 ≤ 8 * (deg : ℝ) / x ^ α :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_pos_of_pos hxpos α).le
      calc |∑ t ∈ T_r, _| ≤ ∑ t ∈ T_r, |_ * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ T_r, (∏ ℓ ∈ SOf t, pEvent ℓ) * (8 * (deg : ℝ) / x ^ α) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hpt_nn : 0 ≤ ∏ ℓ ∈ SOf t, pEvent ℓ := by
              rw [hprod_t t ht]
              exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
                hp_nn i (t i j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
            rw [abs_mul, abs_of_nonneg hpt_nn]
            exact mul_le_mul_of_nonneg_left (hcond_t t ht) hpt_nn
        _ = W_r * (8 * (deg : ℝ) / x ^ α) := (Finset.sum_mul _ _ _).symm
        _ ≤ (8 * (deg : ℝ) / x ^ α) * M_bd ^ m := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hWr_le h8_nn
    -- Combine the three pieces and check ≤ δ₁ / coeffNorm!
    have h1_bd : (8 * (deg : ℝ) / x ^ α) * M_bd ^ m ≤ δ₁ / (2 * coeffNorm) := by
      have hK : 16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm / δ₁ ≤ x ^ α := by
        have hnn : 0 ≤ 16 * ((deg : ℝ) + 1) + 4 := by linarith only [Nat.cast_nonneg (α := ℝ) deg]
        have hle : 16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm / δ₁ ≤ K_cond := by
          have hdef : K_cond = 16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm / δ₁ + 16 * ((deg : ℝ) + 1) + 4 := rfl
          linarith only [hnn, hdef]
        linarith only [hle, hxa_cond]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos α) (mul_pos two_pos hcoeff_pos)]
      have hK' := (div_le_iff₀ hδ₁).mp hK
      have hcmp : 8 * (deg : ℝ) * M_bd ^ m * (2 * coeffNorm) ≤
          16 * ((deg : ℝ) + 1) * (M_bd ^ m + 1) * coeffNorm := by
        have hnn1 : 0 ≤ (deg : ℝ) := Nat.cast_nonneg deg
        nlinarith only [hnn1, hMpow_nn, hcoeff_pos]
      linarith only [hK', hcmp]
    have h2_bd : (m : ℝ) * ((deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg) * M_bd ^ m ≤
        δ₁ / (4 * coeffNorm) := by
      have hK : 4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * (μ_max ^ deg) * (M_bd ^ m) *
          coeffNorm / δ₁ ≤ Real.log x := by
        have hle : 4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * (μ_max ^ deg) * (M_bd ^ m) *
            coeffNorm / δ₁ ≤ K_log := by
          have hdef : K_log = 4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * (μ_max ^ deg) * (M_bd ^ m) * coeffNorm / δ₁ + C_max + 2 := rfl
          linarith only [hC_max_pos, hdef]
        linarith only [hle, hlogx_ge]
      have hK' := (div_le_iff₀ hδ₁).mp hK
      have hlhs : (m : ℝ) * ((deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg) * M_bd ^ m =
          ((m : ℝ) * (deg : ℝ) * C_max * μ_max ^ deg * M_bd ^ m) / Real.log x := by ring
      rw [hlhs, div_le_div_iff₀ hlogx_pos (mul_pos (by norm_num) hcoeff_pos)]
      have hcmp : (m : ℝ) * (deg : ℝ) * C_max * μ_max ^ deg * M_bd ^ m * (4 * coeffNorm) ≤
          4 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) * C_max * μ_max ^ deg * M_bd ^ m * coeffNorm := by
        have h1 : (m : ℝ) * (deg : ℝ) ≤ ((m : ℝ) + 1) * ((deg : ℝ) + 1) := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hd0 : (0 : ℝ) ≤ (deg : ℝ) := Nat.cast_nonneg deg
          nlinarith only [hm0, hd0]
        have hnn : 0 ≤ 4 * C_max * μ_max ^ deg * M_bd ^ m * coeffNorm :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_max_pos.le) hμpow_nn) hMpow_nn) hcoeff_pos.le
        nlinarith only [h1, hnn]
      linarith only [hK', hcmp]
    have h3_bd : (m : ℝ) * (16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α) * M_bd ^ m ≤
        δ₁ / (4 * coeffNorm) := by
      have hK : 64 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) ^ 2 * (μ_max ^ deg) * (M_bd ^ m) *
          coeffNorm / δ₁ ≤ x ^ α := by
        have hle : 64 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) ^ 2 * (μ_max ^ deg) * (M_bd ^ m) *
            coeffNorm / δ₁ ≤ K_quad := by
          have hdef : K_quad = 64 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) ^ 2 * (μ_max ^ deg) * (M_bd ^ m) * coeffNorm / δ₁ + 4 := rfl
          linarith only [hdef]
        linarith only [hle, hxa_quad]
      have hK' := (div_le_iff₀ hδ₁).mp hK
      have hlhs : (m : ℝ) * (16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α) * M_bd ^ m =
          (16 * (m : ℝ) * ((deg : ℝ) ^ 2) * μ_max ^ deg * M_bd ^ m) / x ^ α := by ring
      rw [hlhs, div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos α) (mul_pos (by norm_num) hcoeff_pos)]
      have hcmp : 16 * (m : ℝ) * ((deg : ℝ) ^ 2) * μ_max ^ deg * M_bd ^ m * (4 * coeffNorm) ≤
          64 * ((m : ℝ) + 1) * ((deg : ℝ) + 1) ^ 2 * μ_max ^ deg * M_bd ^ m * coeffNorm := by
        have h1 : (m : ℝ) * ((deg : ℝ) ^ 2) ≤ ((m : ℝ) + 1) * ((deg : ℝ) + 1) ^ 2 := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hd0 : (0 : ℝ) ≤ (deg : ℝ) := Nat.cast_nonneg deg
          have hd2 : (deg : ℝ) ^ 2 ≤ ((deg : ℝ) + 1) ^ 2 := by nlinarith only [hd0]
          nlinarith only [hm0, hd0, hd2]
        have hnn : 0 ≤ 64 * μ_max ^ deg * M_bd ^ m * coeffNorm :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμpow_nn) hMpow_nn) hcoeff_pos.le
        nlinarith only [h1, hnn]
      linarith only [hK', hcmp]
    set S_model : ℝ := ∑ t ∈ T_r, (∏ ℓ ∈ SOf t, pEvent ℓ) *
      ∑ h ∈ L_set.powerset, sieveMass L_set (fun ℓ => if ℓ ∈ SOf t then 0 else gProb ℓ) h * (P h) ^ 2
    set L_prod : ℝ := ∏ i : Fin m, (Real.log (bExp i / aExp i)) ^ (r i)
    change |G * S_model - L_prod| ≤ δ₁ / coeffNorm
    have htri : |G * S_model - L_prod| ≤ |G * S_model - W_r| + |W_r - L_prod| := by
      have hre : G * S_model - L_prod = (G * S_model - W_r) + (W_r - L_prod) := by ring
      rw [hre]; exact abs_add_le _ _
    have h12 : |G * S_model - W_r| + |W_r - L_prod| ≤
        (8 * (deg : ℝ) / x ^ α) * M_bd ^ m +
          (m : ℝ) * ((deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg) * M_bd ^ m +
          (m : ℝ) * (16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α) * M_bd ^ m := by
      have hadd := add_le_add hG_diff hWr_approx
      have hre : (8 * (deg : ℝ) / x ^ α) * M_bd ^ m +
          (m : ℝ) * ((deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg +
            16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α) * M_bd ^ m =
          (8 * (deg : ℝ) / x ^ α) * M_bd ^ m +
            (m : ℝ) * ((deg : ℝ) * (C_max / Real.log x) * μ_max ^ deg) * M_bd ^ m +
            (m : ℝ) * (16 * ((deg : ℝ) ^ 2) * (μ_max ^ deg) / x ^ α) * M_bd ^ m := by ring
      change |G * S_model - W_r| + |W_r - L_prod| ≤ _ at hadd
      linarith only [hadd, hre]
    have hsum_δ : δ₁ / (2 * coeffNorm) + δ₁ / (4 * coeffNorm) + δ₁ / (4 * coeffNorm) =
        δ₁ / coeffNorm := by field_simp [hcoeff_pos.ne']; ring
    linarith only [htri, h12, h1_bd, h2_bd, h3_bd, hsum_δ]
  -- Step 2: Sum over r ∈ MultiIdx m deg
  have hsum_re : G * E_model - poissonExpect coeff deg aExp bExp =
      ∑ r ∈ MultiIdx m deg, coeff r *
        (G * (∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
              ∑ h ∈ L_set.powerset,
                sieveMass L_set (fun ℓ =>
                  if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                  then 0 else gProb ℓ) h * (P h) ^ 2) -
          ∏ i : Fin m, (Real.log (bExp i / aExp i)) ^ (r i)) := by
    dsimp only [E_model, poissonExpect]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum_re]
  calc |∑ r ∈ MultiIdx m deg, _|
      ≤ ∑ r ∈ MultiIdx m deg, |coeff r * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ MultiIdx m deg, |coeff r| * (δ₁ / coeffNorm) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hterm_r r hr) (abs_nonneg _)
    _ = (∑ r ∈ MultiIdx m deg, |coeff r|) * (δ₁ / coeffNorm) := (Finset.sum_mul _ _ _).symm
    _ ≤ coeffNorm * (δ₁ / coeffNorm) := by
        have hle : (∑ r ∈ MultiIdx m deg, |coeff r|) ≤ coeffNorm := by dsimp only [coeffNorm]; linarith
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = δ₁ := mul_div_cancel₀ δ₁ (by linarith)

/-- Recombination of the masked model over `L_set = L_lo ∪ L_hi`:
`0 ≤ E_model` and for every `x^α`-smooth `u` coprime to `D`, the conditioned model
expectation `M_u` is bounded above by `divisorCost D u * E_model`. -/
private lemma sieve_recombined_upper
    {α x : ℝ} {D : ℕ} (h30D : 30 ∣ D)
    {m deg : ℕ} (L_set : Finset ℕ) (I : Fin m → Finset ℕ)
    (hI_sub : ∀ i, I i ⊆ L_set) (hI_gt : ∀ i, ∀ ℓ ∈ I i, x ^ α < (ℓ : ℝ))
    (hI_disj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hL_props : ∀ ℓ ∈ L_set, ℓ.Prime ∧ 7 ≤ ℓ)
    (pEvent : ℕ → ℝ) (hp_nn : ∀ ℓ ∈ L_set, 0 ≤ pEvent ℓ)
    (hp_le : ∀ ℓ ∈ L_set, pEvent ℓ ≤ 2 / ((ℓ : ℝ) - 1))
    (coeff : (Fin m → ℕ) → ℝ)
    (hF_nn : ∀ v : Fin m → ℕ, 0 ≤ evalFalling coeff deg v)
    (P : Finset ℕ → ℝ) :
    let E_model : ℝ :=
      ∑ r ∈ MultiIdx m deg, coeff r *
        ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
            ∑ h ∈ L_set.powerset,
              sieveMass L_set (fun ℓ =>
                if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                then 0 else gProb ℓ) h * (P h) ^ 2
    let M_u : ℕ → ℝ := fun u =>
      ∑ r ∈ MultiIdx m deg, coeff r *
        ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
            ∑ h ∈ L_set.powerset,
              sieveMass L_set (fun ℓ =>
                if ℓ ∈ L_set.filter (· ∣ u) ∪
                    Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                then 0 else gProb ℓ) h * (P h) ^ 2
    0 ≤ E_model ∧
    ∀ u : ℕ, isSmooth (x ^ α) u → Nat.Coprime u D →
      M_u u ≤ divisorCost D u * E_model := by
  intro E_model M_u
  set L_lo : Finset ℕ := L_set.filter (fun ℓ => (ℓ : ℝ) ≤ x ^ α)
  set L_hi : Finset ℕ := L_set.filter (fun ℓ => x ^ α < (ℓ : ℝ))
  have hdisj_lh : Disjoint L_lo L_hi := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hunion_lh : L_lo ∪ L_hi = L_set := by
    ext ℓ
    simp only [L_lo, L_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : (ℓ : ℝ) ≤ x ^ α
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  have hI_hi : ∀ i, I i ⊆ L_hi := fun i ℓ hℓ =>
    Finset.mem_filter.mpr ⟨hI_sub i hℓ, hI_gt i ℓ hℓ⟩
  have hg_lt1 : ∀ ℓ ∈ L_lo, 0 ≤ gProb ℓ ∧ gProb ℓ < 1 := by
    intro ℓ hℓ
    have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hL_props ℓ (Finset.mem_filter.mp hℓ).1).2
    unfold gProb
    exact ⟨div_nonneg zero_le_one (by linarith only [h7]), (div_lt_one (by linarith only [h7])).mpr (by linarith only [h7])⟩
  let Q : Finset ℕ → ℝ := fun h_lo =>
    ∑ r ∈ MultiIdx m deg, coeff r *
      ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
        (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
          ∑ h_hi ∈ L_hi.powerset,
            sieveMass L_hi (fun ℓ =>
              if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
              then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2
  have hQ_nn : ∀ h_lo : Finset ℕ, 0 ≤ Q h_lo := fun h_lo =>
    hi_model_recombined_nonneg L_hi I hI_hi hI_disj gProb pEvent
      (fun ℓ hℓ => by
        have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hL_props ℓ (Finset.mem_filter.mp hℓ).1).2
        unfold gProb; exact div_nonneg zero_le_one (by linarith only [h7]))
      (fun ℓ hℓ => hp_nn ℓ (Finset.mem_filter.mp hℓ).1)
      (fun ℓ hℓ => by
        have hℓL := (Finset.mem_filter.mp hℓ).1
        have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hL_props ℓ hℓL).2
        have hp2 := hp_le ℓ hℓL
        unfold gProb
        have h3 : 3 / ((ℓ : ℝ) - 1) ≤ 1 := (div_le_one (by linarith only [h7])).mpr (by linarith only [h7])
        have hadd : (1 : ℝ) / ((ℓ : ℝ) - 1) + 2 / ((ℓ : ℝ) - 1) = 3 / ((ℓ : ℝ) - 1) := by ring
        linarith only [hp2, h3, hadd])
      coeff hF_nn P h_lo
  -- Express E_model and M_u u in terms of Q!
  have hsplit_mask : ∀ (U : Finset ℕ), U ⊆ L_lo →
      (∑ r ∈ MultiIdx m deg, coeff r *
        ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
            ∑ h ∈ L_set.powerset,
              sieveMass L_set (fun ℓ =>
                if ℓ ∈ U ∪ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                then 0 else gProb ℓ) h * (P h) ^ 2) =
      ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo * Q h_lo := by
    intro U hU
    have hinner : ∀ r ∈ MultiIdx m deg,
        ∀ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
        (∑ h ∈ L_set.powerset,
            sieveMass L_set (fun ℓ =>
              if ℓ ∈ U ∪ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
              then 0 else gProb ℓ) h * (P h) ^ 2) =
        ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
          ∑ h_hi ∈ L_hi.powerset,
            sieveMass L_hi (fun ℓ =>
              if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
              then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2 := by
      intro r _ t ht
      rw [← hunion_lh, sieveMass_union_sum L_lo L_hi hdisj_lh]
      have hSt_hi : Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)) ⊆ L_hi := by
        intro ℓ hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact hI_hi i (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
      refine Finset.sum_congr rfl fun h_lo _ => ?_
      congr 1
      · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hnotS : ℓ ∉ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)) :=
          fun h => Finset.disjoint_left.mp hdisj_lh hℓ (hSt_hi h)
        simp [Finset.mem_union, hnotS]
      · refine Finset.sum_congr rfl fun h_hi _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hnotU : ℓ ∉ U := fun h => Finset.disjoint_right.mp hdisj_lh hℓ (hU h)
        simp [Finset.mem_union, hnotU]
    calc _ = ∑ r ∈ MultiIdx m deg, coeff r *
          ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
              ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
                ∑ h_hi ∈ L_hi.powerset,
                  sieveMass L_hi (fun ℓ =>
                    if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                    then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2 :=
          Finset.sum_congr rfl fun r hr => congrArg (coeff r * ·)
            (Finset.sum_congr rfl fun t ht => congrArg (_ * ·) (hinner r hr t ht))
      _ = ∑ r ∈ MultiIdx m deg, ∑ h_lo ∈ L_lo.powerset,
            sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
              (coeff r * ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
                (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
                  ∑ h_hi ∈ L_hi.powerset,
                    sieveMass L_hi (fun ℓ =>
                      if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                      then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have h1 : (∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
              (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
                ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
                  ∑ h_hi ∈ L_hi.powerset,
                    sieveMass L_hi (fun ℓ =>
                      if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                      then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2) =
              ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
                ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
                  (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
                    ∑ h_hi ∈ L_hi.powerset,
                      sieveMass L_hi (fun ℓ =>
                        if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                        then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2 := by
            have ha : ∀ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
                (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
                  (∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
                    ∑ h_hi ∈ L_hi.powerset,
                      sieveMass L_hi (fun ℓ =>
                        if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                        then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2) =
                ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo *
                  ((∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
                    ∑ h_hi ∈ L_hi.powerset,
                      sieveMass L_hi (fun ℓ =>
                        if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                        then 0 else gProb ℓ) h_hi * (P (h_lo ∪ h_hi)) ^ 2) := by
              intro t _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h_lo _ => by ring
            rw [Finset.sum_congr rfl ha, Finset.sum_comm]
            refine Finset.sum_congr rfl fun h_lo _ => (Finset.mul_sum _ _ _).symm
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h_lo _ => by ring
      _ = ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U then 0 else gProb ℓ) h_lo * Q h_lo := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h_lo _ => (Finset.mul_sum _ _ _).symm
  have hE_eq : E_model = ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo gProb h_lo * Q h_lo := by
    have h0 := hsplit_mask ∅ (Finset.empty_subset _)
    simpa [E_model] using h0
  have hE_nn : 0 ≤ E_model := by
    rw [hE_eq]
    exact Finset.sum_nonneg fun h_lo _ =>
      mul_nonneg (sieve_mass_nonneg hg_lt1 h_lo) (hQ_nn h_lo)
  refine ⟨hE_nn, fun u hsm huD => ?_⟩
  let U_u : Finset ℕ := L_set.filter (· ∣ u)
  have hUu_sub : U_u ⊆ L_lo := by
    intro ℓ hℓ
    obtain ⟨hℓL, hℓd⟩ := Finset.mem_filter.mp hℓ
    have hℓp := (hL_props ℓ hℓL).1
    exact Finset.mem_filter.mpr ⟨hℓL, hsm.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓp, hℓd, hsm.1.ne'⟩)⟩
  have hMu_eq : M_u u =
      ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U_u then 0 else gProb ℓ) h_lo * Q h_lo :=
    hsplit_mask U_u hUu_sub
  -- Apply sieve_mask_mass on L_lo!
  have hmask_pos : 0 < ∏ ℓ ∈ U_u, (1 - gProb ℓ) :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.mpr (hg_lt1 ℓ (hUu_sub hℓ)).2
  have hUu_le_cost : (∏ ℓ ∈ U_u, (1 - gProb ℓ))⁻¹ ≤ divisorCost D u := by
    rw [← Finset.prod_inv_distrib]
    have hsub_u : U_u ⊆ u.primeFactors.filter (fun ℓ => ¬ ℓ ∣ D) := by
      intro ℓ hℓ
      obtain ⟨hℓL, hℓd⟩ := Finset.mem_filter.mp hℓ
      have hℓp := (hL_props ℓ hℓL).1
      have hnd : ¬ ℓ ∣ D := fun hd => by
        have := (Nat.dvd_gcd hℓd hd).trans (by rw [huD.gcd_eq_one])
        exact hℓp.not_dvd_one this
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓd, hsm.1.ne'⟩, hnd⟩
    unfold divisorCost
    rw [← Finset.prod_sdiff hsub_u]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun ℓ hℓ => inv_nonneg.mpr
      (sub_nonneg.mpr (hg_lt1 ℓ (hUu_sub hℓ)).2.le)) ?_
    have h1_prod : (1 : ℝ) = ∏ _ℓ ∈ u.primeFactors.filter (fun ℓ => ¬ ℓ ∣ D) \ U_u, (1 : ℝ) :=
      (Finset.prod_const_one).symm
    conv_lhs => rw [h1_prod]
    refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun ℓ hℓ => ?_
    have hℓf := (Finset.mem_sdiff.mp hℓ).1
    obtain ⟨hℓu, hndD⟩ := Finset.mem_filter.mp hℓf
    have hℓp := Nat.prime_of_mem_primeFactors hℓu
    have h5 : 5 ≤ ℓ := by
      have h2 : 2 ≠ ℓ := fun h => hndD (h ▸ (by omega : 2 ∣ 30).trans h30D)
      have h3 : 3 ≠ ℓ := fun h => hndD (h ▸ (by omega : 3 ∣ 30).trans h30D)
      have h4 : ℓ ≠ 4 := fun h => by subst h; exact absurd hℓp (by decide)
      have := hℓp.two_le; omega
    have h5R : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5
    have hlt1 : (1 : ℝ) / ((ℓ : ℝ) - 1) < 1 := (div_lt_one (by linarith only [h5R])).mpr (by linarith only [h5R])
    have hpos1 : 0 < (1 : ℝ) / ((ℓ : ℝ) - 1) := div_pos one_pos (by linarith only [h5R])
    rw [one_le_inv₀ (by linarith only [hlt1])]
    linarith only [hpos1]
  rw [hMu_eq, hE_eq]
  have hstep : (∏ ℓ ∈ U_u, (1 - gProb ℓ)) *
      (∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U_u then 0 else gProb ℓ) h_lo * Q h_lo) ≤
      ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo gProb h_lo * Q h_lo := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h_lo _ => ?_
    have hm := sieve_mask_mass hg_lt1 U_u h_lo
    rw [Finset.inter_eq_right.mpr hUu_sub] at hm
    calc (∏ ℓ ∈ U_u, (1 - gProb ℓ)) *
          (sieveMass L_lo (fun ℓ => if ℓ ∈ U_u then 0 else gProb ℓ) h_lo * Q h_lo)
        = (sieveMass L_lo (fun ℓ => if ℓ ∈ U_u then 0 else gProb ℓ) h_lo *
            ∏ ℓ ∈ U_u, (1 - gProb ℓ)) * Q h_lo := by ring
      _ ≤ sieveMass L_lo gProb h_lo * Q h_lo :=
          mul_le_mul_of_nonneg_right hm (hQ_nn h_lo)
  have hdiv : (∑ h_lo ∈ L_lo.powerset, sieveMass L_lo (fun ℓ => if ℓ ∈ U_u then 0 else gProb ℓ) h_lo * Q h_lo) ≤
      (∏ ℓ ∈ U_u, (1 - gProb ℓ))⁻¹ *
        ∑ h_lo ∈ L_lo.powerset, sieveMass L_lo gProb h_lo * Q h_lo := by
    have := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hmask_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hmask_pos.ne', one_mul] at this
  exact hdiv.trans (mul_le_mul_of_nonneg_right hUu_le_cost (by rwa [← hE_eq]))

/-- Comparison between the actual weighted `P^2 F` sum on `u ≡ a [MOD D]` and the
masked model mixture via `crt_residue_tuple_moment` and `sieve_square_error`. -/
private lemma sieve_actual_vs_model_bound
    (win : SmoothWindow) {α β x Cap : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hx100 : 100 ≤ x)
    (hCap_pos : 0 < Cap)
    {g D a : ℕ} (hg : 0 < g) (hD : 0 < D) (h30D : 30 ∣ D)
    (hgD : g.primeFactors ⊆ D.primeFactors) (haD : Nat.Coprime a D)
    {m deg : ℕ} (aExp bExp : Fin m → ℝ) (isQuad : Fin m → Bool)
    (hintervals : ∀ i : Fin m, α < aExp i ∧ aExp i < bExp i ∧ bExp i ≤ β)
    (hdisj : ∀ i j : Fin m, i ≠ j → bExp i ≤ aExp j ∨ bExp j ≤ aExp i)
    (hdeg_bd : β * (deg : ℝ) ≤ 1 / 1000)
    (coeff : (Fin m → ℕ) → ℝ)
    (hD_le_x7 : (D : ℝ) ≤ x ^ (7 / 100 : ℝ))
    (hL_props : ∀ ℓ ∈ selbergPrimes x D, ℓ.Prime ∧ 7 ≤ ℓ ∧ 0 ≤ gProb ℓ ∧ gProb ℓ ≤ 1 / 6)
    (hG_ge1 : 1 ≤ sieveNormalizer (selbergFamily x D) gProb)
    (hsum3 : (∑ J ∈ selbergFamily x D, (3 : ℝ) ^ J.card) ≤ (x ^ (1 / 100 : ℝ)) ^ 2)
    (hI_sub : ∀ i : Fin m, intervalPrimes x (aExp i) (bExp i) ⊆ selbergPrimes x D)
    (hap : ∀ M b : ℕ, 2 ≤ M → (M : ℝ) ≤ x ^ (1 / 10 : ℝ) → Nat.Coprime b M →
      |(∑ u ∈ Finset.range (⌊x / g⌋₊ + 1), if u ≡ b [MOD M] then smoothWeight win α x g u else 0) -
        (1 / (M.totient : ℝ)) *
          (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1), if Nat.Coprime u M then smoothWeight win α x g u else 0)| ≤
        Cap * x ^ (2 / 3 : ℝ) * (M : ℝ)) :
    let N := Finset.range (⌊x / g⌋₊ + 1)
    let L_set := selbergPrimes x D
    let P := selbergP x D
    let I : Fin m → Finset ℕ := fun i => intervalPrimes x (aExp i) (bExp i)
    let pEvent : ℕ → ℝ := fun ℓ =>
      if h : ∃ i : Fin m, ℓ ∈ I i then eventProb (isQuad (Classical.choose h)) ℓ else 0
    let hitSet : ℕ → Finset ℕ := fun u => L_set.filter (fun ℓ => ℓ ∣ g * u + 1)
    let M_u : ℕ → ℝ := fun u =>
      ∑ r ∈ MultiIdx m deg, coeff r *
        ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
            ∑ h ∈ L_set.powerset,
              sieveMass L_set (fun ℓ =>
                if ℓ ∈ L_set.filter (· ∣ u) ∪
                    Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                then 0 else gProb ℓ) h * (P h) ^ 2
    (∑ u ∈ N, if u ≡ a [MOD D] then
        smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
          evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
      else 0) ≤
    (1 / (D.totient : ℝ)) *
      (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0) +
    (1 + ∑ r ∈ MultiIdx m deg, |coeff r|) * (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) *
      (x ^ (1 / 100 : ℝ)) ^ 6 * x ^ (2 * (β * (deg : ℝ))) := by
  intro N L_set P I pEvent hitSet M_u
  have hxpos : 0 < x := by linarith only [hx100]
  set R : ℝ := x ^ (1 / 100 : ℝ)
  set K_fam := selbergFamily x D
  set G := sieveNormalizer K_fam gProb
  have hG_pos : 0 < G := by linarith only [hG_ge1]
  set coeffNorm : ℝ := 1 + ∑ r ∈ MultiIdx m deg, |coeff r|
  let isQ_of : ℕ → Bool := fun ℓ =>
    if h : ∃ i : Fin m, ℓ ∈ I i then isQuad (Classical.choose h) else false
  have hI_disj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j) := fun i j hij =>
    disjoint_intervalPrimes (by linarith only [hx100]) (hdisj i j hij)
  have hisQ_eq : ∀ (i : Fin m) (ℓ : ℕ), ℓ ∈ I i → isQ_of ℓ = isQuad i := by
    intro i ℓ hℓ
    have hex : ∃ j : Fin m, ℓ ∈ I j := ⟨i, hℓ⟩
    simp only [isQ_of, dif_pos hex]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hI_disj _ _ hne) (Classical.choose_spec hex) hℓ
    rw [hch]
  have hpEvent_eq : ∀ (i : Fin m) (ℓ : ℕ), ℓ ∈ I i → pEvent ℓ = eventProb (isQ_of ℓ) ℓ := by
    intro i ℓ hℓ
    have hex : ∃ j : Fin m, ℓ ∈ I j := ⟨i, hℓ⟩
    simp only [pEvent, isQ_of, dif_pos hex]
  -- Expand evalFalling on actual integers u
  have hact_exp : (∑ u ∈ N, if u ≡ a [MOD D] then
        smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
          evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
      else 0) =
      ∑ r ∈ MultiIdx m deg, coeff r *
        ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          ∑ h ∈ L_set.powerset,
            (∑ u ∈ N, if u ≡ a [MOD D] ∧ hitSet u = h ∧
                (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                  primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
              then smoothWeight win α x g u else 0) * (P h) ^ 2 := by
    have hEval_u : ∀ u : ℕ,
        evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1)) =
          ∑ r ∈ MultiIdx m deg, coeff r *
            ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
              if ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                  primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)
              then (1 : ℝ) else 0 := by
      intro u
      unfold evalFalling Bvec divCount
      refine Finset.sum_congr rfl fun r _ => congrArg (coeff r * ·) ?_
      have h1 : ∏ i : Fin m, (((I i).filter (fun ℓ => primeDivEvent (isQuad i) ℓ (g * u + 1))).card.descFactorial (r i) : ℝ) =
          ∏ i : Fin m, ∑ ti ∈ injTuples (I i) (r i),
            if ∀ j : Fin (r i), primeDivEvent (isQuad i) (ti j) (g * u + 1) then (1 : ℝ) else 0 :=
        Finset.prod_congr rfl fun i _ => descFactorial_filter_eq_sum (I i) _ (r i)
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      by_cases hall : ∀ i : Fin m, ∀ j : Fin (r i), primeDivEvent (isQuad i) (t i j) (g * u + 1)
      · have hS : ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
            primeDivEvent (isQ_of ℓ) ℓ (g * u + 1) := by
          intro ℓ hℓ
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
          have hℓI : t i j ∈ I i :=
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j
          rw [hisQ_eq i (t i j) hℓI]; exact hall i j
        rw [if_pos hS]
        exact Finset.prod_eq_one fun i _ => if_pos (hall i)
      · have hS : ¬ (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
            primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)) := by
          intro h; apply hall; intro i j
          have hℓI : t i j ∈ I i :=
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j
          have := h (t i j) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
          rwa [hisQ_eq i (t i j) hℓI] at this
        rw [if_neg hS]
        push Not at hall
        obtain ⟨i, j, hj⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hj (h j))
    have h1 : (∑ u ∈ N, if u ≡ a [MOD D] then
          smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
            evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
        else 0) =
        ∑ r ∈ MultiIdx m deg, coeff r *
          ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            ∑ u ∈ N, if u ≡ a [MOD D] ∧
                (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                  primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
              then smoothWeight win α x g u * (P (hitSet u)) ^ 2 else 0 := by
      have hpull : ∀ u ∈ N,
          (if u ≡ a [MOD D] then
            smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
              evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
          else 0) =
          ∑ r ∈ MultiIdx m deg, coeff r *
            ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
              if u ≡ a [MOD D] ∧
                  (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                    primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
                then smoothWeight win α x g u * (P (hitSet u)) ^ 2 else 0 := by
        intro u _
        rw [hEval_u u]
        by_cases hua : u ≡ a [MOD D]
        · rw [if_pos hua, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hS : ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
              primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)
          · rw [if_pos hS, if_pos ⟨hua, hS⟩, mul_one]
          · rw [if_neg hS, if_neg (fun h => hS h.2), mul_zero]
        · rw [if_neg hua]; symm
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Finset.sum_eq_zero fun t _ => by simp [hua], mul_zero]
      rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => congrArg (coeff r * ·) ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hhit_mem : hitSet u ∈ L_set.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single_of_mem (hitSet u) hhit_mem]
    · by_cases h1 : u ≡ a [MOD D]
      · by_cases h2 : ∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
            primeDivEvent (isQ_of ℓ) ℓ (g * u + 1)
        · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, rfl, h2⟩]
        · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2.2), zero_mul]
      · simp [h1]
    · intro h _ hne
      have : ¬ hitSet u = h := fun he => hne he.symm
      simp [this]
  -- Expand model sum into (r, t) tuples too
  have hmod_exp : (1 / (D.totient : ℝ)) *
        (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0) =
      ∑ r ∈ MultiIdx m deg, coeff r *
        ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          ∑ h ∈ L_set.powerset,
            ((∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ)) *
              ∑ u ∈ N, if Nat.Coprime u D then
                smoothWeight win α x g u *
                  sieveMass L_set (fun ℓ =>
                    if ℓ ∈ L_set.filter (· ∣ u) ∪
                        Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                    then 0 else gProb ℓ) h
              else 0) * (P h) ^ 2 := by
    have hp_eq_St : ∀ r ∈ MultiIdx m deg,
        ∀ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
        (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) =
        ∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), eventProb (isQ_of ℓ) ℓ := by
      intro r _ t ht
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hpEvent_eq i (t i j) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
    have hpull : ∀ u ∈ N,
        (if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0) =
        ∑ r ∈ MultiIdx m deg, coeff r *
          ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
              eventProb (isQ_of ℓ) ℓ) *
              ∑ h ∈ L_set.powerset,
                (if Nat.Coprime u D then
                  smoothWeight win α x g u *
                    sieveMass L_set (fun ℓ =>
                      if ℓ ∈ L_set.filter (· ∣ u) ∪
                          Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                      then 0 else gProb ℓ) h
                else 0) * (P h) ^ 2 := by
      intro u _
      by_cases huD : Nat.Coprime u D
      · rw [if_pos huD]; dsimp only [M_u]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t ht => ?_
        rw [hp_eq_St r hr t ht, mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun h _ => by rw [if_pos huD]; ring
      · rw [if_neg huD]; symm
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Finset.sum_eq_zero fun t _ => ?_, mul_zero]
        rw [Finset.sum_eq_zero fun h _ => by simp [huD], mul_zero]
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_mul]; ring
  -- Bound each (r, t) difference via crt_residue_tuple_moment + sieve_square_error!
  have herr_rt : ∀ r ∈ MultiIdx m deg,
      ∀ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
      let S_t := Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
      let μ_t : Finset ℕ → ℝ := fun h =>
        ∑ u ∈ N, if u ≡ a [MOD D] ∧ hitSet u = h ∧
            (∀ ℓ ∈ S_t, primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
          then smoothWeight win α x g u else 0
      let m_t : Finset ℕ → ℝ := fun h =>
        (∏ ℓ ∈ S_t, eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ)) *
          ∑ u ∈ N, if Nat.Coprime u D then
            smoothWeight win α x g u *
              sieveMass L_set (fun ℓ => if ℓ ∈ L_set.filter (· ∣ u) ∪ S_t then 0 else gProb ℓ) h
          else 0
      |(∑ h ∈ L_set.powerset, μ_t h * (P h) ^ 2) - (∑ h ∈ L_set.powerset, m_t h * (P h) ^ 2)| ≤
        (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 6 * x ^ (β * (deg : ℝ)) := by
    intro r hr t ht S_t μ_t m_t
    have hr_sum : (∑ i : Fin m, r i) ≤ deg := (Finset.mem_filter.mp hr).2
    have hSt_sub : S_t ⊆ L_set := by
      intro ℓ hℓ
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hI_sub i (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j)
    have hSt_gt : ∀ ℓ ∈ S_t, x ^ α < (ℓ : ℝ) := by
      intro ℓ hℓ
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have hℓI : t i j ∈ I i :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).1.le)
        ((mem_intervalPrimes_iff hxpos).mp hℓI).2.1
    have hSt_card : S_t.card ≤ deg := by
      calc S_t.card ≤ ∑ i : Fin m, (Finset.univ.image (t i)).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m, r i := Finset.sum_le_sum fun i _ =>
            Finset.card_image_le.trans (by simp)
        _ ≤ deg := hr_sum
    have hSt_prod : ((∏ ℓ ∈ S_t, ℓ : ℕ) : ℝ) ≤ x ^ (β * (deg : ℝ)) := by
      have hle_xb : ∀ ℓ ∈ S_t, (ℓ : ℝ) ≤ x ^ β := by
        intro ℓ hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hℓ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have hℓI : t i j ∈ I i :=
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1 j
        exact ((mem_intervalPrimes_iff hxpos).mp hℓI).2.2.trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).2.2)
      calc ((∏ ℓ ∈ S_t, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ S_t, (ℓ : ℝ) := by push_cast; rfl
        _ ≤ ∏ _ℓ ∈ S_t, x ^ β := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hle_xb
        _ = (x ^ β) ^ S_t.card := Finset.prod_const _
        _ ≤ (x ^ β) ^ deg := pow_le_pow_right₀ (Real.one_le_rpow (by linarith only [hx100]) (by linarith only [hα0, hαβ])) hSt_card
        _ = x ^ (β * (deg : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    have hL_crt : ∀ ℓ ∈ L_set, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ D ∧ ¬ ℓ ∣ g := by
      intro ℓ hℓ
      have h1 := hL_props ℓ hℓ
      have hndD : ¬ ℓ ∣ D := (Finset.mem_filter.mp hℓ).2
      have hndg : ¬ ℓ ∣ g := fun hd =>
        hndD (Nat.dvd_of_mem_primeFactors (hgD (Nat.mem_primeFactors.mpr ⟨h1.1, hd, hg.ne'⟩)))
      exact ⟨h1.1, by have := h1.2.1; omega, hndD, hndg⟩
    set δ_crt : ℝ := (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 2 * x ^ (β * (deg : ℝ))
    have hm_err : ∀ u ∈ K_fam, ∀ v ∈ K_fam, ∀ w ⊆ u ∪ v,
        |sieveMoment L_set (fun h => μ_t h - m_t h) w| ≤ δ_crt := by
      intro u hu v hv w hw
      have hw_sub : w ⊆ L_set := hw.trans (Finset.union_subset
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1))
      have hw_prod : ((∏ ℓ ∈ w, ℓ : ℕ) : ℝ) ≤ R ^ 2 := by
        have hpos_u : 0 < ∏ ℓ ∈ u, ℓ := Finset.prod_pos fun ℓ hℓ =>
          (hL_props ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1 hℓ)).1.pos
        have hpos_v : 0 < ∏ ℓ ∈ v, ℓ := Finset.prod_pos fun ℓ hℓ =>
          (hL_props ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1 hℓ)).1.pos
        have hdv : (∏ ℓ ∈ w, ℓ) ∣ (∏ ℓ ∈ u, ℓ) * (∏ ℓ ∈ v, ℓ) := by
          have h1 : (∏ ℓ ∈ w, ℓ) ∣ (∏ ℓ ∈ u ∪ v, ℓ) := Finset.prod_dvd_prod_of_subset w (u ∪ v) id hw
          have h2 : (∏ ℓ ∈ u ∪ v, ℓ) ∣ (∏ ℓ ∈ u, ℓ) * (∏ ℓ ∈ v, ℓ) := by
            rw [← Finset.prod_union_inter (s₁ := u) (s₂ := v)]
            exact dvd_mul_right _ _
          exact h1.trans h2
        have hle_nat : (∏ ℓ ∈ w, ℓ) ≤ (∏ ℓ ∈ u, ℓ) * (∏ ℓ ∈ v, ℓ) :=
          Nat.le_of_dvd (Nat.mul_pos hpos_u hpos_v) hdv
        calc ((∏ ℓ ∈ w, ℓ : ℕ) : ℝ)
            ≤ ((∏ ℓ ∈ u, ℓ : ℕ) : ℝ) * ((∏ ℓ ∈ v, ℓ : ℕ) : ℝ) := by exact_mod_cast hle_nat
          _ ≤ R * R := mul_le_mul (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
              (Nat.cast_nonneg _) (by positivity)
          _ = R ^ 2 := (pow_two R).symm
      have hM_le_x10 : ((D * ∏ ℓ ∈ w ∪ S_t, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
        have hprod_un : ((∏ ℓ ∈ w ∪ S_t, ℓ : ℕ) : ℝ) ≤ ((∏ ℓ ∈ w, ℓ : ℕ) : ℝ) * ((∏ ℓ ∈ S_t, ℓ : ℕ) : ℝ) := by
          have hpos1 : 0 < ∏ ℓ ∈ w, ℓ := Finset.prod_pos fun ℓ hℓ => (hL_props ℓ (hw_sub hℓ)).1.pos
          have hpos2 : 0 < ∏ ℓ ∈ S_t, ℓ := Finset.prod_pos fun ℓ hℓ => (hL_props ℓ (hSt_sub hℓ)).1.pos
          have hdv : (∏ ℓ ∈ w ∪ S_t, ℓ) ∣ (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) := by
            rw [← Finset.prod_union_inter (s₁ := w) (s₂ := S_t)]; exact dvd_mul_right _ _
          exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hpos1 hpos2) hdv
        calc ((D * ∏ ℓ ∈ w ∪ S_t, ℓ : ℕ) : ℝ)
            = (D : ℝ) * ((∏ ℓ ∈ w ∪ S_t, ℓ : ℕ) : ℝ) := Nat.cast_mul _ _
          _ ≤ x ^ (7 / 100 : ℝ) * (R ^ 2 * x ^ (β * (deg : ℝ))) :=
              mul_le_mul hD_le_x7
                (hprod_un.trans (mul_le_mul hw_prod hSt_prod (Nat.cast_nonneg _) (by positivity)))
                (Nat.cast_nonneg _) (by positivity)
          _ ≤ x ^ (7 / 100 : ℝ) * (x ^ (1 / 50 : ℝ) * x ^ (1 / 1000 : ℝ)) := by
              have hR2 : R ^ 2 = x ^ (1 / 50 : ℝ) := by
                dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
              rw [hR2]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hdeg_bd) (by positivity)) (by positivity)
          _ = x ^ (91 / 1000 : ℝ) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; norm_num
          _ ≤ x ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num)
      have hmom_sub : sieveMoment L_set (fun h => μ_t h - m_t h) w =
          sieveMoment L_set μ_t w - sieveMoment L_set m_t w := by
        unfold sieveMoment; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      rw [hmom_sub]
      have hcrt := crt_residue_tuple_moment win hxpos hCap_pos.le hg hD haD L_set S_t w isQ_of
        hL_crt hSt_sub hSt_gt hw_sub (fun M b hM hMeq hbM => by
          have hM2 : 2 ≤ M := by
            have h30 : 30 ≤ D := Nat.le_of_dvd hD h30D
            have hp1 : 1 ≤ ∏ ℓ ∈ w ∪ S_t, ℓ := Finset.prod_pos fun ℓ hℓ =>
              (hL_props ℓ (Finset.union_subset hw_sub hSt_sub hℓ)).1.pos
            rw [hMeq]; nlinarith
          exact hap M b hM2 (hMeq ▸ hM_le_x10) hbM)
      refine hcrt.trans ?_
      have h2pow : (2 : ℝ) ^ S_t.card ≤ (2 : ℝ) ^ deg := pow_le_pow_right₀ (by norm_num) hSt_card
      have hM_prod : ((D * (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) : ℕ) : ℝ) ≤
          (D : ℝ) * R ^ 2 * x ^ (β * (deg : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hw_prod (Nat.cast_nonneg D)) hSt_prod
          (Nat.cast_nonneg _) (by positivity)
      dsimp only [δ_crt]
      calc (2 : ℝ) ^ S_t.card * Cap * x ^ (2 / 3 : ℝ) * ((D * (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) : ℕ) : ℝ)
          = ((2 : ℝ) ^ S_t.card * (Cap * x ^ (2 / 3 : ℝ))) *
              ((D * (∏ ℓ ∈ w, ℓ) * (∏ ℓ ∈ S_t, ℓ) : ℕ) : ℝ) := by ring
        _ ≤ ((2 : ℝ) ^ deg * (Cap * x ^ (2 / 3 : ℝ))) * ((D : ℝ) * R ^ 2 * x ^ (β * (deg : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2pow (by positivity)) hM_prod (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 2 * x ^ (β * (deg : ℝ)) := by ring
    have hsq_err := sieve_square_error (s := L_set) (g := gProb) (δ := δ_crt)
      (fun h => μ_t h - m_t h) K_fam
      (fun J hJ ℓ hℓ =>
        let h := hL_props ℓ (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hℓ)
        ⟨h.2.2.1, h.2.2.2.trans (by norm_num)⟩)
      hm_err
    have hre : (∑ h ∈ L_set.powerset, μ_t h * (P h) ^ 2) - (∑ h ∈ L_set.powerset, m_t h * (P h) ^ 2) =
        (∑ h ∈ L_set.powerset, (μ_t h - m_t h) * (∑ J ∈ K_fam, sieveTerm gProb J h) ^ 2) / G ^ 2 := by
      dsimp only [P, selbergP, K_fam, G]
      simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div, ← sub_div, sub_mul, Finset.sum_sub_distrib]
    rw [hre, abs_div, abs_of_pos (sq_pos_of_pos hG_pos)]
    have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG_ge1
    calc |∑ h ∈ L_set.powerset, _| / G ^ 2
        ≤ |∑ h ∈ L_set.powerset, _| := div_le_self (abs_nonneg _) hG2
      _ ≤ δ_crt * (∑ J ∈ K_fam, (3 : ℝ) ^ J.card) ^ 2 := hsq_err
      _ ≤ δ_crt * (R ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum3 2) (by positivity)
      _ = (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 6 * x ^ (β * (deg : ℝ)) := by
          dsimp only [δ_crt]; ring
  -- Sum |Actual - Model| over r, t!
  have hcard_Tr : ∀ r ∈ MultiIdx m deg,
      ((Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i))).card : ℝ) ≤ x ^ (β * (deg : ℝ)) := by
    intro r hr
    have hr_sum : (∑ i : Fin m, r i) ≤ deg := (Finset.mem_filter.mp hr).2
    have hI_card : ∀ i : Fin m, ((I i).card : ℝ) ≤ x ^ β := by
      intro i
      have hsub : I i ⊆ Finset.Icc 1 ⌊x ^ β⌋₊ := by
        intro ℓ hℓ
        have hℓ' := (mem_intervalPrimes_iff hxpos).mp hℓ
        exact Finset.mem_Icc.mpr ⟨hℓ'.1.pos, Nat.le_floor
          (hℓ'.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).2.2))⟩
      have hnat : (I i).card ≤ ⌊x ^ β⌋₊ := (Finset.card_le_card hsub).trans (by simp)
      exact (by exact_mod_cast hnat : ((I i).card : ℝ) ≤ (⌊x ^ β⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h1 : (Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i))).card ≤
        ∏ i : Fin m, (I i).card ^ (r i) := by
      rw [Fintype.card_piFinset]
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => ?_
      calc (injTuples (I i) (r i)).card
          ≤ (Fintype.piFinset (fun _ : Fin (r i) => I i)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = (I i).card ^ (r i) := by simp [Fintype.card_piFinset]
    calc ((Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i))).card : ℝ)
        ≤ ∏ i : Fin m, ((I i).card : ℝ) ^ (r i) := by exact_mod_cast h1
      _ ≤ ∏ i : Fin m, (x ^ β) ^ (r i) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hI_card i) _
      _ = (x ^ β) ^ (∑ i : Fin m, r i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (x ^ β) ^ deg := pow_le_pow_right₀ (Real.one_le_rpow (by linarith only [hx100]) (by linarith only [hα0, hαβ])) hr_sum
      _ = x ^ (β * (deg : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
  set B_err : ℝ := (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 6 * x ^ (β * (deg : ℝ))
  have hB_nn : 0 ≤ B_err := by dsimp only [B_err, R]; positivity
  have hxb_nn : 0 ≤ x ^ (β * (deg : ℝ)) := Real.rpow_nonneg hxpos.le _
  have hdiff_le : |(∑ u ∈ N, if u ≡ a [MOD D] then
          smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
            evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
        else 0) -
      (1 / (D.totient : ℝ)) *
        (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0)| ≤
      coeffNorm * (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 6 * x ^ (2 * (β * (deg : ℝ))) := by
    rw [hact_exp, hmod_exp, ← Finset.sum_sub_distrib]
    have hstep1 : |∑ r ∈ MultiIdx m deg,
        (coeff r * ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            ∑ h ∈ L_set.powerset,
              (∑ u ∈ N, if u ≡ a [MOD D] ∧ hitSet u = h ∧
                  (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                    primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
                then smoothWeight win α x g u else 0) * (P h) ^ 2 -
          coeff r * ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
            ∑ h ∈ L_set.powerset,
              ((∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                  eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ)) *
                ∑ u ∈ N, if Nat.Coprime u D then
                  smoothWeight win α x g u *
                    sieveMass L_set (fun ℓ =>
                      if ℓ ∈ L_set.filter (· ∣ u) ∪
                          Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                      then 0 else gProb ℓ) h
                else 0) * (P h) ^ 2)| ≤
        ∑ r ∈ MultiIdx m deg, |coeff r| * (x ^ (β * (deg : ℝ)) * B_err) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_t : (∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
          |(∑ h ∈ L_set.powerset,
              (∑ u ∈ N, if u ≡ a [MOD D] ∧ hitSet u = h ∧
                  (∀ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                    primeDivEvent (isQ_of ℓ) ℓ (g * u + 1))
                then smoothWeight win α x g u else 0) * (P h) ^ 2) -
            (∑ h ∈ L_set.powerset,
              ((∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)),
                  eventProb (isQ_of ℓ) ℓ) * (1 / (D.totient : ℝ)) *
                ∑ u ∈ N, if Nat.Coprime u D then
                  smoothWeight win α x g u *
                    sieveMass L_set (fun ℓ =>
                      if ℓ ∈ L_set.filter (· ∣ u) ∪
                          Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
                      then 0 else gProb ℓ) h
                else 0) * (P h) ^ 2)|) ≤
          ∑ _t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)), B_err :=
        Finset.sum_le_sum fun t ht => herr_rt r hr t ht
      refine hsum_t.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard_Tr r hr) hB_nn
    refine hstep1.trans ?_
    rw [← Finset.sum_mul]
    have hcn : (∑ r ∈ MultiIdx m deg, |coeff r|) ≤ coeffNorm := by
      have hdef : coeffNorm = 1 + ∑ r ∈ MultiIdx m deg, |coeff r| := rfl
      linarith only [hdef]
    have hstep2 : (∑ r ∈ MultiIdx m deg, |coeff r|) * (x ^ (β * (deg : ℝ)) * B_err) ≤
        coeffNorm * (x ^ (β * (deg : ℝ)) * B_err) :=
      mul_le_mul_of_nonneg_right hcn (mul_nonneg hxb_nn hB_nn)
    refine hstep2.trans_eq ?_
    have h2b : x ^ (β * (deg : ℝ)) * x ^ (β * (deg : ℝ)) = x ^ (2 * (β * (deg : ℝ))) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    calc coeffNorm * (x ^ (β * (deg : ℝ)) * B_err)
        = coeffNorm * (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) * R ^ 6 *
            (x ^ (β * (deg : ℝ)) * x ^ (β * (deg : ℝ))) := by dsimp only [B_err]; ring
      _ = _ := by rw [h2b]
  linarith only [(abs_le.mp hdiff_le).2]

/-- **Lemma 3.4 (eq. (3.9))**: Selberg upper bound for nonnegative polynomial observables
`F(B(p))` of prime-divisor counts in disjoint intervals `(x^{a_i}, x^{b_i}]` with
`α < a_i < b_i ≤ β ≤ 10⁻⁴` and `β · deg ≤ 10⁻³`. -/
theorem lem_sieve_upper_bound
    (hSmooth : HasSmoothMass) (hPM : HasPNTAndMertens)
    (win : SmoothWindow) {α R₁ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR₁ : 0 < R₁)
    (hαβ : α < β) (hβ : β ≤ 1 / 10000)
    {m deg : ℕ} (aExp bExp : Fin m → ℝ) (isQuad : Fin m → Bool)
    (hintervals : ∀ i : Fin m, α < aExp i ∧ aExp i < bExp i ∧ bExp i ≤ β)
    (hdisj : ∀ i j : Fin m, i ≠ j → bExp i ≤ aExp j ∨ bExp j ≤ aExp i)
    (hdeg_bd : β * (deg : ℝ) ≤ 1 / 1000)
    (coeff : (Fin m → ℕ) → ℝ)
    (hF_nonneg : ∀ v : Fin m → ℕ, 0 ≤ evalFalling coeff deg v) :
    let hα := dickmanConst hSmooth hα0 hα1 win hR₁
    0 < hα ∧
      (∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 100 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x → ∀ g D a : ℕ, 0 < g → 0 < D → 30 ∣ D →
          g.primeFactors ⊆ D.primeFactors →
          ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ → Nat.Coprime a D →
          (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
            if u ≡ a [MOD D] ∧ (g * u + 1).Prime then
              smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) *
                evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
            else 0) ≤
          (4000 * poissonExpect coeff deg aExp bExp + ε) *
            (hα * x / ((g : ℝ) * (D.totient : ℝ)))) := by
  dsimp only
  set hα : ℝ := dickmanConst hSmooth hα0 hα1 win hR₁
  obtain ⟨hhα, hcost_all⟩ := divisor_cost_sum_bound α hα0 hα1 win R₁ hR₁ hSmooth
  obtain ⟨Cap, hCap_pos, x_ap, hx_ap, hap_bd⟩ :=
    smooth_ap_equidistribution α hα0 hα1 win R₁ hR₁ hSmooth
  obtain ⟨x_sel, hx_sel, hsel_bd⟩ := selberg_family_bounds hPM
  refine ⟨hhα, fun ε_in hε_in => ?_⟩
  set ε : ℝ := min ε_in 1
  have hε : 0 < ε := lt_min hε_in one_pos
  have hε_le : ε ≤ ε_in := min_le_left _ _
  let E_Z : ℝ := poissonExpect coeff deg aExp bExp
  let EZ_bd : ℝ := |E_Z| + 1
  have hEZ_bd_pos : 0 < EZ_bd := by dsimp only [EZ_bd]; positivity
  let δ₁ : ℝ := min 1 (ε / 16000)
  let δ₂ : ℝ := min 1 (ε / (16000 * EZ_bd))
  let δ_log : ℝ := min 1 (ε / (16000 * (EZ_bd + 1)))
  have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₂ : 0 < δ₂ := lt_min one_pos (by positivity)
  have hδ_log : 0 < δ_log := lt_min one_pos (by positivity)
  obtain ⟨x_mod, hx_mod, hmod_bd⟩ :=
    model_moment_approx (deg := deg) hPM hα0 hαβ hβ aExp bExp isQuad hintervals hdisj coeff δ₁ hδ₁
  obtain ⟨x_cost, hx_cost, hcost_bd⟩ := hcost_all δ₂ hδ₂
  let coeffNorm : ℝ := 1 + ∑ r ∈ MultiIdx m deg, |coeff r|
  have hcoeff_ge1 : 1 ≤ coeffNorm := by
    have : (0 : ℝ) ≤ ∑ r ∈ MultiIdx m deg, |coeff r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [coeffNorm]; linarith
  let K_α : ℝ := (R₁ / (α / 2)) ^ R₁ + 1
  let K_mod : ℝ := (R₁ / (1 / 20 : ℝ)) ^ R₁ + 1
  let C_err : ℝ := 2 * coeffNorm * (2 : ℝ) ^ deg * Cap * ((2 * R₁ + 1) / (1 / 8 : ℝ)) ^ (2 * R₁ + 1)
  let K_err : ℝ := 4 * C_err / (ε * hα) + 1
  let x₀ : ℝ := max (max (max x_ap x_sel) (max x_mod x_cost))
    (max (max (K_α ^ (2 / α)) (K_mod ^ (50 : ℝ)))
      (max (1 / δ_log + 100) (K_err ^ (8 : ℝ))))
  have hx₀_100 : 100 ≤ x₀ :=
    le_trans (le_trans (le_trans hx_sel (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)
  refine ⟨x₀, hx₀_100, fun x hx g D a hg hD h30D hgD hgD_bd haD => ?_⟩
  have hx_ap' : x_ap ≤ x := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)).trans hx
  have hx_sel' : x_sel ≤ x := (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)).trans hx
  have hx_mod' : x_mod ≤ x := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hx
  have hx_cost' : x_cost ≤ x := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hx
  have hx_α' : K_α ^ (2 / α) ≤ x := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)).trans hx
  have hx_m' : K_mod ^ (50 : ℝ) ≤ x := (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans hx
  have hx_log' : 1 / δ_log + 100 ≤ x := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hx
  have hx_err' : K_err ^ (8 : ℝ) ≤ x := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hx
  have hx100 : 100 ≤ x := hx₀_100.trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx100]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogR1_le_xa : (Real.log x) ^ R₁ ≤ x ^ α := by
    have h1 := log_rpow_le_rpow (by linarith only [hx100] : (1 : ℝ) ≤ x) hR₁ (by linarith only [hα0] : 0 < α / 2)
    have hK_le : K_α ≤ x ^ (α / 2) := by
      have hKpos : 0 < K_α := by dsimp only [K_α]; positivity
      calc K_α = (K_α ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul hKpos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one]
        _ ≤ x ^ (α / 2) := Real.rpow_le_rpow (by positivity) hx_α' (by linarith only [hα0])
    calc (Real.log x) ^ R₁ ≤ (R₁ / (α / 2)) ^ R₁ * x ^ (α / 2) := h1
      _ ≤ x ^ (α / 2) * x ^ (α / 2) :=
          mul_le_mul_of_nonneg_right ((by dsimp only [K_α]; linarith only [] : _ ≤ K_α).trans hK_le) (by positivity)
      _ = x ^ α := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hD_le_xa : ∀ ℓ ∈ D.primeFactors, (ℓ : ℝ) ≤ x ^ α := by
    intro ℓ hℓ
    have h1 : (ℓ : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_dvd hD (Nat.dvd_of_mem_primeFactors hℓ)
    have h2 : (D : ℝ) ≤ ((g * D : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left D hg
    exact (h1.trans h2).trans (hgD_bd.trans hlogR1_le_xa)
  have hD_le_z : ∀ ℓ ∈ D.primeFactors, (ℓ : ℝ) ≤ x ^ (1 / 1000 : ℝ) := fun ℓ hℓ =>
    (hD_le_xa ℓ hℓ).trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hαβ, hβ]))
  have hD_le_x7 : (D : ℝ) ≤ x ^ (7 / 100 : ℝ) := by
    have hD_le : (D : ℝ) ≤ (Real.log x) ^ R₁ :=
      (by exact_mod_cast Nat.le_mul_of_pos_left D hg : (D : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd
    have h1 := log_rpow_le_rpow (by linarith only [hx100] : (1 : ℝ) ≤ x) hR₁ (by norm_num : (0 : ℝ) < 1 / 20)
    have hK_le : K_mod ≤ x ^ (1 / 50 : ℝ) := by
      have hKpos : 0 < K_mod := by dsimp only [K_mod]; positivity
      calc K_mod = (K_mod ^ (50 : ℝ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_mul hKpos.le]; norm_num
        _ ≤ x ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hx_m' (by norm_num)
    calc (D : ℝ) ≤ (Real.log x) ^ R₁ := hD_le
      _ ≤ (R₁ / (1 / 20 : ℝ)) ^ R₁ * x ^ (1 / 20 : ℝ) := h1
      _ ≤ x ^ (1 / 50 : ℝ) * x ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right ((by dsimp only [K_mod]; linarith only [] : _ ≤ K_mod).trans hK_le) (by positivity)
      _ = x ^ (7 / 100 : ℝ) := by rw [← Real.rpow_add hxpos]; congr 1; norm_num
  set z : ℝ := x ^ (1 / 1000 : ℝ)
  set R : ℝ := x ^ (1 / 100 : ℝ)
  set L_set := selbergPrimes x D
  set K_fam := selbergFamily x D
  set G : ℝ := sieveNormalizer K_fam gProb
  set P : Finset ℕ → ℝ := selbergP x D
  let I : Fin m → Finset ℕ := fun i => intervalPrimes x (aExp i) (bExp i)
  let pEvent : ℕ → ℝ := fun ℓ =>
    if h : ∃ i : Fin m, ℓ ∈ I i then eventProb (isQuad (Classical.choose h)) ℓ else 0
  set N : Finset ℕ := Finset.range (⌊x / g⌋₊ + 1)
  let hitSet : ℕ → Finset ℕ := fun u => L_set.filter (fun ℓ => ℓ ∣ g * u + 1)
  obtain ⟨hL_props, hempty, hdown, hG_ge1, hsum3, hG_inv⟩ := hsel_bd x hx_sel' D hD h30D hD_le_z
  have hG_pos : 0 < G := by linarith only [hG_ge1]
  have hI_sub : ∀ i : Fin m, I i ⊆ L_set := by
    intro i ℓ hℓ
    have hℓ' := (mem_intervalPrimes_iff hxpos).mp hℓ
    have hℓ_le_z : (ℓ : ℝ) ≤ z := hℓ'.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [(hintervals i).2.2, hβ]))
    have hℓ_gt_xa : x ^ α < (ℓ : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).1.le) hℓ'.2.1
    have hℓ_nd_D : ¬ ℓ ∣ D := fun hd => by
      linarith only [hD_le_xa ℓ (Nat.mem_primeFactors.mpr ⟨hℓ'.1, hd, hD.ne'⟩), hℓ_gt_xa]
    have hfl : ℓ ≤ ⌊x ^ (1 / 1000 : ℝ)⌋₊ := Nat.le_floor hℓ_le_z
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hfl), hℓ'.1⟩, hℓ_nd_D⟩
  have hI_disj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j) := fun i j hij =>
    disjoint_intervalPrimes (by linarith only [hx100]) (hdisj i j hij)
  -- Step 1: Prime sum ≤ log (x + 1) * actual P^2 F sum!
  have hP_empty : P ∅ = 1 := by
    have h1 : (∑ J ∈ K_fam, sieveTerm gProb J ∅) = G := by
      dsimp only [G, sieveNormalizer]
      refine Finset.sum_congr rfl fun J _ => by simp [sieveTerm]
    change (∑ J ∈ K_fam, sieveTerm gProb J ∅) / G = 1
    rw [h1, div_self hG_pos.ne']
  have hprime_le_sq :
      (∑ u ∈ N, if u ≡ a [MOD D] ∧ (g * u + 1).Prime then
          smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) *
            evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
        else 0) ≤
      Real.log (x + 1) *
        ∑ u ∈ N, if u ≡ a [MOD D] then
          smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
            evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hsm_nn : 0 ≤ smoothWeight win α x g u := by
      unfold smoothWeight; split_ifs; exact win.nonneg _; exact le_rfl
    have hF_nn : 0 ≤ evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1)) :=
      hF_nonneg _
    by_cases hua : u ≡ a [MOD D]
    · rw [if_pos hua]
      by_cases hp : (g * u + 1).Prime
      · rw [if_pos ⟨hua, hp⟩]
        by_cases hW0 : smoothWeight win α x g u = 0
        · simp [hW0]
        · have hsupp : 1 / 2 < (g : ℝ) * (u : ℝ) / x ∧ (g : ℝ) * (u : ℝ) / x < 1 := by
            by_contra hnot
            apply hW0
            unfold smoothWeight; split_ifs
            · exact smoothWindow_eq_zero_of_not_Ioo win hnot
            · rfl
          have hgu_lo : x / 2 < ((g * u + 1 : ℕ) : ℝ) := by
            have h1 := (lt_div_iff₀ hxpos).mp hsupp.1
            push_cast; linarith only [h1]
          have hgu_hi : ((g * u + 1 : ℕ) : ℝ) < x + 1 := by
            have h1 := (div_lt_iff₀ hxpos).mp hsupp.2
            push_cast; linarith only [h1]
          have hz_lt_half : z < x / 2 := by
            have h2_lt : (2 : ℝ) < x ^ (999 / 1000 : ℝ) := by
              have h1 : (2 : ℝ) < x ^ (1 / 2 : ℝ) := by
                calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
                  _ < x ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by linarith only [hx100]) (by norm_num)
              exact h1.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num))
            have hmul : z * x ^ (999 / 1000 : ℝ) = x := by
              dsimp only [z]; rw [← Real.rpow_add hxpos]; norm_num
            have hz_pos : 0 < z := Real.rpow_pos_of_pos hxpos _
            have hlt := mul_lt_mul_of_pos_left h2_lt hz_pos
            linarith only [hlt, hmul]
          have hhit_empty : hitSet u = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ℓ hℓ
            obtain ⟨hℓL, hℓd⟩ := Finset.mem_filter.mp hℓ
            have hℓp := (hL_props ℓ hℓL).1
            have hℓ_le_z : (ℓ : ℝ) ≤ z := by
              have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hℓL).1).1
              have : (ℓ : ℝ) ≤ (⌊x ^ (1 / 1000 : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
              exact this.trans (Nat.floor_le (by positivity))
            have hEq : ℓ = g * u + 1 := (Nat.prime_dvd_prime_iff_eq hℓp hp).mp hℓd
            have hEqR : (ℓ : ℝ) = ((g * u + 1 : ℕ) : ℝ) := by exact_mod_cast hEq
            linarith only [hℓ_le_z, hz_lt_half, hgu_lo, hEqR]
          rw [hhit_empty, hP_empty, one_pow, mul_one]
          have hlog_le : Real.log ((g * u + 1 : ℕ) : ℝ) ≤ Real.log (x + 1) :=
            Real.log_le_log (by positivity) hgu_hi.le
          have h1 := mul_le_mul_of_nonneg_left hlog_le hsm_nn
          have h2 := mul_le_mul_of_nonneg_right h1 hF_nn
          linarith only [h2]
      · rw [if_neg (fun h => hp h.2)]
        have hlog_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith only [hx100])
        exact mul_nonneg hlog_nn (mul_nonneg (mul_nonneg hsm_nn (sq_nonneg _)) hF_nn)
    · rw [if_neg hua, if_neg (fun h => hua h.1), mul_zero]
  -- Step 2: Apply sieve_actual_vs_model_bound!
  set E_model : ℝ :=
    ∑ r ∈ MultiIdx m deg, coeff r *
      ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
        (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
          ∑ h ∈ L_set.powerset,
            sieveMass L_set (fun ℓ =>
              if ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
              then 0 else gProb ℓ) h * (P h) ^ 2
  let M_u : ℕ → ℝ := fun u =>
    ∑ r ∈ MultiIdx m deg, coeff r *
      ∑ t ∈ Fintype.piFinset (fun i : Fin m => injTuples (I i) (r i)),
        (∏ ℓ ∈ Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i)), pEvent ℓ) *
          ∑ h ∈ L_set.powerset,
            sieveMass L_set (fun ℓ =>
              if ℓ ∈ L_set.filter (· ∣ u) ∪
                  Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (t i))
              then 0 else gProb ℓ) h * (P h) ^ 2
  set Err_sq : ℝ := coeffNorm * (2 : ℝ) ^ deg * Cap * x ^ (2 / 3 : ℝ) * (D : ℝ) *
      R ^ 6 * x ^ (2 * (β * (deg : ℝ)))
  have hsq_vs_model :
      (∑ u ∈ N, if u ≡ a [MOD D] then
          smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
            evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
        else 0) ≤
      (1 / (D.totient : ℝ)) *
        (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0) + Err_sq :=
    sieve_actual_vs_model_bound win hα0 hαβ hx100 hCap_pos hg hD h30D hgD haD
      aExp bExp isQuad hintervals hdisj hdeg_bd coeff hD_le_x7 hL_props hG_ge1 hsum3 hI_sub
      (fun M b hM2 hM10 hbM =>
        hap_bd x hx_ap' g M b hg hM2
          ((by exact_mod_cast Nat.le_mul_of_pos_right g hD : (g : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd)
          hM10 hbM)
  -- Step 3: Recombine M_u u ≤ divisorCost D u * E_model and apply divisor_cost_sum_bound!
  have ⟨hE_nn, hMu_le⟩ := sieve_recombined_upper h30D L_set I hI_sub
    (fun i ℓ hℓ => lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (hintervals i).1.le)
      ((mem_intervalPrimes_iff hxpos).mp hℓ).2.1)
    hI_disj (fun ℓ hℓ => ⟨(hL_props ℓ hℓ).1, (hL_props ℓ hℓ).2.1⟩) pEvent
    (fun ℓ hℓ => by
      dsimp only [pEvent]; split_ifs
      · have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hL_props ℓ hℓ).2.1
        unfold eventProb; exact div_nonneg (Nat.cast_nonneg _) (by linarith only [h7])
      · exact le_rfl)
    (fun ℓ hℓ => by
      dsimp only [pEvent]; split_ifs with h
      · have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hL_props ℓ hℓ).2.1
        unfold eventProb
        have hnum : (eventRootCount (isQuad (Classical.choose h)) ℓ : ℝ) ≤ 2 := by
          unfold eventRootCount; cases isQuad (Classical.choose h) <;> split_ifs <;> norm_num
        exact div_le_div_of_nonneg_right hnum (by linarith only [h7])
      · have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hL_props ℓ hℓ).2.1
        exact div_nonneg (by norm_num) (by linarith only [h7]))
    coeff hF_nonneg P
  have hmodel_to_cost :
      (1 / (D.totient : ℝ)) *
        (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0) ≤
      E_model * ((1 / (D.totient : ℝ)) *
        ∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0) := by
    have hsum_le : (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * M_u u else 0) ≤
        (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0) * E_model := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases huD : Nat.Coprime u D
      · rw [if_pos huD, if_pos huD]
        by_cases hsm : isSmooth (x ^ α) u
        · have hW_nn : 0 ≤ smoothWeight win α x g u := by
            unfold smoothWeight; rw [if_pos hsm]; exact win.nonneg _
          calc smoothWeight win α x g u * M_u u
              ≤ smoothWeight win α x g u * (divisorCost D u * E_model) :=
                mul_le_mul_of_nonneg_left (hMu_le u hsm huD) hW_nn
            _ = (smoothWeight win α x g u * divisorCost D u) * E_model := by ring
        · have h0 : smoothWeight win α x g u = 0 := by simp [smoothWeight, hsm]
          simp [h0]
      · simp [huD]
    have hφ_inv_nn : (0 : ℝ) ≤ 1 / (D.totient : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hsum_le hφ_inv_nn
    linarith only [h1]
  -- Step 4: Bound log (x + 1) * Err_sq ≤ (ε / 4) * V
  set V : ℝ := hα * x / ((g : ℝ) * (D.totient : ℝ))
  have hφ_pos : (0 : ℝ) < (D.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hV_pos : 0 < V := div_pos (mul_pos hhα hxpos) (mul_pos hg_pos hφ_pos)
  have hcoeff_pos : 0 < coeffNorm := by linarith only [hcoeff_ge1]
  have hErr_nn : 0 ≤ Err_sq := by
    have hR6_nn : 0 ≤ R ^ 6 := pow_nonneg (Real.rpow_nonneg hxpos.le _) 6
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcoeff_pos.le
      (pow_nonneg (by norm_num) deg)) hCap_pos.le) (Real.rpow_nonneg hxpos.le _)) (Nat.cast_nonneg D)) hR6_nn)
      (Real.rpow_nonneg hxpos.le _)
  have herr_small : Real.log (x + 1) * Err_sq ≤ (ε / 4) * V := by
    have hlogx1 : Real.log (x + 1) ≤ 2 * Real.log x := by
      have h1 : Real.log (x + 1) - Real.log x ≤ 1 / x := by
        rw [← Real.log_div (by linarith only [hxpos]) hxpos.ne']
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hxpos] : 0 < x + 1) hxpos)
        have h3 : (x + 1) / x - 1 = 1 / x := by field_simp [hxpos.ne']; ring
        linarith only [h2, h3]
      have h2 : 1 / x ≤ Real.log x := by
        have hle1 : 1 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith only [hx100])
        linarith only [hle1, hlogx_ge1]
      linarith only [h1, h2]
    have hR6 : R ^ 6 = x ^ (6 / 100 : ℝ) := by
      dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    have h2bd : x ^ (2 * (β * (deg : ℝ))) ≤ x ^ (2 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hdeg_bd])
    have hpow_x : x ^ (2 / 3 : ℝ) * R ^ 6 * x ^ (2 * (β * (deg : ℝ))) ≤ x ^ (3 / 4 : ℝ) := by
      rw [hR6]
      calc x ^ (2 / 3 : ℝ) * x ^ (6 / 100 : ℝ) * x ^ (2 * (β * (deg : ℝ)))
          ≤ x ^ (2 / 3 : ℝ) * x ^ (6 / 100 : ℝ) * x ^ (2 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left h2bd (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hxpos.le _))
        _ = x ^ (2 / 3 + 6 / 100 + 2 / 1000 : ℝ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        _ ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num)
    have hgφ_le : (g : ℝ) * (D.totient : ℝ) ≤ (Real.log x) ^ R₁ := by
      have h1 : (g : ℝ) * (D.totient : ℝ) ≤ ((g * D : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left g (Nat.totient_le D)
      exact h1.trans hgD_bd
    have hD_le : (D : ℝ) ≤ (Real.log x) ^ R₁ :=
      (by exact_mod_cast Nat.le_mul_of_pos_left D hg : (D : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd
    have hlogs_le : (Real.log x) * (D : ℝ) * ((g : ℝ) * (D.totient : ℝ)) ≤
        ((2 * R₁ + 1) / (1 / 8 : ℝ)) ^ (2 * R₁ + 1) * x ^ (1 / 8 : ℝ) := by
      have h1 : (Real.log x) * (D : ℝ) * ((g : ℝ) * (D.totient : ℝ)) ≤ (Real.log x) ^ (2 * R₁ + 1) := by
        have hprod : (Real.log x) * (Real.log x) ^ R₁ * (Real.log x) ^ R₁ = (Real.log x) ^ (2 * R₁ + 1) := by
          rw [mul_assoc, ← Real.rpow_add hlogx_pos, ← Real.rpow_one_add' hlogx_pos.le (by linarith only [hR₁])]
          congr 1; ring
        rw [← hprod]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hD_le hlogx_pos.le) hgφ_le
          (mul_nonneg hg_pos.le hφ_pos.le) (mul_nonneg hlogx_pos.le (Real.rpow_nonneg hlogx_pos.le _))
      exact h1.trans (log_rpow_le_rpow (by linarith only [hx100] : (1 : ℝ) ≤ x) (by linarith only [hR₁]) (by norm_num))
    have hCerr_pos : 0 < C_err := by
      have hbase_pos : 0 < (2 * R₁ + 1) / (1 / 8 : ℝ) := div_pos (by linarith only [hR₁]) (by norm_num)
      exact mul_pos (mul_pos (mul_pos (mul_pos two_pos hcoeff_pos) (pow_pos two_pos deg)) hCap_pos)
        (Real.rpow_pos_of_pos hbase_pos _)
    have hKpos : 0 < K_err := by
      have h1 : 0 < 4 * C_err / (ε * hα) := div_pos (mul_pos (by norm_num) hCerr_pos) (mul_pos hε hhα)
      have hdef : K_err = 4 * C_err / (ε * hα) + 1 := rfl
      linarith only [h1, hdef]
    have hK_le : K_err ≤ x ^ (1 / 8 : ℝ) := by
      calc K_err = (K_err ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul hKpos.le]; norm_num
        _ ≤ x ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le _) hx_err' (by norm_num)
    have hgφ_pos : 0 < (g : ℝ) * (D.totient : ℝ) := mul_pos hg_pos hφ_pos
    rw [show (ε / 4) * V = ((ε / 4) * hα * x) / ((g : ℝ) * (D.totient : ℝ)) by dsimp only [V]; ring,
      le_div_iff₀ hgφ_pos]
    have hpref_nn : 0 ≤ 2 * coeffNorm * (2 : ℝ) ^ deg * Cap :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcoeff_pos.le) (pow_nonneg zero_le_two deg)) hCap_pos.le
    have hlogD_nn : 0 ≤ (Real.log x) * (D : ℝ) * ((g : ℝ) * (D.totient : ℝ)) :=
      mul_nonneg (mul_nonneg hlogx_pos.le (Nat.cast_nonneg D)) hgφ_pos.le
    have hpow_nn : 0 ≤ x ^ (2 / 3 : ℝ) * R ^ 6 * x ^ (2 * (β * (deg : ℝ))) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hxpos.le _) (pow_nonneg (Real.rpow_nonneg hxpos.le _) 6))
        (Real.rpow_nonneg hxpos.le _)
    calc Real.log (x + 1) * Err_sq * ((g : ℝ) * (D.totient : ℝ))
        ≤ (2 * Real.log x) * Err_sq * ((g : ℝ) * (D.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogx1 hErr_nn) hgφ_pos.le
      _ = (2 * coeffNorm * (2 : ℝ) ^ deg * Cap) *
            ((Real.log x) * (D : ℝ) * ((g : ℝ) * (D.totient : ℝ))) *
            (x ^ (2 / 3 : ℝ) * R ^ 6 * x ^ (2 * (β * (deg : ℝ)))) := by
          dsimp only [Err_sq]; ring
      _ ≤ (2 * coeffNorm * (2 : ℝ) ^ deg * Cap) *
            (((2 * R₁ + 1) / (1 / 8 : ℝ)) ^ (2 * R₁ + 1) * x ^ (1 / 8 : ℝ)) *
            x ^ (3 / 4 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogs_le hpref_nn) hpow_x hpow_nn
            (mul_nonneg hpref_nn (hlogD_nn.trans hlogs_le))
      _ = C_err * (x ^ (1 / 8 : ℝ) * x ^ (3 / 4 : ℝ)) := by dsimp only [C_err]; ring
      _ = C_err * x ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hxpos]; congr 1; norm_num
      _ ≤ ((ε / 4) * hα * K_err) * x ^ (7 / 8 : ℝ) := by
          have hC_le : C_err ≤ (ε / 4) * hα * K_err := by
            have hdef : K_err = 4 * C_err / (ε * hα) + 1 := rfl
            have h1 : 4 * C_err / (ε * hα) ≤ K_err := by linarith only [hdef]
            have h2 := (div_le_iff₀ (mul_pos hε hhα)).mp h1
            linarith only [h2]
          exact mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hxpos.le _)
      _ ≤ ((ε / 4) * hα * x ^ (1 / 8 : ℝ)) * x ^ (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le
            (mul_nonneg (div_nonneg hε.le (by norm_num)) hhα.le)) (Real.rpow_nonneg hxpos.le _)
      _ = (ε / 4) * hα * (x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ)) := by ring
      _ = (ε / 4) * hα * x := by rw [← Real.rpow_add hxpos]; norm_num
  -- Step 5: Assemble the main term using selberg_family_bounds, model_moment_approx, divisor_cost_sum_bound!
  have hlogx1_ratio : Real.log (x + 1) ≤ (1 + δ_log) * Real.log x := by
    have h1 : Real.log (x + 1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by linarith only [hxpos]) hxpos.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hxpos] : 0 < x + 1) hxpos)
      have h3 : (x + 1) / x - 1 = 1 / x := by field_simp [hxpos.ne']; ring
      linarith only [h2, h3]
    have h2 : 1 / x ≤ δ_log := by
      rw [div_le_iff₀ hxpos]
      have h3 : 1 / δ_log ≤ x := by linarith only [hx_log']
      have h4 := (div_le_iff₀ hδ_log).mp h3
      linarith only [h4]
    nlinarith only [h1, h2, hlogx_ge1, hδ_log]
  have hmodel_hi : G * E_model ≤ E_Z + δ₁ := by
    have hmb := (abs_le.mp (hmod_bd x hx_mod' D hD h30D hD_le_xa)).2
    change G * E_model - E_Z ≤ δ₁ at hmb
    linarith only [hmb]
  have hcost_hi := hcost_bd x hx_cost' g D hg hD h30D hgD_bd
  set S_cost : ℝ := (1 / (D.totient : ℝ)) *
    ∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0
  have hS_cost_nn : 0 ≤ S_cost := by
    dsimp only [S_cost]
    refine mul_nonneg (div_nonneg zero_le_one hφ_pos.le) (Finset.sum_nonneg fun u _ => ?_)
    split_ifs
    · have hW_nn : 0 ≤ smoothWeight win α x g u := by
        unfold smoothWeight; split_ifs; exact win.nonneg _; exact le_rfl
      have hC_nn : 0 ≤ divisorCost D u := Finset.prod_nonneg fun ℓ hℓ => by
        have hℓu := (Finset.mem_filter.mp hℓ).1
        have hndD := (Finset.mem_filter.mp hℓ).2
        have hℓp := Nat.prime_of_mem_primeFactors hℓu
        have h5 : 5 ≤ ℓ := by
          have h2 : 2 ≠ ℓ := fun h => hndD (h ▸ (by omega : 2 ∣ 30).trans h30D)
          have h3 : 3 ≠ ℓ := fun h => hndD (h ▸ (by omega : 3 ∣ 30).trans h30D)
          have h4 : ℓ ≠ 4 := fun h => by subst h; exact absurd hℓp (by decide)
          have := hℓp.two_le; omega
        have h5R : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5
        have hlt : (1 : ℝ) / ((ℓ : ℝ) - 1) < 1 := (div_lt_one (by linarith only [h5R])).mpr (by linarith only [h5R])
        exact inv_nonneg.mpr (by linarith only [hlt])
      exact mul_nonneg hW_nn hC_nn
    · exact le_rfl
  have hS_cost_le : S_cost ≤ (2 + δ₂) * V * ((D.totient : ℝ) / (D : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hcost_hi (div_nonneg zero_le_one hφ_pos.le)
    have hre : (1 / (D.totient : ℝ)) * ((2 + δ₂) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) =
        (2 + δ₂) * V * ((D.totient : ℝ) / (D : ℝ)) := by
      dsimp only [V]; ring
    change S_cost ≤ (1 / (D.totient : ℝ)) * ((2 + δ₂) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) at h1
    rwa [hre] at h1
  have hlogz : Real.log z = (1 / 1000 : ℝ) * Real.log x := Real.log_rpow hxpos _
  have hE_model_le : E_model ≤ (2000 / Real.log x) * ((D : ℝ) / (D.totient : ℝ)) * (E_Z + δ₁) := by
    have h1 : E_model = (1 / G) * (G * E_model) := by field_simp [hG_pos.ne']
    have h2 : 1 / G ≤ (2000 / Real.log x) * ((D : ℝ) / (D.totient : ℝ)) := by
      change 1 / G ≤ 2 * (D : ℝ) / ((D.totient : ℝ) * Real.log z) at hG_inv
      rw [hlogz] at hG_inv
      have hre : 2 * (D : ℝ) / ((D.totient : ℝ) * ((1 / 1000 : ℝ) * Real.log x)) =
          (2000 / Real.log x) * ((D : ℝ) / (D.totient : ℝ)) := by ring
      linarith only [hG_inv, hre]
    rw [h1]
    exact mul_le_mul h2 hmodel_hi (mul_nonneg hG_pos.le hE_nn)
      (mul_nonneg (div_nonneg (by norm_num) hlogx_pos.le) (div_nonneg (Nat.cast_nonneg D) hφ_pos.le))
  have hmain_prod : Real.log (x + 1) * (E_model * S_cost) ≤ (4000 * E_Z + 3 * ε / 4) * V := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hDφ_cancel : ((D : ℝ) / (D.totient : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) = 1 := by
      field_simp [hD_pos.ne', hφ_pos.ne']
    have hEZ_nn : 0 ≤ E_Z + δ₁ := (mul_nonneg hG_pos.le hE_nn).trans hmodel_hi
    have h1 : E_model * S_cost ≤
        ((2000 / Real.log x) * ((D : ℝ) / (D.totient : ℝ)) * (E_Z + δ₁)) *
          ((2 + δ₂) * V * ((D.totient : ℝ) / (D : ℝ))) :=
      mul_le_mul hE_model_le hS_cost_le hS_cost_nn
        (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hlogx_pos.le) (div_nonneg hD_pos.le hφ_pos.le)) hEZ_nn)
    have h1' : E_model * S_cost ≤ (2000 / Real.log x) * (E_Z + δ₁) * (2 + δ₂) * V := by
      have hre : ((2000 / Real.log x) * ((D : ℝ) / (D.totient : ℝ)) * (E_Z + δ₁)) *
            ((2 + δ₂) * V * ((D.totient : ℝ) / (D : ℝ))) =
          (2000 / Real.log x) * (E_Z + δ₁) * (2 + δ₂) * V *
            (((D : ℝ) / (D.totient : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) := by ring
      rw [hre, hDφ_cancel, mul_one] at h1
      exact h1
    have h2 : Real.log (x + 1) * (E_model * S_cost) ≤
        ((1 + δ_log) * Real.log x) * ((2000 / Real.log x) * (E_Z + δ₁) * (2 + δ₂) * V) :=
      mul_le_mul hlogx1_ratio h1' (mul_nonneg hE_nn hS_cost_nn) (mul_nonneg (by linarith only [hδ_log]) hlogx_pos.le)
    have h2' : ((1 + δ_log) * Real.log x) * ((2000 / Real.log x) * (E_Z + δ₁) * (2 + δ₂) * V) =
        ((1 + δ_log) * (2000 * (2 + δ₂) * (E_Z + δ₁))) * V := by
      field_simp [hlogx_pos.ne']
    rw [h2'] at h2
    -- Bound (1 + δ_log) * (2000 * (2 + δ₂) * (E_Z + δ₁)) ≤ 4000 * E_Z + 3 * ε / 4
    have hδ₁_bd : 4000 * δ₁ ≤ ε / 4 := by
      have hle : δ₁ ≤ ε / 16000 := min_le_right _ _
      linarith only [hle]
    have hδ₂_bd : 2000 * δ₂ * (E_Z + δ₁) ≤ ε / 4 := by
      have h1 : δ₂ ≤ ε / (16000 * EZ_bd) := min_le_right _ _
      have h2 : E_Z + δ₁ ≤ 2 * EZ_bd := by
        have hle1 : δ₁ ≤ 1 := min_le_left _ _
        have hle2 : E_Z ≤ |E_Z| := le_abs_self E_Z
        have habs_nn : 0 ≤ |E_Z| := abs_nonneg E_Z
        have hdef : EZ_bd = |E_Z| + 1 := rfl
        linarith only [hle1, hle2, habs_nn, hdef]
      have h3 := mul_le_mul h1 h2 hEZ_nn (div_nonneg hε.le (mul_nonneg (by norm_num) hEZ_bd_pos.le))
      have h4 : (ε / (16000 * EZ_bd)) * (2 * EZ_bd) = ε / 8000 := by field_simp [hEZ_bd_pos.ne']; ring
      rw [h4] at h3
      linarith only [h3]
    have hmid : 2000 * (2 + δ₂) * (E_Z + δ₁) ≤ 4000 * E_Z + ε / 2 := by
      have hre : 2000 * (2 + δ₂) * (E_Z + δ₁) = 4000 * E_Z + 4000 * δ₁ + 2000 * δ₂ * (E_Z + δ₁) := by ring
      linarith only [hre, hδ₁_bd, hδ₂_bd]
    have hδl_bd : δ_log * (2000 * (2 + δ₂) * (E_Z + δ₁)) ≤ ε / 4 := by
      have h1 : δ_log ≤ ε / (16000 * (EZ_bd + 1)) := min_le_right _ _
      have h2 : 2000 * (2 + δ₂) * (E_Z + δ₁) ≤ 4000 * (EZ_bd + 1) := by
        have hle1 : E_Z ≤ EZ_bd := by
          have hdef : EZ_bd = |E_Z| + 1 := rfl
          linarith only [le_abs_self E_Z, hdef]
        have hle2 : ε ≤ 1 := min_le_right _ _
        linarith only [hmid, hle1, hle2]
      have hmid_nn : 0 ≤ 2000 * (2 + δ₂) * (E_Z + δ₁) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hδ₂])) hEZ_nn
      have h3 := mul_le_mul h1 h2 hmid_nn (div_nonneg hε.le (mul_nonneg (by norm_num) (by linarith only [hEZ_bd_pos])))
      have h4 : (ε / (16000 * (EZ_bd + 1))) * (4000 * (EZ_bd + 1)) = ε / 4 := by
        field_simp [show EZ_bd + 1 ≠ 0 by linarith only [hEZ_bd_pos]]; ring
      rw [h4] at h3
      exact h3
    have hcoef : (1 + δ_log) * (2000 * (2 + δ₂) * (E_Z + δ₁)) ≤ 4000 * E_Z + 3 * ε / 4 := by
      have hre : (1 + δ_log) * (2000 * (2 + δ₂) * (E_Z + δ₁)) =
          2000 * (2 + δ₂) * (E_Z + δ₁) + δ_log * (2000 * (2 + δ₂) * (E_Z + δ₁)) := by ring
      linarith only [hre, hmid, hδl_bd]
    exact h2.trans (mul_le_mul_of_nonneg_right hcoef hV_pos.le)
  -- Final assembly!
  have hlogx1_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith only [hx100])
  have hstep1 : Real.log (x + 1) *
      (∑ u ∈ N, if u ≡ a [MOD D] then
          smoothWeight win α x g u * (P (hitSet u)) ^ 2 *
            evalFalling coeff deg (Bvec x aExp bExp isQuad (g * u + 1))
        else 0) ≤
      Real.log (x + 1) * (E_model * S_cost) + Real.log (x + 1) * Err_sq := by
    have hcomb := hsq_vs_model.trans (add_le_add hmodel_to_cost le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hcomb hlogx1_nn
    linarith only [hmul, mul_add (Real.log (x + 1)) (E_model * S_cost) Err_sq]
  have hfin_eps : (4000 * E_Z + ε) * V ≤ (4000 * E_Z + ε_in) * V :=
    mul_le_mul_of_nonneg_right (by linarith only [hε_le]) hV_pos.le
  linarith only [hprime_le_sq, hstep1, hmain_prod, herr_small, hfin_eps]

end

end Williams.SieveBound

