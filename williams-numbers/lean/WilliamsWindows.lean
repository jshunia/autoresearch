/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import Mathlib
import WilliamsConditioning
import WilliamsReserve
import WilliamsAnalyticInputs
import WilliamsSmooth
import WilliamsSieveBound

/-!
# Section 4: Two lists from one interval (Proposition 4.1 and Lemma 4.2)

This module formalizes Section 4 of the manuscript:

1. **Exact falling-factorial identities and Poisson moment bounds**:
   * `cast_descFactorial_succ`, `descFactorial_mul_descFactorial_eq_sum`,
   * Linearity of `evalFalling` and `poissonExpect` on atomic multi-indices `singleIdx`,
   * Proposition 4.1(i): exact 8th central moment polynomial `eighthPoly` with Poisson
     expectation `(μ + 119 μ² + 490 μ³ + 105 μ⁴) / (μ - 100)⁸ < 10⁻⁵` for `μ ∈ [217, 218]`,
     and `gamma0_log_bounds` certifying `log(b₀ / (40 γ₀)) ∈ [217, 218]` for
     `γ₀ = 10⁻¹⁰⁰`, `b₀ = 10⁻⁴`,
   * Proposition 4.1(ii): multi-scale second-moment polynomial `multiScaleCoeff` over `2 N`
     disjoint intervals `(x^{γ_i/2}, x^{γ_i}]` and `(x^{d₀ γ_i}, x^{2 d₀ γ_i}]` with
     `poissonExpect < 10⁻⁵`.

2. **Square-divisor removal and `A_p > x^(1/8)` linear majorant**:
   * `square_divisor_count_le`: at most `2 N / Y` integers in `[1, N]` have a prime square
     factor `ℓ² > Y²`,
   * `intervalPart` (`A_p`), `bigPart` (`Q_p`), and `large_Ap_majorant`.

3. **Proposition 4.1 (`prop_windows_i`, `prop_windows_ii`)**:
   * Subtracts the Lemma 3.4 sieve upper bounds (both failure polynomial and `8 H₀ γ_+ B'`)
     and square-divisor removal from the Lemma 3.3 lower bound (sharing the canonical
     `dickmanConst`), and in (ii) applies `AstraShunia.select_modulus` with Mertens to
     extract `r, t_r` satisfying eq. (4.2).

4. **Section 4.1 & Lemma 4.2 (`sign_selection_exists`, `select_common_A0`, `lem_reserve`)**:
   * Uniform random sign assignment outside `(g * D).primeFactors`,
   * Common `A₀ ≤ x^(1/8)` via harmonic-weighted pigeonhole, CRT progression `t mod L`
     (`L = A₀ r`, `t⁴ ≡ 1 [MOD L]`, `L ≤ x^(1/7)`, `Nat.Coprime L (g * D)`),
   * `Williams.Reserve.large_reserve`, `common_multiple`, `common_multiple_size` producing
     disjoint lists `F, P_rem` with `|F| = ⌊x^λ⌋₊`, `|P_rem| ≥ x^{1-δ}/L`, `A₀ ∣ L_*`, and
     `log L_* ≤ C_γ x^γ`.
-/

namespace Williams.Windows

open Finset BigOperators AstraShunia Williams.Analytic Williams.Smooth Williams.SieveBound
open Williams.Reserve
open Classical

noncomputable section

/-! ### Part 1: Falling-factorial algebra and linearity of `evalFalling` / `poissonExpect` -/

/-- Real cast recurrence `(k)_{r+1} = (k)_r * (k - r)`. -/
lemma cast_descFactorial_succ (k r : ℕ) :
    ((k.descFactorial (r + 1) : ℕ) : ℝ) =
      ((k.descFactorial r : ℕ) : ℝ) * ((k : ℝ) - (r : ℝ)) := by
  by_cases h : r ≤ k
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, mul_comm]
  · have hlt : k < r := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
      Nat.descFactorial_eq_zero_iff_lt.mpr (lt_trans hlt (Nat.lt_succ_self r))]
    simp

/-- Exact falling-factorial product expansion (summed over `j ∈ range (a + 1)` so the range
is independent of `c`; terms with `j > c` vanish via `c.descFactorial j = 0`):
`(b)_a * (b)_c = ∑_{j=0}^a C(a, j) (c)_j (b)_{a + c - j}`. -/
lemma descFactorial_mul_descFactorial_eq_sum (b a c : ℕ) :
    ((b.descFactorial a : ℕ) : ℝ) * ((b.descFactorial c : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℝ) * ((c.descFactorial j : ℕ) : ℝ) *
          ((b.descFactorial (a + c - j) : ℕ) : ℝ) := by
  induction c with
  | zero =>
    rw [Nat.descFactorial_zero, Nat.cast_one, mul_one, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hj0)]
      simp
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos a)) h
  | succ c ih =>
    rw [cast_descFactorial_succ, ← mul_assoc, ih, Finset.sum_mul]
    have hsplit : ∀ j ∈ Finset.range (a + 1),
        (a.choose j : ℝ) * ((c.descFactorial j : ℕ) : ℝ) *
            ((b.descFactorial (a + c - j) : ℕ) : ℝ) * ((b : ℝ) - (c : ℝ)) =
          (a.choose j : ℝ) * ((c.descFactorial j : ℕ) : ℝ) *
            ((b.descFactorial (a + (c + 1) - j) : ℕ) : ℝ) +
          (a.choose j : ℝ) * ((a : ℝ) - (j : ℝ)) * ((c.descFactorial j : ℕ) : ℝ) *
            ((b.descFactorial (a + c - j) : ℕ) : ℝ) := by
      intro j hj
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : a + (c + 1) - j = (a + c - j) + 1 := by omega
      rw [hsub, cast_descFactorial_succ]
      have hcast : ((a + c - j : ℕ) : ℝ) = (a : ℝ) + (c : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ a + c), Nat.cast_add]
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    -- Reindex the second sum via `k = j + 1` using `C(a, j) * (a - j) = (j + 1) * C(a, j + 1)`
    have hsecond :
        (∑ j ∈ Finset.range (a + 1),
          (a.choose j : ℝ) * ((a : ℝ) - (j : ℝ)) * ((c.descFactorial j : ℕ) : ℝ) *
            ((b.descFactorial (a + c - j) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (a + 1),
          if k = 0 then (0 : ℝ)
          else (a.choose k : ℝ) * ((k : ℝ) * ((c.descFactorial (k - 1) : ℕ) : ℝ)) *
            ((b.descFactorial (a + (c + 1) - k) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, show ((a : ℝ) - (a : ℝ)) = 0 by ring, mul_zero, zero_mul,
        zero_mul, add_zero, Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j < a := Finset.mem_range.mp hj
      have hsub1 : a + (c + 1) - (j + 1) = a + c - j := by omega
      have hchoose : (a.choose j : ℝ) * ((a : ℝ) - (j : ℝ)) =
          ((j + 1 : ℕ) : ℝ) * (a.choose (j + 1) : ℝ) := by
        have hnat : a.choose (j + 1) * (j + 1) = a.choose j * (a - j) := by
          have h1 := Nat.choose_succ_right_eq a j
          linarith
        have hcast : (a.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            (a.choose j : ℝ) * ((a - j : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hja.le] at hcast
        linarith only [hcast]
      rw [hsub1, hchoose]
      push_cast
      ring
    rw [hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hdesc : (((c + 1).descFactorial (k + 1) : ℕ) : ℝ) =
          ((c.descFactorial (k + 1) : ℕ) : ℝ) +
            ((k + 1 : ℕ) : ℝ) * ((c.descFactorial k : ℕ) : ℝ) := by
        rw [Nat.succ_descFactorial_succ, Nat.cast_mul, cast_descFactorial_succ]
        push_cast; ring
      rw [hdesc]; push_cast; ring

/-- Atomic basis coefficient function `δ_{r₀}` supported at a single multi-index `r₀`. -/
def singleIdx {m : ℕ} (r₀ : Fin m → ℕ) : (Fin m → ℕ) → ℝ :=
  fun r => if r = r₀ then 1 else 0

lemma mem_MultiIdx_iff {m deg : ℕ} {r : Fin m → ℕ} :
    r ∈ MultiIdx m deg ↔ (∑ i : Fin m, r i) ≤ deg := by
  simp only [MultiIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hle i
  have hi : r i ≤ ∑ j : Fin m, r j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma evalFalling_singleIdx {m deg : ℕ} {r₀ : Fin m → ℕ}
    (hr₀ : (∑ i : Fin m, r₀ i) ≤ deg) (v : Fin m → ℕ) :
    evalFalling (singleIdx r₀) deg v =
      ∏ i : Fin m, ((v i).descFactorial (r₀ i) : ℝ) := by
  unfold evalFalling singleIdx
  rw [Finset.sum_eq_single_of_mem r₀ (mem_MultiIdx_iff.mpr hr₀)]
  · simp
  · intro r _ hr; simp [hr]

lemma poissonExpect_singleIdx {m deg : ℕ} {r₀ : Fin m → ℕ}
    (hr₀ : (∑ i : Fin m, r₀ i) ≤ deg) (aExp bExp : Fin m → ℝ) :
    poissonExpect (singleIdx r₀) deg aExp bExp =
      ∏ i : Fin m, (Real.log (bExp i / aExp i)) ^ (r₀ i) := by
  unfold poissonExpect singleIdx
  rw [Finset.sum_eq_single_of_mem r₀ (mem_MultiIdx_iff.mpr hr₀)]
  · simp
  · intro r _ hr; simp [hr]

lemma evalFalling_add {m deg : ℕ} (c₁ c₂ : (Fin m → ℕ) → ℝ) (v : Fin m → ℕ) :
    evalFalling (fun r => c₁ r + c₂ r) deg v =
      evalFalling c₁ deg v + evalFalling c₂ deg v := by
  unfold evalFalling
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => add_mul _ _ _

lemma evalFalling_smul {m deg : ℕ} (s : ℝ) (c : (Fin m → ℕ) → ℝ) (v : Fin m → ℕ) :
    evalFalling (fun r => s * c r) deg v = s * evalFalling c deg v := by
  unfold evalFalling
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _

lemma evalFalling_sum {ι : Type*} (S : Finset ι) {m deg : ℕ}
    (c : ι → (Fin m → ℕ) → ℝ) (v : Fin m → ℕ) :
    evalFalling (fun r => ∑ i ∈ S, c i r) deg v =
      ∑ i ∈ S, evalFalling (c i) deg v := by
  unfold evalFalling
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma poissonExpect_add {m deg : ℕ} (c₁ c₂ : (Fin m → ℕ) → ℝ) (aExp bExp : Fin m → ℝ) :
    poissonExpect (fun r => c₁ r + c₂ r) deg aExp bExp =
      poissonExpect c₁ deg aExp bExp + poissonExpect c₂ deg aExp bExp := by
  unfold poissonExpect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => add_mul _ _ _

lemma poissonExpect_smul {m deg : ℕ} (s : ℝ) (c : (Fin m → ℕ) → ℝ) (aExp bExp : Fin m → ℝ) :
    poissonExpect (fun r => s * c r) deg aExp bExp = s * poissonExpect c deg aExp bExp := by
  unfold poissonExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _

lemma poissonExpect_sum {ι : Type*} (S : Finset ι) {m deg : ℕ}
    (c : ι → (Fin m → ℕ) → ℝ) (aExp bExp : Fin m → ℝ) :
    poissonExpect (fun r => ∑ i ∈ S, c i r) deg aExp bExp =
      ∑ i ∈ S, poissonExpect (c i) deg aExp bExp := by
  unfold poissonExpect
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- Summing over `MultiIdx 1 deg` is summing over `k ∈ range (deg + 1)`. -/
lemma sum_MultiIdx_one (deg : ℕ) (f : (Fin 1 → ℕ) → ℝ) :
    (∑ r ∈ MultiIdx 1 deg, f r) = ∑ k ∈ Finset.range (deg + 1), f (fun _ => k) := by
  refine Finset.sum_bij (fun r _ => r 0) ?_ ?_ ?_ ?_
  · intro r hr
    have h := mem_MultiIdx_iff.mp hr
    simp only [Fin.sum_univ_one] at h
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ _ r₂ _ hEq
    ext i; fin_cases i; exact hEq
  · intro k hk
    refine ⟨fun _ => k, mem_MultiIdx_iff.mpr ?_, rfl⟩
    simp only [Fin.sum_univ_one]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  · intro r _
    congr 1; ext i; fin_cases i; rfl

/-! ### Part 2: Proposition 4.1(i) 8th central moment and `log(b₀ / (40 γ₀)) ∈ [217, 218]` -/

/-- Fixed constants from Section 4: `γ₀ = 10⁻¹⁰⁰` and `b₀ = 10⁻⁴`. -/
def gamma0 : ℝ := (10 : ℝ) ^ (-100 : ℤ)
def b0 : ℝ := 1 / 10000

lemma gamma0_pos : 0 < gamma0 := by unfold gamma0; positivity

/-- Exact Stirling falling-factorial coefficients of `(k - μ)^8 = ∑_{r=0}^8 eighthPoly μ r * (k)_r`. -/
def eighthPoly (μ : ℝ) : ℕ → ℝ
  | 0 => μ ^ 8
  | 1 => 1 - 8 * μ + 28 * μ ^ 2 - 56 * μ ^ 3 + 70 * μ ^ 4 - 56 * μ ^ 5 + 28 * μ ^ 6 - 8 * μ ^ 7
  | 2 => 127 - 504 * μ + 868 * μ ^ 2 - 840 * μ ^ 3 + 490 * μ ^ 4 - 168 * μ ^ 5 + 28 * μ ^ 6
  | 3 => 966 - 2408 * μ + 2520 * μ ^ 2 - 1400 * μ ^ 3 + 420 * μ ^ 4 - 56 * μ ^ 5
  | 4 => 1701 - 2800 * μ + 1820 * μ ^ 2 - 560 * μ ^ 3 + 70 * μ ^ 4
  | 5 => 1050 - 1120 * μ + 420 * μ ^ 2 - 56 * μ ^ 3
  | 6 => 266 - 168 * μ + 28 * μ ^ 2
  | 7 => 28 - 8 * μ
  | 8 => 1
  | _ => 0

/-- Normalized 8th-moment falling-factorial coefficients for Proposition 4.1(i). -/
def eighthCoeff (μ : ℝ) : (Fin 1 → ℕ) → ℝ :=
  fun r => ((μ - 100) ^ 8)⁻¹ * eighthPoly μ (r 0)

lemma eighthCoeff_evalFalling (μ : ℝ) (v : Fin 1 → ℕ) :
    evalFalling (eighthCoeff μ) 8 v = ((μ - 100) ^ 8)⁻¹ * ((v 0 : ℝ) - μ) ^ 8 := by
  unfold evalFalling eighthCoeff
  rw [sum_MultiIdx_one]
  simp only [Fin.prod_univ_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [eighthPoly, cast_descFactorial_succ, Nat.descFactorial_zero, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat]
  ring

lemma eighthCoeff_nonneg (μ : ℝ) (v : Fin 1 → ℕ) :
    0 ≤ evalFalling (eighthCoeff μ) 8 v := by
  rw [eighthCoeff_evalFalling]
  have h1 : 0 ≤ (μ - 100) ^ 8 := by positivity
  have h2 : 0 ≤ ((v 0 : ℝ) - μ) ^ 8 := by positivity
  exact mul_nonneg (inv_nonneg.mpr h1) h2

lemma eighthCoeff_majorizes_lt_100 {μ : ℝ} (hμ : 100 < μ) {v : Fin 1 → ℕ} (hv : v 0 < 100) :
    1 ≤ evalFalling (eighthCoeff μ) 8 v := by
  rw [eighthCoeff_evalFalling]
  have hpos : 0 < μ - 100 := by linarith
  have hpow_pos : 0 < (μ - 100) ^ 8 := pow_pos hpos 8
  have hvR : (v 0 : ℝ) ≤ 100 := by exact_mod_cast hv.le
  have hge : μ - 100 ≤ μ - (v 0 : ℝ) := by linarith
  have hpow : (μ - 100) ^ 8 ≤ ((v 0 : ℝ) - μ) ^ 8 := by
    have heq : ((v 0 : ℝ) - μ) ^ 8 = (μ - (v 0 : ℝ)) ^ 8 := by ring
    rw [heq]
    exact pow_le_pow_left₀ hpos.le hge 8
  rw [← div_eq_inv_mul, one_le_div hpow_pos]
  exact hpow

lemma eighthCoeff_poissonExpect {a b : ℝ} :
    let μ := Real.log (b / a)
    poissonExpect (eighthCoeff μ) 8 (fun _ => a) (fun _ => b) =
      ((μ - 100) ^ 8)⁻¹ * (μ + 119 * μ ^ 2 + 490 * μ ^ 3 + 105 * μ ^ 4) := by
  intro μ
  unfold poissonExpect eighthCoeff
  rw [sum_MultiIdx_one]
  simp only [Fin.prod_univ_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [eighthPoly]
  dsimp only [μ]
  ring

/-- Numerical certificate from Proposition 4.1(i): for `217 ≤ μ ≤ 218`,
`(μ + 119 μ² + 490 μ³ + 105 μ⁴) / (μ - 100)⁸ < 10⁻⁵`. -/
lemma eighthCoeff_cert_217_218 {μ : ℝ} (h1 : 217 ≤ μ) (h2 : μ ≤ 218) :
    ((μ - 100) ^ 8)⁻¹ * (μ + 119 * μ ^ 2 + 490 * μ ^ 3 + 105 * μ ^ 4) < 1 / 100000 := by
  have hpos : 0 < (μ - 100) ^ 8 := pow_pos (by linarith) 8
  rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
  have hden : (117 : ℝ) ^ 8 ≤ (μ - 100) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
  have hnum : μ + 119 * μ ^ 2 + 490 * μ ^ 3 + 105 * μ ^ 4 ≤
      218 + 119 * 218 ^ 2 + 490 * 218 ^ 3 + 105 * 218 ^ 4 := by
    have hμ0 : 0 ≤ μ := by linarith
    have h2' : μ ^ 2 ≤ 218 ^ 2 := pow_le_pow_left₀ hμ0 h2 2
    have h3' : μ ^ 3 ≤ 218 ^ 3 := pow_le_pow_left₀ hμ0 h2 3
    have h4' : μ ^ 4 ≤ 218 ^ 4 := pow_le_pow_left₀ hμ0 h2 4
    linarith
  have hcheck : (218 : ℝ) + 119 * 218 ^ 2 + 490 * 218 ^ 3 + 105 * 218 ^ 4 <
      (1 / 100000 : ℝ) * 117 ^ 8 := by norm_num
  linarith

/-- Certifies `217 ≤ log(b₀ / (40 γ₀)) ≤ 218` using `1000 / 1024` and `Real.log_two_{gt,lt}_d9`. -/
lemma gamma0_log_bounds :
    217 ≤ Real.log (b0 / (40 * gamma0)) ∧ Real.log (b0 / (40 * gamma0)) ≤ 218 := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h1000 : Real.log ((1000 : ℝ) / 1024) = 3 * Real.log 10 - 10 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num,
      show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog10_hi : Real.log 10 ≤ (10 * Real.log 2 - 3 / 128) / 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 1024)
    rw [h1000] at h
    linarith
  have hlog10_lo : (10 * Real.log 2 - 3 / 125) / 3 ≤ Real.log 10 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1024 / 1000)
    have hinv : Real.log ((1024 : ℝ) / 1000) = -Real.log ((1000 : ℝ) / 1024) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv, h1000] at h
    linarith
  have hratio : b0 / (40 * gamma0) = (10 : ℝ) ^ (95 : ℕ) / (2 : ℝ) ^ (2 : ℕ) := by
    unfold b0 gamma0
    rw [zpow_neg]
    field_simp
    norm_num
  have hlog_val : Real.log (b0 / (40 * gamma0)) = 95 * Real.log 10 - 2 * Real.log 2 := by
    rw [hratio, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog_val]
  constructor <;> linarith

/-! ### Part 3: Proposition 4.1(ii) multi-scale second-moment polynomial -/

/-- Coordinate `2 i` (for `B_i`) in `Fin (2 * N)`. -/
def idxB {N : ℕ} (i : Fin N) : Fin (2 * N) := ⟨2 * i.val, by omega⟩

/-- Coordinate `2 i + 1` (for `C_i`) in `Fin (2 * N)`. -/
def idxC {N : ℕ} (i : Fin N) : Fin (2 * N) := ⟨2 * i.val + 1, by omega⟩

lemma idxB_ne_idxC {N : ℕ} (i j : Fin N) : idxB i ≠ idxC j := by
  intro h
  have := congrArg Fin.val h
  dsimp only [idxB, idxC] at this
  omega

lemma idxB_inj {N : ℕ} {i j : Fin N} (h : idxB i = idxB j) : i = j := by
  have := congrArg Fin.val h
  dsimp only [idxB] at this
  exact Fin.ext (by omega)

lemma idxC_inj {N : ℕ} {i j : Fin N} (h : idxC i = idxC j) : i = j := by
  have := congrArg Fin.val h
  dsimp only [idxC] at this
  exact Fin.ext (by omega)

/-- Multi-index with `K` at `idxB i` and `1` at `idxC i`. -/
def linIdx (N K : ℕ) (i : Fin N) : Fin (2 * N) → ℕ :=
  fun k => if k = idxB i then K else if k = idxC i then 1 else 0

/-- Multi-index for off-diagonal pair `i ≠ j`: `linIdx i + linIdx j`. -/
def offIdx (N K : ℕ) (i j : Fin N) : Fin (2 * N) → ℕ :=
  fun k => linIdx N K i k + linIdx N K j k

/-- Multi-index for diagonal term at scale `i`: `2 K - j` at `idxB i` and `t` at `idxC i`. -/
def diagIdx (N K : ℕ) (i : Fin N) (j t : ℕ) : Fin (2 * N) → ℕ :=
  fun k => if k = idxB i then 2 * K - j else if k = idxC i then t else 0

private lemma sum_two_coords {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (a b : ℕ) :
    (∑ k : Fin m, if k = p then a else if k = q then b else 0) = a + b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), if_pos rfl]
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [Finset.sum_eq_single_of_mem q hq_mem]
  · simp [hpq.symm]
  · intro k hk hkq
    have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
    simp [hkp, hkq]

private lemma prod_two_coords {m : ℕ} {p q : Fin m} (hpq : p ≠ q)
    (f : Fin m → ℕ → ℝ) (hf0 : ∀ k, f k 0 = 1) (a b : ℕ) :
    (∏ k : Fin m, f k (if k = p then a else if k = q then b else 0)) =
      f p a * f q b := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), if_pos rfl]
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [Finset.prod_eq_single_of_mem q hq_mem]
  · simp [hpq.symm]
  · intro k hk hkq
    have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
    simp [hkp, hkq, hf0 k]

private lemma prod_four_coords {N K : ℕ} {i j : Fin N} (hij : i ≠ j)
    (f : Fin (2 * N) → ℕ → ℝ) (hf0 : ∀ k, f k 0 = 1) :
    (∏ k : Fin (2 * N), f k (offIdx N K i j k)) =
      (f (idxB i) K * f (idxC i) 1) * (f (idxB j) K * f (idxC j) 1) := by
  have h1 : idxB i ≠ idxC i := idxB_ne_idxC i i
  have h2 : idxB i ≠ idxB j := fun h => hij (idxB_inj h)
  have h3 : idxB i ≠ idxC j := idxB_ne_idxC i j
  have h4 : idxC i ≠ idxB j := (idxB_ne_idxC j i).symm
  have h5 : idxC i ≠ idxC j := fun h => hij (idxC_inj h)
  have h6 : idxB j ≠ idxC j := idxB_ne_idxC j j
  have hval : ∀ k : Fin (2 * N),
      offIdx N K i j k =
        if k = idxB i then K
        else if k = idxC i then 1
        else if k = idxB j then K
        else if k = idxC j then 1
        else 0 := by
    intro k; unfold offIdx linIdx
    by_cases hk1 : k = idxB i
    · subst hk1; simp [h2, h3]
    · by_cases hk2 : k = idxC i
      · subst hk2; simp [hk1, h4, h5]
      · by_cases hk3 : k = idxB j
        · subst hk3; simp [hk1, hk2]
        · by_cases hk4 : k = idxC j
          · subst hk4; simp [hk1, hk2, hk3]
          · simp [hk1, hk2, hk3, hk4]
  simp_rw [hval]
  let S : Finset (Fin (2 * N)) := {idxB i, idxC i, idxB j, idxC j}
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · rw [Finset.prod_insert (by simp [h1, h2, h3]),
      Finset.prod_insert (by simp [h4, h5]),
      Finset.prod_insert (by simp [h6]),
      Finset.prod_singleton]
    simp [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
    ring
  · intro k _ hkS
    have hk1 : k ≠ idxB i := fun h => hkS (by simp [S, h])
    have hk2 : k ≠ idxC i := fun h => hkS (by simp [S, h])
    have hk3 : k ≠ idxB j := fun h => hkS (by simp [S, h])
    have hk4 : k ≠ idxC j := fun h => hkS (by simp [S, h])
    simp [hk1, hk2, hk3, hk4, hf0 k]

/-- Mean `μ_Y(K) = (log 2)^(K+1) / K!` of `Y_i = choose(B_i, K) * C_i` under `Pois(log 2)`. -/
def multiScaleMean (K : ℕ) : ℝ :=
  (Real.log 2) ^ (K + 1) / (K.factorial : ℝ)

/-- Exact second moment `M₂(K) = E[Y_i^2]` under independent `B_i, C_i ~ Pois(log 2)`. -/
def multiScaleSecondMoment (K : ℕ) : ℝ :=
  ((∑ j ∈ Finset.range (K + 1),
      (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ) * (Real.log 2) ^ (2 * K - j)) *
    (Real.log 2 + (Real.log 2) ^ 2)) / ((K.factorial : ℝ) ^ 2)

lemma multiScaleMean_pos (K : ℕ) : 0 < multiScaleMean K := by
  unfold multiScaleMean
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  positivity

lemma multiScaleSecondMoment_pos (K : ℕ) : 0 < multiScaleSecondMoment K := by
  unfold multiScaleSecondMoment
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hsum_pos : 0 < ∑ j ∈ Finset.range (K + 1),
      (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ) * (Real.log 2) ^ (2 * K - j) := by
    have h0 : 0 < (K.choose 0 : ℝ) * ((K.descFactorial 0 : ℕ) : ℝ) * (Real.log 2) ^ (2 * K - 0) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.descFactorial_zero, one_mul, Nat.sub_zero]
      exact pow_pos hlog2 (2 * K)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun j => (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ) * (Real.log 2) ^ (2 * K - j))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos K)))
  positivity

/-- Falling-factorial coefficients of `(1 - (1/(N μ)) ∑_{i=1}^N choose(B_i, K) C_i)^2`. -/
def multiScaleCoeff (N K : ℕ) (μ : ℝ) : (Fin (2 * N) → ℕ) → ℝ :=
  let c : ℝ := 1 / ((N : ℝ) * μ * (K.factorial : ℝ))
  fun r =>
    singleIdx (0 : Fin (2 * N) → ℕ) r +
    (∑ i : Fin N, (-2 * c) * singleIdx (linIdx N K i) r) +
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i), (c ^ 2) * singleIdx (offIdx N K i j) r) +
    (∑ i : Fin N, ∑ j ∈ Finset.range (K + 1),
      (c ^ 2 * (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ)) *
        (singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r))

lemma multiScaleCoeff_evalFalling {N K : ℕ} (hN : 0 < N) {μ : ℝ} (hμ : μ ≠ 0)
    (v : Fin (2 * N) → ℕ) :
    evalFalling (multiScaleCoeff N K μ) (2 * (K + 1)) v =
      (1 - (1 / ((N : ℝ) * μ)) *
        ∑ i : Fin N, ((v (idxB i)).choose K : ℝ) * (v (idxC i) : ℝ)) ^ 2 := by
  set c : ℝ := 1 / ((N : ℝ) * μ * (K.factorial : ℝ))
  have hdeg_lin : ∀ i : Fin N, (∑ k : Fin (2 * N), linIdx N K i k) ≤ 2 * (K + 1) := fun i => by
    unfold linIdx; rw [sum_two_coords (idxB_ne_idxC i i)]; omega
  have hdeg_off : ∀ i j : Fin N, (∑ k : Fin (2 * N), offIdx N K i j k) ≤ 2 * (K + 1) := fun i j => by
    unfold offIdx; rw [Finset.sum_add_distrib]
    have h1 := hdeg_lin i
    have h2 := hdeg_lin j
    unfold linIdx at h1 h2 ⊢
    rw [sum_two_coords (idxB_ne_idxC i i), sum_two_coords (idxB_ne_idxC j j)]
    omega
  have hdeg_diag : ∀ (i : Fin N) (j t : ℕ), t ≤ 2 →
      (∑ k : Fin (2 * N), diagIdx N K i j t k) ≤ 2 * (K + 1) := fun i j t ht => by
    unfold diagIdx; rw [sum_two_coords (idxB_ne_idxC i i)]; omega
  have h0 : evalFalling (singleIdx (0 : Fin (2 * N) → ℕ)) (2 * (K + 1)) v = 1 := by
    rw [evalFalling_singleIdx (by simp)]
    exact Finset.prod_eq_one fun _ _ => by simp
  have hlin : ∀ i : Fin N,
      evalFalling (singleIdx (linIdx N K i)) (2 * (K + 1)) v =
        ((v (idxB i)).descFactorial K : ℝ) * (v (idxC i) : ℝ) := by
    intro i
    rw [evalFalling_singleIdx (hdeg_lin i)]
    have h := prod_two_coords (idxB_ne_idxC i i) (fun k n => ((v k).descFactorial n : ℝ))
      (fun k => by simp) K 1
    simpa only [linIdx, Nat.descFactorial_one] using h
  have hoff : ∀ i j : Fin N, j ≠ i →
      evalFalling (singleIdx (offIdx N K i j)) (2 * (K + 1)) v =
        (((v (idxB i)).descFactorial K : ℝ) * (v (idxC i) : ℝ)) *
          (((v (idxB j)).descFactorial K : ℝ) * (v (idxC j) : ℝ)) := by
    intro i j hji
    rw [evalFalling_singleIdx (hdeg_off i j)]
    have h := prod_four_coords (N := N) (K := K) hji.symm (fun k n => ((v k).descFactorial n : ℝ))
      (fun k => by simp)
    simpa only [Nat.descFactorial_one] using h
  have hdiag : ∀ (i : Fin N) (j : ℕ),
      evalFalling (fun r => singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r)
        (2 * (K + 1)) v =
      ((v (idxB i)).descFactorial (2 * K - j) : ℝ) * ((v (idxC i) : ℝ) ^ 2) := by
    intro i j
    rw [evalFalling_add, evalFalling_singleIdx (hdeg_diag i j 1 (by omega)),
      evalFalling_singleIdx (hdeg_diag i j 2 (by omega))]
    have h1 := prod_two_coords (idxB_ne_idxC i i) (fun k n => ((v k).descFactorial n : ℝ))
      (fun k => by simp) (2 * K - j) 1
    have h2 := prod_two_coords (idxB_ne_idxC i i) (fun k n => ((v k).descFactorial n : ℝ))
      (fun k => by simp) (2 * K - j) 2
    simp only [diagIdx]
    rw [h1, h2, Nat.descFactorial_one, cast_descFactorial_succ, Nat.descFactorial_one, Nat.cast_one]
    ring
  -- Expand evalFalling of multiScaleCoeff by linearity!
  unfold multiScaleCoeff
  dsimp only
  rw [evalFalling_add, evalFalling_add, evalFalling_add, h0,
    evalFalling_sum, evalFalling_sum, evalFalling_sum]
  have hS1 : (∑ i : Fin N, evalFalling (fun r => (-2 * c) * singleIdx (linIdx N K i) r) (2 * (K + 1)) v) =
      (-2 * c) * ∑ i : Fin N, ((v (idxB i)).descFactorial K : ℝ) * (v (idxC i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalFalling_smul, hlin i]
  have hS2 : (∑ i : Fin N, evalFalling (fun r => ∑ j ∈ Finset.univ.filter (· ≠ i),
        (c ^ 2) * singleIdx (offIdx N K i j) r) (2 * (K + 1)) v) =
      c ^ 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i),
        (((v (idxB i)).descFactorial K : ℝ) * (v (idxC i) : ℝ)) *
          (((v (idxB j)).descFactorial K : ℝ) * (v (idxC j) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalFalling_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [evalFalling_smul, hoff i j (Finset.mem_filter.mp hj).2]
  have hS3 : (∑ i : Fin N, evalFalling (fun r => ∑ j ∈ Finset.range (K + 1),
        (c ^ 2 * (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ)) *
          (singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r)) (2 * (K + 1)) v) =
      c ^ 2 * ∑ i : Fin N, (((v (idxB i)).descFactorial K : ℝ) * (v (idxC i) : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalFalling_sum]
    have hinner : (∑ j ∈ Finset.range (K + 1),
        evalFalling (fun r => (c ^ 2 * (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ)) *
          (singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r)) (2 * (K + 1)) v) =
        c ^ 2 * ((∑ j ∈ Finset.range (K + 1),
          (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ) *
            ((v (idxB i)).descFactorial (2 * K - j) : ℝ)) * ((v (idxC i) : ℝ) ^ 2)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalFalling_smul, hdiag i j]; ring
    rw [hinner, show 2 * K = K + K by omega, ← descFactorial_mul_descFactorial_eq_sum (v (idxB i)) K K]
    ring
  rw [hS1, hS2, hS3]
  -- Combine off-diagonal and diagonal sums into (∑_i Z_i)^2!
  set Z : Fin N → ℝ := fun i => ((v (idxB i)).descFactorial K : ℝ) * (v (idxC i) : ℝ)
  have hsq : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i), Z i * Z j) +
      (∑ i : Fin N, Z i ^ 2) = (∑ i : Fin N, Z i) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pow_two, add_comm]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [Finset.mem_erase, Finset.mem_filter]
  have hchoose_Z : (1 / ((N : ℝ) * μ)) * ∑ i : Fin N, ((v (idxB i)).choose K : ℝ) * (v (idxC i) : ℝ) =
      c * ∑ i : Fin N, Z i := by
    have hfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hterm : ∀ i : Fin N, ((v (idxB i)).choose K : ℝ) * (v (idxC i) : ℝ) =
        Z i / (K.factorial : ℝ) := by
      intro i
      have hdesc : ((v (idxB i)).descFactorial K : ℝ) =
          (K.factorial : ℝ) * ((v (idxB i)).choose K : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (v (idxB i)) K
      dsimp only [Z]
      rw [hdesc]; field_simp [hfac_ne]
    simp_rw [hterm, ← Finset.sum_div]
    dsimp only [c]
    field_simp [hN_ne, hμ, hfac_ne]
  rw [hchoose_Z]
  have hcomb : c ^ 2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i), Z i * Z j) +
      c ^ 2 * (∑ i : Fin N, Z i ^ 2) = (c * ∑ i : Fin N, Z i) ^ 2 := by
    rw [← mul_add, hsq]; ring
  linarith only [hcomb, show (1 - c * ∑ i : Fin N, Z i) ^ 2 =
    1 + (-2 * c) * ∑ i : Fin N, Z i + (c * ∑ i : Fin N, Z i) ^ 2 by ring]

lemma multiScaleCoeff_nonneg {N K : ℕ} (hN : 0 < N) {μ : ℝ} (hμ : μ ≠ 0)
    (v : Fin (2 * N) → ℕ) :
    0 ≤ evalFalling (multiScaleCoeff N K μ) (2 * (K + 1)) v := by
  rw [multiScaleCoeff_evalFalling hN hμ]
  exact sq_nonneg _

lemma multiScaleCoeff_poissonExpect {N K : ℕ} (hN : 0 < N)
    (aExp bExp : Fin (2 * N) → ℝ)
    (hratio : ∀ k : Fin (2 * N), bExp k / aExp k = 2) :
    let μ := multiScaleMean K
    poissonExpect (multiScaleCoeff N K μ) (2 * (K + 1)) aExp bExp =
      (multiScaleSecondMoment K / μ ^ 2 - 1) / (N : ℝ) := by
  intro μ
  set c : ℝ := 1 / ((N : ℝ) * μ * (K.factorial : ℝ))
  have hlog : ∀ k : Fin (2 * N), Real.log (bExp k / aExp k) = Real.log 2 := fun k => by
    rw [hratio k]
  have hdeg_lin : ∀ i : Fin N, (∑ k : Fin (2 * N), linIdx N K i k) ≤ 2 * (K + 1) := fun i => by
    unfold linIdx; rw [sum_two_coords (idxB_ne_idxC i i)]; omega
  have hdeg_off : ∀ i j : Fin N, (∑ k : Fin (2 * N), offIdx N K i j k) ≤ 2 * (K + 1) := fun i j => by
    unfold offIdx; rw [Finset.sum_add_distrib]
    unfold linIdx; rw [sum_two_coords (idxB_ne_idxC i i), sum_two_coords (idxB_ne_idxC j j)]; omega
  have hdeg_diag : ∀ (i : Fin N) (j t : ℕ), t ≤ 2 →
      (∑ k : Fin (2 * N), diagIdx N K i j t k) ≤ 2 * (K + 1) := fun i j t ht => by
    unfold diagIdx; rw [sum_two_coords (idxB_ne_idxC i i)]; omega
  have h0 : poissonExpect (singleIdx (0 : Fin (2 * N) → ℕ)) (2 * (K + 1)) aExp bExp = 1 := by
    rw [poissonExpect_singleIdx (by simp)]
    exact Finset.prod_eq_one fun _ _ => by simp
  have hlin : ∀ i : Fin N,
      poissonExpect (singleIdx (linIdx N K i)) (2 * (K + 1)) aExp bExp =
        (Real.log 2) ^ (K + 1) := by
    intro i
    rw [poissonExpect_singleIdx (hdeg_lin i)]
    simp_rw [hlog]
    have h := prod_two_coords (idxB_ne_idxC i i) (fun _ n => (Real.log 2) ^ n)
      (fun _ => pow_zero _) K 1
    simpa only [linIdx, pow_one, ← pow_succ] using h
  have hoff : ∀ i j : Fin N, j ≠ i →
      poissonExpect (singleIdx (offIdx N K i j)) (2 * (K + 1)) aExp bExp =
        ((Real.log 2) ^ (K + 1)) ^ 2 := by
    intro i j hji
    rw [poissonExpect_singleIdx (hdeg_off i j)]
    simp_rw [hlog]
    have h := prod_four_coords (N := N) (K := K) hji.symm (fun _ n => (Real.log 2) ^ n)
      (fun _ => pow_zero _)
    simpa only [pow_one, ← pow_succ, ← pow_two] using h
  have hdiag : ∀ (i : Fin N) (j : ℕ),
      poissonExpect (fun r => singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r)
        (2 * (K + 1)) aExp bExp =
      (Real.log 2) ^ (2 * K - j) * (Real.log 2 + (Real.log 2) ^ 2) := by
    intro i j
    rw [poissonExpect_add, poissonExpect_singleIdx (hdeg_diag i j 1 (by omega)),
      poissonExpect_singleIdx (hdeg_diag i j 2 (by omega))]
    simp_rw [hlog]
    have h1 := prod_two_coords (idxB_ne_idxC i i) (fun _ n => (Real.log 2) ^ n)
      (fun _ => pow_zero _) (2 * K - j) 1
    have h2 := prod_two_coords (idxB_ne_idxC i i) (fun _ n => (Real.log 2) ^ n)
      (fun _ => pow_zero _) (2 * K - j) 2
    simp only [diagIdx]
    rw [h1, h2, pow_one]; ring
  unfold multiScaleCoeff
  dsimp only
  rw [poissonExpect_add, poissonExpect_add, poissonExpect_add, h0,
    poissonExpect_sum, poissonExpect_sum, poissonExpect_sum]
  have hS1 : (∑ i : Fin N, poissonExpect (fun r => (-2 * c) * singleIdx (linIdx N K i) r)
        (2 * (K + 1)) aExp bExp) =
      (N : ℝ) * ((-2 * c) * (Real.log 2) ^ (K + 1)) := by
    have h : ∀ i : Fin N, poissonExpect (fun r => (-2 * c) * singleIdx (linIdx N K i) r)
        (2 * (K + 1)) aExp bExp = (-2 * c) * (Real.log 2) ^ (K + 1) := fun i => by
      rw [poissonExpect_smul, hlin i]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS2 : (∑ i : Fin N, poissonExpect (fun r => ∑ j ∈ Finset.univ.filter (· ≠ i),
        (c ^ 2) * singleIdx (offIdx N K i j) r) (2 * (K + 1)) aExp bExp) =
      (N : ℝ) * ((N : ℝ) - 1) * (c ^ 2 * ((Real.log 2) ^ (K + 1)) ^ 2) := by
    have h : ∀ i : Fin N, poissonExpect (fun r => ∑ j ∈ Finset.univ.filter (· ≠ i),
        (c ^ 2) * singleIdx (offIdx N K i j) r) (2 * (K + 1)) aExp bExp =
        ((N : ℝ) - 1) * (c ^ 2 * ((Real.log 2) ^ (K + 1)) ^ 2) := by
      intro i
      rw [poissonExpect_sum]
      have hcard : (Finset.univ.filter (fun j : Fin N => j ≠ i)).card = N - 1 := by
        have heq : Finset.univ.filter (fun j : Fin N => j ≠ i) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase, Finset.mem_filter]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc ∑ j ∈ Finset.univ.filter (· ≠ i), poissonExpect _ _ _ _
          = ∑ _j ∈ Finset.univ.filter (· ≠ i), (c ^ 2 * ((Real.log 2) ^ (K + 1)) ^ 2) :=
            Finset.sum_congr rfl fun j hj => by rw [poissonExpect_smul, hoff i j (Finset.mem_filter.mp hj).2]
        _ = ((N - 1 : ℕ) : ℝ) * (c ^ 2 * ((Real.log 2) ^ (K + 1)) ^ 2) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ((N : ℝ) - 1) * (c ^ 2 * ((Real.log 2) ^ (K + 1)) ^ 2) := by
            rw [Nat.cast_sub hN, Nat.cast_one]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hS3 : (∑ i : Fin N, poissonExpect (fun r => ∑ j ∈ Finset.range (K + 1),
        (c ^ 2 * (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ)) *
          (singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r))
        (2 * (K + 1)) aExp bExp) =
      (N : ℝ) * (c ^ 2 * ((K.factorial : ℝ) ^ 2 * multiScaleSecondMoment K)) := by
    have hfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have h : ∀ i : Fin N, poissonExpect (fun r => ∑ j ∈ Finset.range (K + 1),
        (c ^ 2 * (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ)) *
          (singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r))
        (2 * (K + 1)) aExp bExp =
        c ^ 2 * ((K.factorial : ℝ) ^ 2 * multiScaleSecondMoment K) := by
      intro i
      rw [poissonExpect_sum]
      have hinner : (∑ j ∈ Finset.range (K + 1),
          poissonExpect (fun r => (c ^ 2 * (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ)) *
            (singleIdx (diagIdx N K i j 1) r + singleIdx (diagIdx N K i j 2) r))
          (2 * (K + 1)) aExp bExp) =
          c ^ 2 * ((∑ j ∈ Finset.range (K + 1),
            (K.choose j : ℝ) * ((K.descFactorial j : ℕ) : ℝ) * (Real.log 2) ^ (2 * K - j)) *
            (Real.log 2 + (Real.log 2) ^ 2)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [poissonExpect_smul, hdiag i j]; ring
      rw [hinner]
      unfold multiScaleSecondMoment
      field_simp [hfac_ne]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hS1, hS2, hS3]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hμ_ne : μ ≠ 0 := (multiScaleMean_pos K).ne'
  have hfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hμ_def : (Real.log 2) ^ (K + 1) = μ * (K.factorial : ℝ) := by
    dsimp only [μ]; unfold multiScaleMean; field_simp [hfac_ne]
  rw [hμ_def]
  dsimp only [c]
  field_simp [hN_ne, hμ_ne, hfac_ne]
  ring

/-! ### Part 4: Square-divisor removal and `A_p > x^(1/8)` linear majorant -/

/-- Telescoping bound `∑_{k ∈ Ioc A B} 1 / (k (k - 1)) ≤ 1 / A` for `1 ≤ A`. -/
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
        have hstep : (1 : ℝ) / (((A + n + 1 : ℕ) : ℝ) * (((A + n + 1 : ℕ) : ℝ) - 1)) =
            1 / ((A + n : ℕ) : ℝ) - 1 / ((A + n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [show (A : ℝ) + n ≠ 0 by positivity, show (A : ℝ) + n + 1 ≠ 0 by positivity]
          ring
        rw [hstep]; ring
    rw [htele d]
    have hnn : (0 : ℝ) ≤ 1 / ((A + d : ℕ) : ℝ) := by positivity
    linarith

/-- At most `2 N / Y` positive integers `n ≤ N` are divisible by `ℓ²` for some prime `ℓ > Y`. -/
lemma square_divisor_count_le (N : ℕ) {Y : ℝ} (hY : 2 ≤ Y) :
    (((Finset.Icc 1 N).filter (fun n => ∃ ℓ : ℕ, ℓ.Prime ∧ Y < (ℓ : ℝ) ∧ ℓ ^ 2 ∣ n)).card : ℝ) ≤
      2 * (N : ℝ) / Y := by
  have hYpos : 0 < Y := by linarith
  have hfl_ge2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsub : (Finset.Icc 1 N).filter (fun n => ∃ ℓ : ℕ, ℓ.Prime ∧ Y < (ℓ : ℝ) ∧ ℓ ^ 2 ∣ n) ⊆
      (Finset.Ioc ⌊Y⌋₊ N).biUnion (fun ℓ => (Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)) := by
    intro n hn
    obtain ⟨hnI, ⟨ℓ, hℓp, hℓY, hℓd⟩⟩ := Finset.mem_filter.mp hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hnI).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hnI).2
    have hℓ_le_n : ℓ ≤ n := (Nat.le_self_pow (by omega : 2 ≠ 0) ℓ).trans (Nat.le_of_dvd hn_pos hℓd)
    refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hYpos.le).mpr hℓY,
      hℓ_le_n.trans hn_le⟩, Finset.mem_filter.mpr ⟨hnI, hℓd⟩⟩
  have hcard_ℓ : ∀ ℓ ∈ Finset.Ioc ⌊Y⌋₊ N,
      (((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).card : ℝ) ≤
        (N : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
    intro ℓ hℓ
    have hℓ_gt : ⌊Y⌋₊ < ℓ := (Finset.mem_Ioc.mp hℓ).1
    have hℓ2_pos : 0 < ℓ ^ 2 := pow_pos (by omega : 0 < ℓ) 2
    have hinj : Set.InjOn (fun n : ℕ => n / ℓ ^ 2)
        (((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hEq
      dsimp only at hEq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hEq]
    have himg : ((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).image (fun n => n / ℓ ^ 2) ⊆
        Finset.Icc 1 (N / ℓ ^ 2) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hnI, hnd⟩ := Finset.mem_filter.mp hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hnI).1
      have hℓ2_le : ℓ ^ 2 ≤ n := Nat.le_of_dvd hn_pos hnd
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hℓ2_le hℓ2_pos, Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
    have hnat : ((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).card ≤ N / ℓ ^ 2 := by
      calc _ = (((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).image (fun n => n / ℓ ^ 2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (N / ℓ ^ 2)).card := Finset.card_le_card himg
        _ = N / ℓ ^ 2 := by simp
    have hcast : (((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).card : ℝ) ≤ (N : ℝ) / (ℓ : ℝ) ^ 2 := by
      calc (((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).card : ℝ)
          ≤ ((N / ℓ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ ≤ (N : ℝ) / ((ℓ ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (N : ℝ) / (ℓ : ℝ) ^ 2 := by push_cast; rfl
    refine hcast.trans ?_
    have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by nlinarith) (by nlinarith)
  calc (((Finset.Icc 1 N).filter (fun n => ∃ ℓ : ℕ, ℓ.Prime ∧ Y < (ℓ : ℝ) ∧ ℓ ^ 2 ∣ n)).card : ℝ)
      ≤ (((Finset.Ioc ⌊Y⌋₊ N).biUnion (fun ℓ => (Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ N, (((Finset.Icc 1 N).filter (fun n => ℓ ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ N, (N : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := Finset.sum_le_sum hcard_ℓ
    _ = (N : ℝ) * ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ N, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (N : ℝ) * (1 / (⌊Y⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_pred_le (by omega)) (Nat.cast_nonneg N)
    _ ≤ 2 * (N : ℝ) / Y := by
        have hfl_half : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
          have := (Nat.lt_floor_add_one Y).le
          have h2 : (2 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
          linarith
        have hfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by linarith
        rw [mul_one_div, div_le_div_iff₀ hfl_pos hYpos]
        nlinarith

/-- Prime-power part of `n` supported on primes in `(x^a, x^b]`. -/
def intervalPart (x a b : ℝ) (n : ℕ) : ℕ :=
  ∏ ℓ ∈ n.primeFactors.filter (fun (ℓ : ℕ) => x ^ a < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x ^ b),
    ℓ ^ (n.factorization ℓ)

/-- Product of distinct primes `ℓ > x^(H₀ γ)` dividing `p + 1` (the `Q_p` of Section 4.1). -/
def bigPart (x H₀ γ : ℝ) (p : ℕ) : ℕ :=
  ∏ ℓ ∈ (p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ)), ℓ

lemma intervalPart_pos (x a b : ℝ) (n : ℕ) : 0 < intervalPart x a b n :=
  Finset.prod_pos fun _ℓ hℓ =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos _

lemma intervalPart_dvd {x a b : ℝ} {n : ℕ} (hn : n ≠ 0) :
    intervalPart x a b n ∣ n := by
  have hfac := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  conv_rhs => rw [← hfac]
  exact Finset.prod_dvd_prod_of_subset
    (n.primeFactors.filter (fun (ℓ : ℕ) => x ^ a < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x ^ b))
    n.primeFactors (fun ℓ => ℓ ^ n.factorization ℓ) (Finset.filter_subset _ _)

lemma bigPart_pos (x H₀ γ : ℝ) (p : ℕ) : 0 < bigPart x H₀ γ p :=
  Finset.prod_pos fun _ℓ hℓ =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos

lemma bigPart_squarefree (x H₀ γ : ℝ) (p : ℕ) : Squarefree (bigPart x H₀ γ p) := by
  unfold bigPart
  refine (Nat.squarefree_iff_prime_squarefree).mpr fun q hq hdvd => ?_
  have hS : ∀ ℓ ∈ (p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ)), ℓ.Prime :=
    fun ℓ hℓ => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1
  have hq_mem : q ∈ (p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ)) := by
    have hq_dvd : q ∣ ∏ ℓ ∈ (p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ)), ℓ :=
      (dvd_mul_right q q).trans hdvd
    obtain ⟨ℓ, hℓ, hqℓ⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_dvd
    have := (Nat.prime_dvd_prime_iff_eq hq (hS ℓ hℓ)).mp hqℓ
    rwa [this]
  have hprod_split : (∏ ℓ ∈ (p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ)), ℓ) =
      q * ∏ ℓ ∈ ((p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ))).erase q, ℓ :=
    (Finset.mul_prod_erase _ _ hq_mem).symm
  rw [hprod_split] at hdvd
  have hq_dvd_rest : q ∣ ∏ ℓ ∈ ((p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ (H₀ * γ) < (ℓ : ℝ))).erase q, ℓ :=
    (mul_dvd_mul_iff_left hq.ne_zero).mp hdvd
  obtain ⟨ℓ, hℓ, hqℓ⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_dvd_rest
  have hne : ℓ ≠ q := (Finset.mem_erase.mp hℓ).1
  have hℓp : ℓ.Prime := hS ℓ (Finset.mem_erase.mp hℓ).2
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hℓp).mp hqℓ).symm

lemma bigPart_dvd (x H₀ γ : ℝ) (p : ℕ) : bigPart x H₀ γ p ∣ p + 1 := by
  have hfac := Nat.prod_factorization_pow_eq_self (show p + 1 ≠ 0 by omega)
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  rw [← hfac]
  unfold bigPart
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun ℓ hℓ => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hpos : 0 < (p + 1).factorization ℓ :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1)
      (by omega) (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1)
  exact dvd_pow_self ℓ hpos.ne'

lemma intervalPart_coprime_bigPart (x H₀ γ : ℝ) (p : ℕ) :
    Nat.Coprime (intervalPart x γ (H₀ * γ) (p + 1)) (bigPart x H₀ γ p) := by
  unfold intervalPart bigPart
  refine Nat.Coprime.prod_left fun ℓ₁ h₁ => Nat.Coprime.prod_right fun ℓ₂ h₂ => ?_
  have hp1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h₁).1
  have hp2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h₂).1
  have hne : ℓ₁ ≠ ℓ₂ := by
    intro h; subst h
    have ha := (Finset.mem_filter.mp h₁).2.2
    have hb := (Finset.mem_filter.mp h₂).2
    linarith
  exact ((Nat.coprime_primes hp1 hp2).mpr hne).pow_left _

/-- When `p + 1` has no square prime divisor `> x^{γ_-}`, `8 H₀ γ_+ B'(p)` majorizes
the indicator of `intervalPart x γ (H₀ γ) (p + 1) > x^(1/8)` for any `γ ∈ [γ_-, γ_+]`. -/
lemma large_Ap_majorant {x γ_min γ_max γ H₀ : ℝ}
    (hx : 2 ≤ x) (hγ_lo : γ_min ≤ γ) (hγ_hi : γ ≤ γ_max) (hH₀ : 0 < H₀)
    {p : ℕ} (hsqfree : ∀ ℓ : ℕ, ℓ.Prime → x ^ γ_min < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ p + 1)
    (hbig : x ^ (1 / 8 : ℝ) < (intervalPart x γ (H₀ * γ) (p + 1) : ℝ)) :
    1 ≤ 8 * H₀ * γ_max * (divCount x γ_min (H₀ * γ_max) false p : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set S_A := (p + 1).primeFactors.filter (fun (ℓ : ℕ) => x ^ γ < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x ^ (H₀ * γ))
  set S_B := (intervalPrimes x γ_min (H₀ * γ_max)).filter (fun ℓ => primeDivEvent false ℓ p)
  have hsub : S_A ⊆ S_B := by
    intro ℓ hℓ
    obtain ⟨hℓf, hℓ_gt, hℓ_le⟩ := Finset.mem_filter.mp hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓf
    have hℓd := Nat.dvd_of_mem_primeFactors hℓf
    refine Finset.mem_filter.mpr ⟨(mem_intervalPrimes_iff hxpos).mpr ⟨hℓp, ?_, ?_⟩, hℓd⟩
    · exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith) hγ_lo) hℓ_gt
    · exact hℓ_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
  have hexp1 : ∀ ℓ ∈ S_A, (p + 1).factorization ℓ = 1 := by
    intro ℓ hℓ
    obtain ⟨hℓf, hℓ_gt, _⟩ := Finset.mem_filter.mp hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓf
    have hℓd := Nat.dvd_of_mem_primeFactors hℓf
    have hge1 : 1 ≤ (p + 1).factorization ℓ :=
      Nat.Prime.factorization_pos_of_dvd hℓp (Nat.succ_ne_zero p) hℓd
    have hlt2 : (p + 1).factorization ℓ < 2 := by
      by_contra hge2
      push Not at hge2
      have hdvd2 : ℓ ^ 2 ∣ p + 1 :=
        (pow_dvd_pow ℓ hge2).trans (Nat.ordProj_dvd (p + 1) ℓ)
      exact hsqfree ℓ hℓp (lt_of_le_of_lt
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hγ_lo) hℓ_gt) hdvd2
    omega
  have hA_le : (intervalPart x γ (H₀ * γ) (p + 1) : ℝ) ≤
      (x ^ (H₀ * γ_max)) ^ (divCount x γ_min (H₀ * γ_max) false p) := by
    have h1 : intervalPart x γ (H₀ * γ) (p + 1) = ∏ ℓ ∈ S_A, ℓ :=
      Finset.prod_congr rfl fun ℓ hℓ => by rw [hexp1 ℓ hℓ, pow_one]
    rw [h1, Nat.cast_prod]
    calc (∏ ℓ ∈ S_A, (ℓ : ℝ))
        ≤ ∏ _ℓ ∈ S_A, x ^ (H₀ * γ_max) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun ℓ hℓ =>
            (Finset.mem_filter.mp hℓ).2.2.trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
      _ = (x ^ (H₀ * γ_max)) ^ S_A.card := Finset.prod_const _
      _ ≤ (x ^ (H₀ * γ_max)) ^ S_B.card :=
          pow_le_pow_right₀ (Real.one_le_rpow (by linarith) (by
            have : x ^ γ < x ^ (H₀ * γ) ∨ S_A = ∅ := by
              by_cases hne : S_A.Nonempty
              · obtain ⟨ℓ, hℓ⟩ := hne
                exact Or.inl (lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2.1 (Finset.mem_filter.mp hℓ).2.2)
              · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hne)
            rcases this with hlt | hemp
            · have hle : γ ≤ H₀ * γ := by
                by_contra hgt; push Not at hgt
                exact absurd hlt (not_lt.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) hgt.le))
              by_cases hγ0 : 0 ≤ γ_max
              · nlinarith
              · exfalso
                have hA1 : (intervalPart x γ (H₀ * γ) (p + 1) : ℝ) ≤ (x ^ (H₀ * γ_max)) ^ S_A.card := by
                  rw [h1, Nat.cast_prod]
                  calc _ ≤ ∏ _ℓ ∈ S_A, x ^ (H₀ * γ_max) :=
                        Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun ℓ hℓ =>
                          (Finset.mem_filter.mp hℓ).2.2.trans
                            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
                    _ = _ := Finset.prod_const _
                have hlt1 : x ^ (H₀ * γ_max) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by nlinarith)
                have hpow1 : (x ^ (H₀ * γ_max)) ^ S_A.card ≤ 1 :=
                  pow_le_one₀ (Real.rpow_nonneg hxpos.le _) hlt1
                have hx18 : 1 < x ^ (1 / 8 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
                linarith
            · exfalso
              have hA1 : intervalPart x γ (H₀ * γ) (p + 1) = 1 := by rw [h1, hemp, Finset.prod_empty]
              rw [hA1, Nat.cast_one] at hbig
              have hx18 : 1 < x ^ (1 / 8 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
              linarith)) (Finset.card_le_card hsub)
  have hlt_pow : x ^ (1 / 8 : ℝ) < (x ^ (H₀ * γ_max)) ^ (divCount x γ_min (H₀ * γ_max) false p) :=
    lt_of_lt_of_le hbig hA_le
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hxpos _) hlt_pow
  rw [Real.log_rpow hxpos, Real.log_pow, Real.log_rpow hxpos] at hlog_lt
  have h1 : (1 / 8 : ℝ) < (divCount x γ_min (H₀ * γ_max) false p : ℝ) * (H₀ * γ_max) := by
    nlinarith only [hlog_lt, hlogx]
  linarith only [h1]

/-- Degree-1 falling-factorial polynomial `c * B'(p)` for `m = 1, deg = 1`. -/
def linearCoeff (c : ℝ) : (Fin 1 → ℕ) → ℝ :=
  fun r => if r 0 = 1 then c else 0

lemma linearCoeff_evalFalling (c : ℝ) (v : Fin 1 → ℕ) :
    evalFalling (linearCoeff c) 1 v = c * (v 0 : ℝ) := by
  unfold evalFalling linearCoeff
  rw [sum_MultiIdx_one]
  simp

lemma linearCoeff_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin 1 → ℕ) :
    0 ≤ evalFalling (linearCoeff c) 1 v := by
  rw [linearCoeff_evalFalling]
  exact mul_nonneg hc (Nat.cast_nonneg _)

lemma linearCoeff_poissonExpect (c a b : ℝ) :
    poissonExpect (linearCoeff c) 1 (fun _ => a) (fun _ => b) = c * Real.log (b / a) := by
  unfold poissonExpect linearCoeff
  rw [sum_MultiIdx_one]
  simp

/-! ### Part 5: Proposition 4.1 (Parts (i) and (ii)) -/

/-- Packaged output of Proposition 4.1: a set `S` of primes `p = g u + 1` in `u ≡ a [MOD D]`
with eq. (4.1), small `A_p`, large divisor count, and (in (ii)) auxiliary prime `r` & root `t_r`. -/
structure WindowPrimes (x : ℝ) (g D a : ℕ) (α γ H₀ : ℝ) (isCaseII : Bool) (d₀ : ℕ) where
  S : Finset ℕ
  r : ℕ
  t_r : ℕ
  c_prop : ℝ
  hc_pos : 0 < c_prop
  hcard : c_prop * x / ((g : ℝ) * (D.totient : ℝ) * (r : ℝ) * Real.log x) ≤ (S.card : ℝ)
  hα_lt : α < γ / 2
  hH₀_ge : 40 ≤ H₀
  hH₀_lt : H₀ * γ < b0
  hr_spec : if isCaseII then
      r.Prime ∧ x ^ ((d₀ : ℝ) * γ) < (r : ℝ) ∧ (r : ℝ) ≤ x ^ (2 * (d₀ : ℝ) * γ) ∧
        t_r < r ∧ r ∣ t_r ^ 2 + 1
    else r = 1 ∧ t_r = 0
  hmem : ∀ p ∈ S,
    p.Prime ∧ (x + 1) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
    (∃ u : ℕ, p = g * u + 1 ∧ u ≡ a [MOD D]) ∧
    isSmooth (x ^ α) (p - 1) ∧
    (∀ ℓ : ℕ, ℓ.Prime → x ^ γ < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ p + 1) ∧
    (intervalPart x γ (H₀ * γ) (p + 1) : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
    (if isCaseII then 10 * d₀ ≤ divCount x (γ / 2) γ false p ∧ p % r = t_r
     else 100 ≤ divCount x (40 * γ) b0 false p)

/-- Helper: given a weighted prime lower bound `(3/4 - 1/100) V`, upper bounds `(≤ 0.05 V)` on
two nonnegative failure observables, square-divisor removal, and `p > x` removal, produce
`≥ (hα / 2) * x / (g * φ(D) * log x)` good primes in `u ≡ a [MOD D]`. -/
private lemma extract_good_primes_from_sieve
    (win : SmoothWindow) {α γ_min hα R₁ x : ℝ}
    (_hα0 : 0 < α) (_hγ_pos : 0 < γ_min) (hhα : 0 < hα) (_hR₁ : 0 < R₁)
    (hx100 : 100 ≤ x) (hxγ2 : 2 ≤ x ^ γ_min)
    (hlogR1_xa : (Real.log x) ^ R₁ ≤ x ^ α)
    (hsq_small : 2 * (x + 2) / x ^ γ_min * Real.log (x + 1) ≤
      (1 / 20 : ℝ) * (hα * x / ((Real.log x) ^ R₁)))
    (h1_small : Real.log (x + 1) ≤ (1 / 100 : ℝ) * (hα * x / ((Real.log x) ^ R₁)))
    {g D a : ℕ} (hg : 0 < g) (hD : 0 < D) (hgD_bd : ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁)
    (F₁ F₂ : ℕ → ℝ) (hF₁_nn : ∀ p, 0 ≤ F₁ p) (hF₂_nn : ∀ p, 0 ≤ F₂ p)
    (hlower : (3 / 4 - 1 / 100 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) ≤
      ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if u ≡ a [MOD D] ∧ (g * u + 1).Prime
        then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0)
    (hupper₁ : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if u ≡ a [MOD D] ∧ (g * u + 1).Prime
        then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) * F₁ (g * u + 1) else 0) ≤
      (1 / 20 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))))
    (hupper₂ : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if u ≡ a [MOD D] ∧ (g * u + 1).Prime
        then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) * F₂ (g * u + 1) else 0) ≤
      (1 / 20 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ)))) :
    let Ugood := (Finset.range (⌊x / g⌋₊ + 1)).filter (fun u =>
      u ≡ a [MOD D] ∧ (g * u + 1).Prime ∧ (x + 1) / 2 < ((g * u + 1 : ℕ) : ℝ) ∧
      ((g * u + 1 : ℕ) : ℝ) ≤ x ∧ isSmooth (x ^ α) (g * u) ∧
      (∀ ℓ : ℕ, ℓ.Prime → x ^ γ_min < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ g * u + 2) ∧
      F₁ (g * u + 1) < 1 ∧ F₂ (g * u + 1) < 1)
    (hα / 2) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) ≤ (Ugood.card : ℝ) := by
  intro Ugood
  set N := Finset.range (⌊x / g⌋₊ + 1)
  set V := hα * x / ((g : ℝ) * (D.totient : ℝ))
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hgφ_pos : 0 < (g : ℝ) * (D.totient : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD))
  have hgφ_le : (g : ℝ) * (D.totient : ℝ) ≤ (Real.log x) ^ R₁ := by
    have h1 : (g : ℝ) * (D.totient : ℝ) ≤ ((g * D : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left g (Nat.totient_le D)
    exact h1.trans hgD_bd
  have hV_ge : hα * x / (Real.log x) ^ R₁ ≤ V :=
    div_le_div_of_nonneg_left (mul_nonneg hhα.le hxpos.le) hgφ_pos hgφ_le
  have hg_smooth : ∀ ℓ ∈ g.primeFactors, (ℓ : ℝ) ≤ x ^ α := by
    intro ℓ hℓ
    have hℓg : (ℓ : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg (Nat.dvd_of_mem_primeFactors hℓ)
    have hg_le : (g : ℝ) ≤ ((g * D : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right g hD
    exact hℓg.trans (hg_le.trans (hgD_bd.trans hlogR1_xa))
  have hW_le1 : ∀ u : ℕ, smoothWeight win α x g u ≤ 1 := fun u => by
    unfold smoothWeight; split_ifs; exact win.le_one _; norm_num
  have hW_nn : ∀ u : ℕ, 0 ≤ smoothWeight win α x g u := fun u => by
    unfold smoothWeight; split_ifs; exact win.nonneg _; exact le_rfl
  have hgu_le_x1 : ∀ u ∈ N, ((g * u + 1 : ℕ) : ℝ) ≤ x + 1 := by
    intro u hu
    have hu_le : u ≤ ⌊x / g⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have h1 : (u : ℝ) ≤ x / (g : ℝ) := (by exact_mod_cast hu_le : (u : ℝ) ≤ (⌊x / g⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
    have h2 := (le_div_iff₀ (Nat.cast_pos.mpr hg)).mp h1
    push_cast; linarith
  -- Bound bad square-divisor terms: at most 2 * (x + 2) / x^{γ_min} values of u!
  let Bsq := N.filter (fun u => u ≡ a [MOD D] ∧ (g * u + 1).Prime ∧
    (∃ ℓ : ℕ, ℓ.Prime ∧ x ^ γ_min < (ℓ : ℝ) ∧ ℓ ^ 2 ∣ g * u + 2))
  have hsq_bad : (∑ u ∈ Bsq, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ)) ≤
      (1 / 20 : ℝ) * V := by
    have hmap : Bsq.image (fun u => g * u + 2) ⊆
        (Finset.Icc 1 (⌊x⌋₊ + 2)).filter
          (fun n => ∃ ℓ : ℕ, ℓ.Prime ∧ x ^ γ_min < (ℓ : ℝ) ∧ ℓ ^ 2 ∣ n) := by
      intro n hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨huN, _, _, hex⟩ := Finset.mem_filter.mp hu
      have hgu_le : g * u ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        have h1 := hgu_le_x1 u huN
        push_cast at h1 ⊢; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hex⟩
    have hinj : Set.InjOn (fun u => g * u + 2) (Bsq : Set ℕ) := by
      intro u₁ _ u₂ _ hEq
      dsimp only at hEq
      have h1 : g * u₁ = g * u₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hg h1
    have hcard_sq : (Bsq.card : ℝ) ≤ 2 * (x + 2) / x ^ γ_min := by
      calc (Bsq.card : ℝ)
          = ((Bsq.image (fun u => g * u + 2)).card : ℝ) := by
              exact_mod_cast (Finset.card_image_of_injOn hinj).symm
        _ ≤ (((Finset.Icc 1 (⌊x⌋₊ + 2)).filter
              (fun n => ∃ ℓ : ℕ, ℓ.Prime ∧ x ^ γ_min < (ℓ : ℝ) ∧ ℓ ^ 2 ∣ n)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hmap
        _ ≤ 2 * ((⌊x⌋₊ + 2 : ℕ) : ℝ) / x ^ γ_min := square_divisor_count_le (⌊x⌋₊ + 2) hxγ2
        _ ≤ 2 * (x + 2) / x ^ γ_min := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
              push_cast; linarith
    have hterm : ∀ u ∈ Bsq, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) ≤
        Real.log (x + 1) := by
      intro u hu
      have huN := (Finset.mem_filter.mp hu).1
      have hlog_le : Real.log ((g * u + 1 : ℕ) : ℝ) ≤ Real.log (x + 1) :=
        Real.log_le_log (by positivity) (hgu_le_x1 u huN)
      calc smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ)
          ≤ 1 * Real.log (x + 1) := mul_le_mul (hW_le1 u) hlog_le
            (Real.log_nonneg (by exact_mod_cast Nat.succ_pos (g * u))) zero_le_one
        _ = Real.log (x + 1) := one_mul _
    calc (∑ u ∈ Bsq, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ))
        ≤ ∑ _u ∈ Bsq, Real.log (x + 1) := Finset.sum_le_sum hterm
      _ = (Bsq.card : ℝ) * Real.log (x + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (x + 2) / x ^ γ_min) * Real.log (x + 1) := mul_le_mul_of_nonneg_right hcard_sq hlogx1_nn
      _ ≤ (1 / 20 : ℝ) * (hα * x / (Real.log x) ^ R₁) := hsq_small
      _ ≤ (1 / 20 : ℝ) * V := mul_le_mul_of_nonneg_left hV_ge (by norm_num)
  -- Bound the at most ONE integer `u` with `smoothWeight ≠ 0` and `x < g * u + 1`!
  let Bgt := N.filter (fun u => smoothWeight win α x g u ≠ 0 ∧ x < ((g * u + 1 : ℕ) : ℝ))
  have hgt_card : Bgt.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u₁ h₁ u₂ h₂ => ?_
    obtain ⟨_, hW1, hgt1⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, hW2, hgt2⟩ := Finset.mem_filter.mp h₂
    have hlt_x : ∀ u, smoothWeight win α x g u ≠ 0 → (g : ℝ) * (u : ℝ) < x := by
      intro u hW
      have hsupp : 1 / 2 < (g : ℝ) * (u : ℝ) / x ∧ (g : ℝ) * (u : ℝ) / x < 1 := by
        by_contra hnot; apply hW; unfold smoothWeight; split_ifs
        · exact smoothWindow_eq_zero_of_not_Ioo win hnot
        · rfl
      exact (div_lt_one hxpos).mp hsupp.2
    have hlt1 := hlt_x u₁ hW1
    have hlt2 := hlt_x u₂ hW2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hstep : g * u₁ + 1 ≤ g * u₂ := by
        have : g * (u₁ + 1) ≤ g * u₂ := Nat.mul_le_mul_left g hlt
        nlinarith
      have hstepR : ((g * u₁ + 1 : ℕ) : ℝ) ≤ (g : ℝ) * (u₂ : ℝ) := by exact_mod_cast hstep
      linarith
    · have hstep : g * u₂ + 1 ≤ g * u₁ := by
        have : g * (u₂ + 1) ≤ g * u₁ := Nat.mul_le_mul_left g hlt
        nlinarith
      have hstepR : ((g * u₂ + 1 : ℕ) : ℝ) ≤ (g : ℝ) * (u₁ : ℝ) := by exact_mod_cast hstep
      linarith
  have hgt_bad : (∑ u ∈ Bgt, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ)) ≤
      (1 / 100 : ℝ) * V := by
    have hterm : ∀ u ∈ Bgt, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) ≤
        Real.log (x + 1) := by
      intro u hu
      have huN := (Finset.mem_filter.mp hu).1
      calc smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ)
          ≤ 1 * Real.log (x + 1) := mul_le_mul (hW_le1 u)
            (Real.log_le_log (by positivity) (hgu_le_x1 u huN))
            (Real.log_nonneg (by exact_mod_cast Nat.succ_pos (g * u))) zero_le_one
        _ = Real.log (x + 1) := one_mul _
    calc (∑ u ∈ Bgt, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ))
        ≤ ∑ _u ∈ Bgt, Real.log (x + 1) := Finset.sum_le_sum hterm
      _ = (Bgt.card : ℝ) * Real.log (x + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Real.log (x + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt_card) hlogx1_nn
      _ = Real.log (x + 1) := one_mul _
      _ ≤ (1 / 100 : ℝ) * (hα * x / (Real.log x) ^ R₁) := h1_small
      _ ≤ (1 / 100 : ℝ) * V := mul_le_mul_of_nonneg_left hV_ge (by norm_num)
  -- Pointwise decomposition on u ∈ N!
  set w : ℕ → ℝ := fun u =>
    if u ≡ a [MOD D] ∧ (g * u + 1).Prime
    then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0
  have hw_nn : ∀ u, 0 ≤ w u := fun u => by
    dsimp only [w]; split_ifs
    · exact mul_nonneg (hW_nn u) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos (g * u)))
    · exact le_rfl
  have hpoint : ∀ u ∈ N,
      w u ≤ (if u ∈ Ugood then Real.log x else 0) +
        (if u ∈ Bgt then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) +
        (if u ∈ Bsq then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) +
        w u * F₁ (g * u + 1) + w u * F₂ (g * u + 1) := by
    intro u hu
    have h1_nn : 0 ≤ if u ∈ Ugood then Real.log x else 0 := by split_ifs; exact hlogx.le; exact le_rfl
    have h2_nn : 0 ≤ if u ∈ Bgt then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0 := by
      split_ifs; exact mul_nonneg (hW_nn u) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)); exact le_rfl
    have h3_nn : 0 ≤ if u ∈ Bsq then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0 := by
      split_ifs; exact mul_nonneg (hW_nn u) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)); exact le_rfl
    have h4_nn : 0 ≤ w u * F₁ (g * u + 1) := mul_nonneg (hw_nn u) (hF₁_nn _)
    have h5_nn : 0 ≤ w u * F₂ (g * u + 1) := mul_nonneg (hw_nn u) (hF₂_nn _)
    by_cases hcond : u ≡ a [MOD D] ∧ (g * u + 1).Prime
    · by_cases hW0 : smoothWeight win α x g u = 0
      · have hw0 : w u = 0 := by simp [w, hcond, hW0]
        linarith only [hw0, h1_nn, h2_nn, h3_nn, h4_nn, h5_nn]
      · have hsm_u : isSmooth (x ^ α) u := by
          by_contra hnot; apply hW0; simp [smoothWeight, hnot]
        have hsupp : 1 / 2 < (g : ℝ) * (u : ℝ) / x ∧ (g : ℝ) * (u : ℝ) / x < 1 := by
          by_contra hnot; apply hW0; unfold smoothWeight; rw [if_pos hsm_u]
          exact smoothWindow_eq_zero_of_not_Ioo win hnot
        have hlo : (x + 1) / 2 < ((g * u + 1 : ℕ) : ℝ) := by
          have h1 := (lt_div_iff₀ hxpos).mp hsupp.1
          push_cast; linarith
        have hsm_gu : isSmooth (x ^ α) (g * u) := by
          refine ⟨Nat.mul_pos hg hsm_u.1, fun ℓ hℓ => ?_⟩
          rw [Nat.primeFactors_mul hg.ne' hsm_u.1.ne', Finset.mem_union] at hℓ
          rcases hℓ with hℓg | hℓu
          · exact hg_smooth ℓ hℓg
          · exact hsm_u.2 ℓ hℓu
        by_cases hle_x : ((g * u + 1 : ℕ) : ℝ) ≤ x
        · by_cases hsq : ∀ ℓ : ℕ, ℓ.Prime → x ^ γ_min < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ g * u + 2
          · by_cases hF1 : F₁ (g * u + 1) < 1
            · by_cases hF2 : F₂ (g * u + 1) < 1
              · have hu_good : u ∈ Ugood :=
                  Finset.mem_filter.mpr ⟨hu, hcond.1, hcond.2, hlo, hle_x, hsm_gu, hsq, hF1, hF2⟩
                have hw_le : w u ≤ Real.log x := by
                  simp only [w, hcond, and_self, ↓reduceIte]
                  calc smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ)
                      ≤ 1 * Real.log x := mul_le_mul (hW_le1 u) (Real.log_le_log (by positivity) hle_x)
                        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)) zero_le_one
                    _ = Real.log x := one_mul _
                rw [if_pos hu_good]
                linarith only [hw_le, h2_nn, h3_nn, h4_nn, h5_nn]
              · push Not at hF2
                have hw_le : w u ≤ w u * F₂ (g * u + 1) := by
                  simpa only [mul_one] using mul_le_mul_of_nonneg_left hF2 (hw_nn u)
                linarith only [hw_le, h1_nn, h2_nn, h3_nn, h4_nn]
            · push Not at hF1
              have hw_le : w u ≤ w u * F₁ (g * u + 1) := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left hF1 (hw_nn u)
              linarith only [hw_le, h1_nn, h2_nn, h3_nn, h5_nn]
          · push Not at hsq
            have hu_sq : u ∈ Bsq := Finset.mem_filter.mpr ⟨hu, hcond.1, hcond.2, hsq⟩
            have hw_eq : w u = smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) := by
              simp [w, hcond]
            rw [if_pos hu_sq]
            linarith only [hw_eq, h1_nn, h2_nn, h4_nn, h5_nn]
        · push Not at hle_x
          have hu_gt : u ∈ Bgt := Finset.mem_filter.mpr ⟨hu, hW0, hle_x⟩
          have hw_eq : w u = smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) := by
            simp [w, hcond]
          rw [if_pos hu_gt]
          linarith only [hw_eq, h1_nn, h3_nn, h4_nn, h5_nn]
    · have hw0 : w u = 0 := by simp [w, hcond]
      linarith only [hw0, h1_nn, h2_nn, h3_nn, h4_nn, h5_nn]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hsum
  have hsum_good : (∑ u ∈ N, if u ∈ Ugood then Real.log x else 0) = (Ugood.card : ℝ) * Real.log x := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul]
  have hsum_gt : (∑ u ∈ N, if u ∈ Bgt then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) =
      ∑ u ∈ Bgt, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hsum_sq : (∑ u ∈ N, if u ∈ Bsq then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) =
      ∑ u ∈ Bsq, smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hsum_F1 : (∑ u ∈ N, w u * F₁ (g * u + 1)) =
      ∑ u ∈ N, if u ≡ a [MOD D] ∧ (g * u + 1).Prime
        then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) * F₁ (g * u + 1) else 0 :=
    Finset.sum_congr rfl fun u _ => by dsimp only [w]; split_ifs <;> ring
  have hsum_F2 : (∑ u ∈ N, w u * F₂ (g * u + 1)) =
      ∑ u ∈ N, if u ≡ a [MOD D] ∧ (g * u + 1).Prime
        then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) * F₂ (g * u + 1) else 0 :=
    Finset.sum_congr rfl fun u _ => by dsimp only [w]; split_ifs <;> ring
  rw [hsum_good, hsum_gt, hsum_sq, hsum_F1, hsum_F2] at hsum
  have hV_half : (1 / 2 : ℝ) * V ≤ (Ugood.card : ℝ) * Real.log x := by
    have hV_pos : 0 < V := div_pos (mul_pos hhα hxpos) hgφ_pos
    linarith only [hlower, hsum, hgt_bad, hsq_bad, hupper₁, hupper₂, hV_pos]
  rw [show (hα / 2) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) = ((1 / 2 : ℝ) * V) / Real.log x by
    dsimp only [V]; ring, div_le_iff₀ hlogx]
  exact hV_half

/-- **Proposition 4.1(i)**: fixed exponent `γ = γ₀ = 10⁻¹⁰⁰`, `α = γ₀/4`, `H₀ = 40`, `r = 1`.
Given any progression `u ≡ a [MOD D]` satisfying the Lemma 3.3 lower bound `(3/4 - 1/100) V`,
for all sufficiently large `x` produces `≥ (h_α / 2) x / (g φ(D) log x)` primes satisfying
eq. (4.1), `A_p ≤ x^(1/8)`, and at least `100` distinct prime divisors of `p + 1` in `(x^{40 γ₀}, x^{b₀}]`. -/
theorem prop_windows_i
    (hSmooth : HasSmoothMass) (hPM : HasPNTAndMertens)
    (win : SmoothWindow) {R₁ : ℝ} (hR₁ : 0 < R₁) :
    let α := gamma0 / 4
    have hα0 : 0 < α := by dsimp only [α]; have := gamma0_pos; linarith
    have hα1 : α < 1 := by
      dsimp only [α]; unfold gamma0; rw [zpow_neg]
      have : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
      have : ((10 : ℝ) ^ (100 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    let hα := dickmanConst hSmooth hα0 hα1 win hR₁
    ∃ c_w : ℝ, 0 < c_w ∧ ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ g D a : ℕ, 0 < g → 0 < D → 30 ∣ D → g.primeFactors ⊆ D.primeFactors →
          ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ → Nat.Coprime a D →
          ((3 / 4 - 1 / 100 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) ≤
            ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
              if u ≡ a [MOD D] ∧ (g * u + 1).Prime
              then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) →
          ∃ wp : WindowPrimes x g D a α gamma0 40 false 0, c_w ≤ wp.c_prop := by
  intro α hα0 hα1 hα
  have hγ0_pos : 0 < gamma0 := gamma0_pos
  have h40γ_lt_b0 : 40 * gamma0 < b0 := by
    unfold gamma0 b0; rw [zpow_neg]
    have : (10 : ℝ) ^ (6 : ℕ) ≤ (10 : ℝ) ^ (100 : ℕ) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 40 * ((10 : ℝ) ^ (100 : ℕ))⁻¹ ≤ 40 * ((10 : ℝ) ^ (6 : ℕ))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) this) (by norm_num)
    norm_num at h1 ⊢
  -- Apply Lemma 3.4 for the 8th-moment polynomial on (x^{40 γ₀}, x^{b₀}]
  set μ₀ := Real.log (b0 / (40 * gamma0))
  have ⟨hμ_lo, hμ_hi⟩ := gamma0_log_bounds
  have hE1_lt : poissonExpect (eighthCoeff μ₀) 8 (fun _ : Fin 1 => 40 * gamma0) (fun _ => b0) < 1 / 100000 := by
    rw [eighthCoeff_poissonExpect]
    exact eighthCoeff_cert_217_218 hμ_lo hμ_hi
  have hlem1 := lem_sieve_upper_bound hSmooth hPM win hα0 hα1 hR₁
    (show α < b0 by dsimp only [α]; linarith) (show b0 ≤ 1 / 10000 by unfold b0; norm_num)
    (m := 1) (deg := 8) (fun _ => 40 * gamma0) (fun _ => b0) (fun _ => false)
    (fun _ => ⟨by dsimp only [α]; linarith, h40γ_lt_b0, le_rfl⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by unfold b0; norm_num)
    (eighthCoeff μ₀) (eighthCoeff_nonneg μ₀)
  have hhα : 0 < hα := hlem1.1
  obtain ⟨x₁, hx₁, hS1⟩ := hlem1.2 (1 / 100 : ℝ) (by norm_num)
  -- Apply Lemma 3.4 for the linear polynomial 320 γ₀ B'(p) on (x^{γ₀}, x^{40 γ₀}]
  have hE2_lt : poissonExpect (linearCoeff (8 * 40 * gamma0)) 1
      (fun _ : Fin 1 => gamma0) (fun _ => 40 * gamma0) < 1 / 100000 := by
    rw [linearCoeff_poissonExpect, mul_div_cancel_right₀ _ hγ0_pos.ne']
    have hlog40 : Real.log 40 ≤ 40 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)).trans (by norm_num)
    have hγ_tiny : gamma0 ≤ (10 : ℝ) ^ (-10 : ℤ) := by
      unfold gamma0
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h1 : 8 * 40 * gamma0 * Real.log 40 ≤ 8 * 40 * (10 : ℝ) ^ (-10 : ℤ) * 40 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hγ_tiny (by norm_num)) hlog40
        (Real.log_nonneg (by norm_num)) (by positivity)
    norm_num at h1 ⊢; linarith
  obtain ⟨x₂, hx₂, hS2⟩ := (lem_sieve_upper_bound hSmooth hPM win hα0 hα1 hR₁
    (show α < 40 * gamma0 by dsimp only [α]; linarith)
    (show 40 * gamma0 ≤ 1 / 10000 by unfold b0 at h40γ_lt_b0; linarith)
    (m := 1) (deg := 1) (fun _ => gamma0) (fun _ => 40 * gamma0) (fun _ => false)
    (fun _ => ⟨by dsimp only [α]; linarith, by linarith, le_rfl⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by unfold b0 at h40γ_lt_b0; push_cast; linarith)
    (linearCoeff (8 * 40 * gamma0)) (linearCoeff_nonneg (by positivity))).2 (1 / 100 : ℝ) (by norm_num)
  -- Choose x₀ large enough for the elementary log-vs-power inequalities
  let K_α : ℝ := (R₁ / (α / 2)) ^ R₁ + 1
  let K_sq : ℝ := 160 / hα * ((R₁ + 1) / (gamma0 / 2)) ^ (R₁ + 1) + 1
  let x₀ : ℝ := max (max (max x₁ x₂) (max 100 ((2 : ℝ) ^ (1 / gamma0))))
    (max (K_α ^ (2 / α)) (K_sq ^ (2 / gamma0)))
  refine ⟨hα / 2, by linarith, x₀, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _), fun x hx g D a hg hD h30D hgD hgD_bd haD hlow => ?_⟩
  have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx)
  have hx2 : x₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx)
  have hx100 : 100 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at this
  have hxγ2 : 2 ≤ x ^ gamma0 := by
    have h1 : (2 : ℝ) ^ (1 / gamma0) ≤ x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / gamma0)) ^ gamma0 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ0_pos.ne', Real.rpow_one]
      _ ≤ x ^ gamma0 := Real.rpow_le_rpow (by positivity) h1 hγ0_pos.le
  have hlogR1_xa : (Real.log x) ^ R₁ ≤ x ^ α := by
    have hK_le : K_α ≤ x ^ (α / 2) := by
      have h1 : K_α ^ (2 / α) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      have hKp : 0 < K_α := by dsimp only [K_α]; positivity
      calc K_α = (K_α ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul hKp.le, show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one]
        _ ≤ x ^ (α / 2) := Real.rpow_le_rpow (by positivity) h1 (by linarith)
    calc (Real.log x) ^ R₁
        ≤ (R₁ / (α / 2)) ^ R₁ * x ^ (α / 2) := log_rpow_le_rpow (by linarith) hR₁ (by linarith)
      _ ≤ K_α * x ^ (α / 2) := mul_le_mul_of_nonneg_right (by dsimp only [K_α]; linarith) (by positivity)
      _ ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = x ^ α := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hsq_small : 2 * (x + 2) / x ^ gamma0 * Real.log (x + 1) ≤
      (1 / 20 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) := by
    have hK_le : K_sq ≤ x ^ (gamma0 / 2) := by
      have h1 : K_sq ^ (2 / gamma0) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      have hKp : 0 < K_sq := by dsimp only [K_sq]; positivity
      calc K_sq = (K_sq ^ (2 / gamma0)) ^ (gamma0 / 2) := by
            rw [← Real.rpow_mul hKp.le, show (2 / gamma0) * (gamma0 / 2) = 1 by field_simp [hγ0_pos.ne'], Real.rpow_one]
        _ ≤ x ^ (gamma0 / 2) := Real.rpow_le_rpow (by positivity) h1 (by linarith)
    have hlogx1 : Real.log (x + 1) ≤ 2 * Real.log x := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hxpos)
      rw [Real.log_div (by linarith) hxpos.ne'] at h1
      have h2 : (x + 1) / x - 1 = 1 / x := by field_simp [hxpos.ne']; ring
      have h3 : 1 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
      linarith
    have hlog_pow : Real.log x * (Real.log x) ^ R₁ ≤
        ((R₁ + 1) / (gamma0 / 2)) ^ (R₁ + 1) * x ^ (gamma0 / 2) := by
      have heq : Real.log x * (Real.log x) ^ R₁ = (Real.log x) ^ (R₁ + 1) := by
        rw [← Real.rpow_one_add' hlogx_pos.le (by linarith)]; congr 1; ring
      rw [heq]
      exact log_rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hden_pos : 0 < (Real.log x) ^ R₁ := Real.rpow_pos_of_pos hlogx_pos R₁
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    calc 2 * (x + 2) / x ^ gamma0 * Real.log (x + 1) * (Real.log x) ^ R₁
        ≤ 2 * (2 * x) / x ^ gamma0 * (2 * Real.log x) * (Real.log x) ^ R₁ := by
          have h1 : 2 * (x + 2) / x ^ gamma0 ≤ 2 * (2 * x) / x ^ gamma0 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hlogx1 (Real.log_nonneg (by linarith)) (by positivity)) hden_pos.le
      _ = 8 * x / x ^ gamma0 * (Real.log x * (Real.log x) ^ R₁) := by ring
      _ ≤ 8 * x / x ^ gamma0 * (((R₁ + 1) / (gamma0 / 2)) ^ (R₁ + 1) * x ^ (gamma0 / 2)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = (1 / 20 : ℝ) * hα * x * ((160 / hα * ((R₁ + 1) / (gamma0 / 2)) ^ (R₁ + 1)) * x ^ (gamma0 / 2) / x ^ gamma0) := by
          field_simp [hhα.ne']; ring
      _ ≤ (1 / 20 : ℝ) * hα * x * (K_sq * x ^ (gamma0 / 2) / x ^ gamma0) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [K_sq]; linarith) (by positivity)) (by positivity))
            (by positivity)
      _ ≤ (1 / 20 : ℝ) * hα * x * (x ^ (gamma0 / 2) * x ^ (gamma0 / 2) / x ^ gamma0) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (by positivity)) (by positivity)) (by positivity)
      _ = (1 / 20 : ℝ) * (hα * x) := by
          have hmul : x ^ (gamma0 / 2) * x ^ (gamma0 / 2) = x ^ gamma0 := by
            rw [← Real.rpow_add hxpos]; congr 1; ring
          rw [hmul, div_self (Real.rpow_pos_of_pos hxpos gamma0).ne', mul_one]; ring
  have h1_small : Real.log (x + 1) ≤ (1 / 100 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) := by
    have h1 : 5 ≤ 2 * (x + 2) / x ^ gamma0 := by
      have hγ_le : x ^ gamma0 ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold b0 at h40γ_lt_b0; linarith)
      have hx_half : 5 * x ^ (1 / 2 : ℝ) ≤ 2 * (x + 2) := by
        have hsq1 : (5 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
          have : (25 : ℝ) ≤ 4 * x := by linarith
          have h2 : (5 : ℝ) = Real.sqrt 25 := by
            rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have h3 : 2 * x ^ (1 / 2 : ℝ) = Real.sqrt (4 * x) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_eq_rpow]
          rw [h2, h3]; exact Real.sqrt_le_sqrt this
        have hmul := mul_le_mul_of_nonneg_right hsq1 (Real.rpow_nonneg hxpos.le (1 / 2 : ℝ))
        have hrr : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hxpos gamma0)]
      nlinarith
    have h2 : 5 * Real.log (x + 1) ≤ (1 / 20 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) :=
      (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by linarith))).trans hsq_small
    linarith
  have hU1 := hS1 x hx1 g D a hg hD h30D hgD hgD_bd haD
  have hU2 := hS2 x hx2 g D a hg hD h30D hgD hgD_bd haD
  have hV_pos : 0 < hα * x / ((g : ℝ) * (D.totient : ℝ)) :=
    div_pos (mul_pos hhα hxpos) (mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)))
  have hU1' : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
      if u ≡ a [MOD D] ∧ (g * u + 1).Prime
      then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) *
        evalFalling (eighthCoeff μ₀) 8 (Bvec x (fun _ => 40 * gamma0) (fun _ => b0) (fun _ => false) (g * u + 1))
      else 0) ≤ (1 / 20 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) :=
    hU1.trans (mul_le_mul_of_nonneg_right (by linarith) hV_pos.le)
  have hU2' : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
      if u ≡ a [MOD D] ∧ (g * u + 1).Prime
      then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) *
        evalFalling (linearCoeff (8 * 40 * gamma0)) 1 (Bvec x (fun _ => gamma0) (fun _ => 40 * gamma0) (fun _ => false) (g * u + 1))
      else 0) ≤ (1 / 20 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) :=
    hU2.trans (mul_le_mul_of_nonneg_right (by linarith) hV_pos.le)
  have hgood := extract_good_primes_from_sieve win hα0 hγ0_pos hhα hR₁ hx100 hxγ2
    hlogR1_xa hsq_small h1_small hg hD hgD_bd
    (fun p => evalFalling (eighthCoeff μ₀) 8 (Bvec x (fun _ => 40 * gamma0) (fun _ => b0) (fun _ => false) p))
    (fun p => evalFalling (linearCoeff (8 * 40 * gamma0)) 1 (Bvec x (fun _ => gamma0) (fun _ => 40 * gamma0) (fun _ => false) p))
    (fun p => eighthCoeff_nonneg μ₀ _)
    (fun p => linearCoeff_nonneg (by positivity) _)
    hlow hU1' hU2'
  set Ugood := (Finset.range (⌊x / g⌋₊ + 1)).filter (fun u =>
    u ≡ a [MOD D] ∧ (g * u + 1).Prime ∧ (x + 1) / 2 < ((g * u + 1 : ℕ) : ℝ) ∧
    ((g * u + 1 : ℕ) : ℝ) ≤ x ∧ isSmooth (x ^ α) (g * u) ∧
    (∀ ℓ : ℕ, ℓ.Prime → x ^ gamma0 < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ g * u + 2) ∧
    evalFalling (eighthCoeff μ₀) 8 (Bvec x (fun _ => 40 * gamma0) (fun _ => b0) (fun _ => false) (g * u + 1)) < 1 ∧
    evalFalling (linearCoeff (8 * 40 * gamma0)) 1 (Bvec x (fun _ => gamma0) (fun _ => 40 * gamma0) (fun _ => false) (g * u + 1)) < 1)
  have hinj : Set.InjOn (fun u => g * u + 1) (Ugood : Set ℕ) := fun u₁ _ u₂ _ hEq => by
    dsimp only at hEq
    exact Nat.eq_of_mul_eq_mul_left hg (by omega)
  refine ⟨{
    S := Ugood.image (fun u => g * u + 1)
    r := 1
    t_r := 0
    c_prop := hα / 2
    hc_pos := by linarith
    hcard := by
      rw [Finset.card_image_of_injOn hinj, Nat.cast_one, mul_one]
      exact hgood
    hα_lt := by dsimp only [α]; linarith
    hH₀_ge := le_rfl
    hH₀_lt := h40γ_lt_b0
    hr_spec := ⟨rfl, rfl⟩
    hmem := fun p hp => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, hua, hpr, hlo, hhi, hsm, hsq, hF1, hF2⟩ := Finset.mem_filter.mp hu
      refine ⟨hpr, hlo, hhi, ⟨u, rfl, hua⟩, by simpa using hsm, by simpa [add_assoc] using hsq, ?_, ?_⟩
      · by_contra hbig; push Not at hbig
        have hmaj := large_Ap_majorant (by linarith) le_rfl le_rfl (by norm_num : (0 : ℝ) < 40)
          (by simpa [add_assoc] using hsq) hbig
        rw [linearCoeff_evalFalling] at hF2
        dsimp only [Bvec] at hF2
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hlt; push Not at hlt
        have hmaj := eighthCoeff_majorizes_lt_100 (by linarith : (100 : ℝ) < μ₀)
          (v := Bvec x (fun _ => 40 * gamma0) (fun _ => b0) (fun _ => false) (g * u + 1)) hlt
        linarith
  }, le_rfl⟩

/-- Shared elementary log-vs-power thresholds for Proposition 4.1(i) and (ii). -/
private lemma window_analytic_thresholds
    {α γ_lo R₁ hα x : ℝ} (hα0 : 0 < α) (hγ_lo : 0 < γ_lo) (hγ_le : γ_lo ≤ 1 / 2)
    (hhα : 0 < hα) (hR₁ : 0 < R₁)
    (hx100 : 100 ≤ x)
    (hx_Kα : ((R₁ / (α / 2)) ^ R₁ + 1) ^ (2 / α) ≤ x)
    (hx_Ksq : (160 / hα * ((R₁ + 1) / (γ_lo / 2)) ^ (R₁ + 1) + 1) ^ (2 / γ_lo) ≤ x) :
    (Real.log x) ^ R₁ ≤ x ^ α ∧
    2 * (x + 2) / x ^ γ_lo * Real.log (x + 1) ≤ (1 / 20 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) ∧
    Real.log (x + 1) ≤ (1 / 100 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at this
  set K_α : ℝ := (R₁ / (α / 2)) ^ R₁ + 1
  set K_sq : ℝ := 160 / hα * ((R₁ + 1) / (γ_lo / 2)) ^ (R₁ + 1) + 1
  have hlogR1_xa : (Real.log x) ^ R₁ ≤ x ^ α := by
    have hK_le : K_α ≤ x ^ (α / 2) := by
      have hKp : 0 < K_α := by dsimp only [K_α]; positivity
      calc K_α = (K_α ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul hKp.le, show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one]
        _ ≤ x ^ (α / 2) := Real.rpow_le_rpow (by positivity) hx_Kα (by linarith only [hα0])
    calc (Real.log x) ^ R₁
        ≤ (R₁ / (α / 2)) ^ R₁ * x ^ (α / 2) := log_rpow_le_rpow (by linarith only [hx100]) hR₁ (by linarith only [hα0])
      _ ≤ K_α * x ^ (α / 2) := mul_le_mul_of_nonneg_right (by dsimp only [K_α]; linarith) (by positivity)
      _ ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = x ^ α := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hsq_small : 2 * (x + 2) / x ^ γ_lo * Real.log (x + 1) ≤
      (1 / 20 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) := by
    have hK_le : K_sq ≤ x ^ (γ_lo / 2) := by
      have hKp : 0 < K_sq := by dsimp only [K_sq]; positivity
      calc K_sq = (K_sq ^ (2 / γ_lo)) ^ (γ_lo / 2) := by
            rw [← Real.rpow_mul hKp.le, show (2 / γ_lo) * (γ_lo / 2) = 1 by field_simp [hγ_lo.ne'], Real.rpow_one]
        _ ≤ x ^ (γ_lo / 2) := Real.rpow_le_rpow (by positivity) hx_Ksq (by linarith only [hγ_lo])
    have hlogx1 : Real.log (x + 1) ≤ 2 * Real.log x := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hx100] : 0 < x + 1) hxpos)
      rw [Real.log_div (by linarith only [hx100]) hxpos.ne'] at h1
      have h2 : (x + 1) / x - 1 = 1 / x := by field_simp [hxpos.ne']; ring
      have h3 : 1 / x ≤ 1 := (div_le_one hxpos).mpr (by linarith only [hx100])
      linarith only [h1, h2, h3, hlogx_ge1]
    have hlog_pow : Real.log x * (Real.log x) ^ R₁ ≤
        ((R₁ + 1) / (γ_lo / 2)) ^ (R₁ + 1) * x ^ (γ_lo / 2) := by
      have heq : Real.log x * (Real.log x) ^ R₁ = (Real.log x) ^ (R₁ + 1) := by
        rw [← Real.rpow_one_add' hlogx_pos.le (by linarith only [hR₁])]; congr 1; ring
      rw [heq]
      exact log_rpow_le_rpow (by linarith only [hx100]) (by linarith only [hR₁]) (by linarith only [hγ_lo])
    have hden_pos : 0 < (Real.log x) ^ R₁ := Real.rpow_pos_of_pos hlogx_pos R₁
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    calc 2 * (x + 2) / x ^ γ_lo * Real.log (x + 1) * (Real.log x) ^ R₁
        ≤ 2 * (2 * x) / x ^ γ_lo * (2 * Real.log x) * (Real.log x) ^ R₁ := by
          have h1 : 2 * (x + 2) / x ^ γ_lo ≤ 2 * (2 * x) / x ^ γ_lo :=
            div_le_div_of_nonneg_right (by linarith only [hx100]) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hlogx1 (Real.log_nonneg (by linarith only [hx100])) (by positivity)) hden_pos.le
      _ = 8 * x / x ^ γ_lo * (Real.log x * (Real.log x) ^ R₁) := by ring
      _ ≤ 8 * x / x ^ γ_lo * (((R₁ + 1) / (γ_lo / 2)) ^ (R₁ + 1) * x ^ (γ_lo / 2)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = (1 / 20 : ℝ) * hα * x * ((160 / hα * ((R₁ + 1) / (γ_lo / 2)) ^ (R₁ + 1)) * x ^ (γ_lo / 2) / x ^ γ_lo) := by
          field_simp [hhα.ne']; ring
      _ ≤ (1 / 20 : ℝ) * hα * x * (K_sq * x ^ (γ_lo / 2) / x ^ γ_lo) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [K_sq]; linarith) (by positivity)) (by positivity))
            (by positivity)
      _ ≤ (1 / 20 : ℝ) * hα * x * (x ^ (γ_lo / 2) * x ^ (γ_lo / 2) / x ^ γ_lo) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (by positivity)) (by positivity)) (by positivity)
      _ = (1 / 20 : ℝ) * (hα * x) := by
          have hmul : x ^ (γ_lo / 2) * x ^ (γ_lo / 2) = x ^ γ_lo := by
            rw [← Real.rpow_add hxpos]; congr 1; ring
          rw [hmul, div_self (Real.rpow_pos_of_pos hxpos γ_lo).ne', mul_one]; ring
  have h1_small : Real.log (x + 1) ≤ (1 / 100 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) := by
    have h1 : 5 ≤ 2 * (x + 2) / x ^ γ_lo := by
      have hγ_le' : x ^ γ_lo ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hγ_le
      have hx_half : 5 * x ^ (1 / 2 : ℝ) ≤ 2 * (x + 2) := by
        have hsq1 : (5 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
          have h25 : (25 : ℝ) ≤ 4 * x := by linarith only [hx100]
          have h2 : (5 : ℝ) = Real.sqrt 25 := by
            rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have h3 : 2 * x ^ (1 / 2 : ℝ) = Real.sqrt (4 * x) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_eq_rpow]
          rw [h2, h3]; exact Real.sqrt_le_sqrt h25
        have hmul := mul_le_mul_of_nonneg_right hsq1 (Real.rpow_nonneg hxpos.le (1 / 2 : ℝ))
        have hrr : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith only [hmul, hrr]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hxpos γ_lo)]
      nlinarith only [hγ_le', hx_half]
    have h2 : 5 * Real.log (x + 1) ≤ (1 / 20 : ℝ) * (hα * x / ((Real.log x) ^ R₁)) :=
      (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by linarith only [hx100]))).trans hsq_small
    linarith only [h2]
  exact ⟨hlogR1_xa, hsq_small, h1_small⟩

/-- Helper for Proposition 4.1(ii): given the extracted prime set `S_all` with
`multiScaleCoeff` and `linearCoeff` both `< 1`, pigeonholes over scales `i : Fin N`,
selects the modulus `r` and root `t_r` via `select_modulus` + Mertens, and constructs
`WindowPrimes`. -/
private lemma prop_windows_ii_select_r
    {x α γ_min γ₁ hα cM C₂ : ℝ} {g D a d₀ N : ℕ} {γ_scale : Fin N → ℝ}
    (hd₀ : 40 < d₀) (hN_pos : 0 < N)
    (hγ_min_pos : 0 < γ_min) (hhα : 0 < hα) (hC₂ : 0 < C₂)
    (hx100 : 100 ≤ x) (hg : 0 < g) (hD : 0 < D)
    (hγ_bounds : ∀ i : Fin N, γ_min ≤ γ_scale i ∧ γ_scale i ≤ γ₁)
    (hscale_ok : ∀ i : Fin N, α < γ_scale i / 2 ∧ (4 * (d₀ : ℝ)) * γ_scale i < b0)
    (hM2 : ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log y) + cM)| ≤ C₂ / Real.log y)
    (hxM : max (3 ^ (1 / ((d₀ : ℝ) * γ_min))) (Real.exp (2 * C₂ / ((d₀ : ℝ) * γ_min))) ≤ x)
    (S_all : Finset ℕ)
    (hS_all_card : (hα / 2) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) ≤ (S_all.card : ℝ))
    (hS_all_mem : ∀ p ∈ S_all,
      p.Prime ∧ (x + 1) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
      (∃ u : ℕ, p = g * u + 1 ∧ u ≡ a [MOD D]) ∧
      isSmooth (x ^ α) (p - 1) ∧
      (∀ ℓ : ℕ, ℓ.Prime → x ^ γ_min < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ p + 1) ∧
      (∃ i : Fin N,
        10 * d₀ ≤ divCount x (γ_scale i / 2) (γ_scale i) false p ∧
        1 ≤ divCount x ((d₀ : ℝ) * γ_scale i) (2 * (d₀ : ℝ) * γ_scale i) true p) ∧
      evalFalling (linearCoeff (8 * (4 * (d₀ : ℝ)) * γ₁)) 1
        (Bvec x (fun _ => γ_min) (fun _ => (4 * (d₀ : ℝ)) * γ₁) (fun _ => false) p) < 1) :
    ∃ i₀ : Fin N, ∃ wp : WindowPrimes x g D a α (γ_scale i₀) (4 * (d₀ : ℝ)) true d₀,
      hα / (8 * (N : ℝ)) ≤ wp.c_prop := by
  set K : ℕ := 10 * d₀
  set H₀ : ℝ := 4 * (d₀ : ℝ)
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have hd₀_ge41 : (41 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hH₀_ge : 40 ≤ H₀ := by dsimp only [H₀]; linarith only [hd₀_ge41]
  have hH₀_pos : 0 < H₀ := by linarith only [hH₀_ge]
  let S_i : Fin N → Finset ℕ := fun i =>
    S_all.filter (fun p =>
      K ≤ divCount x (γ_scale i / 2) (γ_scale i) false p ∧
      1 ≤ divCount x ((d₀ : ℝ) * γ_scale i) (2 * (d₀ : ℝ) * γ_scale i) true p)
  have hsum_Si : (S_all.card : ℝ) ≤ ∑ i : Fin N, ((S_i i).card : ℝ) := by
    have hsub : S_all ⊆ Finset.univ.biUnion S_i := fun p hp => by
      obtain ⟨i, hi⟩ := (hS_all_mem p hp).2.2.2.2.2.2.1
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
    have hnat : S_all.card ≤ ∑ i : Fin N, (S_i i).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (S_all.card : ℝ) ≤ ((∑ i : Fin N, (S_i i).card : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ∑ i : Fin N, ((S_i i).card : ℝ) := by push_cast; rfl
  obtain ⟨i₀, _, hi₀_ge⟩ := exists_ge_of_sum_ge (Finset.univ : Finset (Fin N))
    ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ (fun i => ((S_i i).card : ℝ)) ((S_all.card : ℝ) / (N : ℝ))
    (by
      rw [Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
      exact hsum_Si)
  have hS1_card : (hα / (2 * (N : ℝ))) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) ≤ ((S_i i₀).card : ℝ) := by
    have h1 : (hα / 2) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) / (N : ℝ) ≤ ((S_i i₀).card : ℝ) :=
      (div_le_div_of_nonneg_right hS_all_card (Nat.cast_nonneg N)).trans hi₀_ge
    refine le_trans ?_ h1
    have hre : (hα / (2 * (N : ℝ))) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) =
        (hα / 2) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) / (N : ℝ) := by ring
    exact hre.le
  have hS1_ne : (S_i i₀).Nonempty := by
    have hpos : 0 < ((S_i i₀).card : ℝ) := lt_of_lt_of_le (by
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
      have hφ_pos : (0 : ℝ) < (D.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
      positivity) hS1_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  set γ := γ_scale i₀
  have hγ_ge_min : γ_min ≤ γ := (hγ_bounds i₀).1
  have hγ_le_max : γ ≤ γ₁ := (hγ_bounds i₀).2
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγ_min_pos hγ_ge_min
  let r_of : ℕ → ℕ := fun p =>
    if h : ((intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ)).filter
        (fun ℓ => ℓ ∣ p ^ 2 + 1)).Nonempty
    then h.choose else 2
  have hr_of_mem : ∀ p ∈ S_i i₀,
      r_of p ∈ intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ) ∧ r_of p ∣ p ^ 2 + 1 := by
    intro p hp
    have hC1 : 1 ≤ ((intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ)).filter
        (fun ℓ => ℓ ∣ p ^ 2 + 1)).card := by
      have := (Finset.mem_filter.mp hp).2.2
      simpa only [divCount, primeDivEvent, ↓reduceIte] using this
    have hne : ((intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ)).filter
        (fun ℓ => ℓ ∣ p ^ 2 + 1)).Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [r_of]; rw [dif_pos hne]
    exact Finset.mem_filter.mp hne.choose_spec
  obtain ⟨r_sel, hr_img, t_r, hr_pr, htr_lt, htr_dvd, hsel_bd⟩ :=
    select_modulus (S_i i₀) hS1_ne r_of fun p hp =>
      ⟨((mem_intervalPrimes_iff hxpos).mp (hr_of_mem p hp).1).1, (hr_of_mem p hp).2⟩
  have hrec_le2 : (∑ q ∈ (S_i i₀).image r_of, (q : ℝ)⁻¹) ≤ 2 := by
    have hsub : (S_i i₀).image r_of ⊆ intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ) := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (hr_of_mem p hp).1
    have h1 : (∑ q ∈ (S_i i₀).image r_of, (q : ℝ)⁻¹) ≤
        ∑ q ∈ intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ), (1 : ℝ) / (q : ℝ) := by
      simp_rw [← one_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by positivity
    set a' := (d₀ : ℝ) * γ
    set b' := 2 * (d₀ : ℝ) * γ
    have ha'_pos : 0 < a' := mul_pos (by linarith only [hd₀_ge41]) hγ_pos
    have ha'_ge : (d₀ : ℝ) * γ_min ≤ a' := mul_le_mul_of_nonneg_left hγ_ge_min (by linarith only [hd₀_ge41])
    have hxa'3 : 3 ≤ x ^ a' := by
      have h3 : (3 : ℝ) ^ (1 / ((d₀ : ℝ) * γ_min)) ≤ x := (le_max_left _ _).trans hxM
      calc (3 : ℝ) = ((3 : ℝ) ^ (1 / ((d₀ : ℝ) * γ_min))) ^ ((d₀ : ℝ) * γ_min) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (mul_pos (by linarith only [hd₀_ge41]) hγ_min_pos).ne', Real.rpow_one]
        _ ≤ x ^ ((d₀ : ℝ) * γ_min) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
        _ ≤ x ^ a' := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) ha'_ge
    have hxb'3 : 3 ≤ x ^ b' := hxa'3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by dsimp only [a', b']; linarith only [ha'_pos]))
    have hsub_pr : (Finset.range (⌊x ^ a'⌋₊ + 1)).filter Nat.Prime ⊆
        (Finset.range (⌊x ^ b'⌋₊ + 1)).filter Nat.Prime := fun ℓ hℓ => by
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hℓ
      have hfl : ⌊x ^ a'⌋₊ ≤ ⌊x ^ b'⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by dsimp only [a', b']; linarith only [ha'_pos]))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hp⟩
    have hsdiff : intervalPrimes x a' b' =
        (Finset.range (⌊x ^ b'⌋₊ + 1)).filter Nat.Prime \
          (Finset.range (⌊x ^ a'⌋₊ + 1)).filter Nat.Prime := by
      ext ℓ
      simp only [intervalPrimes, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
      by_cases hp : ℓ.Prime
      · simp only [hp, and_true]; omega
      · simp [hp]
    have hdiff_eq : (∑ q ∈ intervalPrimes x a' b', (1 : ℝ) / (q : ℝ)) =
        (∑ q ∈ (Finset.range (⌊x ^ b'⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) -
          ∑ q ∈ (Finset.range (⌊x ^ a'⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
      rw [hsdiff, Finset.sum_sdiff_eq_sub hsub_pr]
    have hMb := (abs_le.mp (hM2 (x ^ b') hxb'3)).2
    have hMa := (abs_le.mp (hM2 (x ^ a') hxa'3)).1
    have hlog_diff : Real.log (Real.log (x ^ b')) - Real.log (Real.log (x ^ a')) = Real.log 2 := by
      rw [Real.log_rpow hxpos, Real.log_rpow hxpos,
        Real.log_mul (by dsimp only [b']; linarith only [ha'_pos]) hlogx_pos.ne',
        Real.log_mul ha'_pos.ne' hlogx_pos.ne',
        show b' = 2 * a' by dsimp only [a', b']; ring,
        Real.log_mul (by norm_num) ha'_pos.ne']
      ring
    have hC2_small : C₂ / Real.log (x ^ a') ≤ 1 / 2 := by
      rw [Real.log_rpow hxpos, div_le_iff₀ (mul_pos ha'_pos hlogx_pos)]
      have hexp : Real.exp (2 * C₂ / ((d₀ : ℝ) * γ_min)) ≤ x := (le_max_right _ _).trans hxM
      have hlog_ge := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog_ge
      have h2 := mul_le_mul_of_nonneg_left hlog_ge (mul_pos (by linarith only [hd₀_ge41] : (0 : ℝ) < (d₀ : ℝ)) hγ_min_pos).le
      rw [mul_div_cancel₀ _ (mul_pos (by linarith only [hd₀_ge41] : (0 : ℝ) < (d₀ : ℝ)) hγ_min_pos).ne'] at h2
      have h3 : (d₀ : ℝ) * γ_min * Real.log x ≤ a' * Real.log x :=
        mul_le_mul_of_nonneg_right ha'_ge hlogx_pos.le
      linarith only [h2, h3]
    have hC2_b : C₂ / Real.log (x ^ b') ≤ C₂ / Real.log (x ^ a') :=
      div_le_div_of_nonneg_left hC₂.le (Real.log_pos (by linarith only [hxa'3]))
        (Real.log_le_log (by linarith only [hxa'3])
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by dsimp only [a', b']; linarith only [ha'_pos])))
    have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    refine h1.trans ?_
    rw [hdiff_eq]
    linarith only [hMb, hMa, hlog_diff, hC2_small, hC2_b, hlog2_lt1]
  set S_final := (S_i i₀).filter (fun p => r_of p = r_sel ∧ p % r_sel = t_r)
  have hr_sel_in : r_sel ∈ intervalPrimes x ((d₀ : ℝ) * γ) (2 * (d₀ : ℝ) * γ) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr_img
    exact (hr_of_mem p hp).1
  have hr_bounds := (mem_intervalPrimes_iff hxpos).mp hr_sel_in
  refine ⟨i₀, {
    S := S_final
    r := r_sel
    t_r := t_r
    c_prop := hα / (8 * (N : ℝ))
    hc_pos := div_pos hhα (mul_pos (by norm_num) (Nat.cast_pos.mpr hN_pos))
    hcard := by
      have hr_pos : (0 : ℝ) < (r_sel : ℝ) := Nat.cast_pos.mpr hr_pr.pos
      have h1 : ((S_i i₀).card : ℝ) ≤ 4 * (r_sel : ℝ) * (S_final.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hrec_le2
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hr_pos.le (Nat.cast_nonneg S_final.card)))
        linarith only [hsel_bd, hmul]
      have h2 : ((S_i i₀).card : ℝ) / (4 * (r_sel : ℝ)) ≤ (S_final.card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith only [h1]
      have h3 : (hα / (8 * (N : ℝ))) * x / ((g : ℝ) * (D.totient : ℝ) * (r_sel : ℝ) * Real.log x) =
          ((hα / (2 * (N : ℝ))) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x)) / (4 * (r_sel : ℝ)) := by ring
      rw [h3]
      exact (div_le_div_of_nonneg_right hS1_card (by positivity)).trans h2
    hα_lt := (hscale_ok i₀).1
    hH₀_ge := hH₀_ge
    hH₀_lt := (hscale_ok i₀).2
    hr_spec := by
      simp only [↓reduceIte]
      exact ⟨hr_pr, hr_bounds.2.1, hr_bounds.2.2, htr_lt, htr_dvd⟩
    hmem := fun p hp => by
      obtain ⟨hp1, _, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_all, hK_ge, _⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hpr, hlo, hhi, hprog, hsm, hsq, _, hF2⟩ := hS_all_mem p hp_all
      have hsq_γ : ∀ ℓ : ℕ, ℓ.Prime → x ^ γ < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ p + 1 := fun ℓ hℓ hℓγ =>
        hsq ℓ hℓ (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hγ_ge_min) hℓγ)
      refine ⟨hpr, hlo, hhi, hprog, hsm, hsq_γ, ?_, ?_⟩
      · by_contra hbig; push Not at hbig
        have hmaj := large_Ap_majorant (x := x) (γ_min := γ_min) (γ := γ) (γ_max := γ₁)
          (H₀ := 4 * (d₀ : ℝ)) (p := p) (by linarith only [hx100]) hγ_ge_min hγ_le_max
          hH₀_pos hsq hbig
        rw [linearCoeff_evalFalling] at hF2
        dsimp only [Bvec] at hF2
        linarith only [hmaj, hF2]
      · simp only [↓reduceIte]
        exact ⟨hK_ge, hmod⟩
  }, le_rfl⟩

/-- Helper for Proposition 4.1(ii): verifies interval ratios, bounds, and disjointness
for the `2 N` multi-scale intervals `(x^(γ_i/2), x^(γ_i)]` and `(x^(d₀ γ_i), x^(2 d₀ γ_i)]`. -/
private lemma prop_windows_ii_intervals
    {d₀ N : ℕ} {γ₁ γ_min α : ℝ} (hd₀ : 40 < d₀) (_hN_pos : 0 < N)
    (hγ₁_pos : 0 < γ₁) (hγ_min_pos : 0 < γ_min)
    (hα_eq : α = γ_min / 4)
    (hγ_bounds : ∀ i : Fin N, γ_min ≤ γ₁ / (8 * (d₀ : ℝ)) ^ i.val ∧ γ₁ / (8 * (d₀ : ℝ)) ^ i.val ≤ γ₁) :
    let γ_scale : Fin N → ℝ := fun i => γ₁ / (8 * (d₀ : ℝ)) ^ i.val
    let aExp : Fin (2 * N) → ℝ := fun k =>
      let i : Fin N := ⟨k.val / 2, by omega⟩
      if k.val % 2 = 0 then γ_scale i / 2 else (d₀ : ℝ) * γ_scale i
    let bExp : Fin (2 * N) → ℝ := fun k => 2 * aExp k
    (∀ k : Fin (2 * N), bExp k / aExp k = 2) ∧
    (∀ k : Fin (2 * N), α < aExp k ∧ aExp k < bExp k ∧ bExp k ≤ (4 * (d₀ : ℝ)) * γ₁) ∧
    (∀ k₁ k₂ : Fin (2 * N), k₁ ≠ k₂ → bExp k₁ ≤ aExp k₂ ∨ bExp k₂ ≤ aExp k₁) := by
  intro γ_scale aExp bExp
  have hd₀_ge41 : (41 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hH₀_ge : (40 : ℝ) ≤ 4 * (d₀ : ℝ) := by linarith only [hd₀_ge41]
  have hratio_2 : ∀ k : Fin (2 * N), bExp k / aExp k = 2 := fun k => by
    dsimp only [bExp]
    have hi := (hγ_bounds ⟨k.val / 2, by omega⟩).1
    have ha_pos : 0 < aExp k := by
      dsimp only [aExp]; split_ifs
      · linarith only [hγ_min_pos, hi]
      · exact mul_pos (by linarith only [hd₀_ge41]) (by linarith only [hγ_min_pos, hi])
    field_simp [ha_pos.ne']
  have hinterv : ∀ k : Fin (2 * N), α < aExp k ∧ aExp k < bExp k ∧ bExp k ≤ (4 * (d₀ : ℝ)) * γ₁ := by
    intro k
    have hi := hγ_bounds ⟨k.val / 2, by omega⟩
    have hγi_pos : 0 < γ_scale ⟨k.val / 2, by omega⟩ := lt_of_lt_of_le hγ_min_pos hi.1
    dsimp only [aExp, bExp]
    split_ifs
    · refine ⟨by linarith only [hα_eq, hγ_min_pos, hi.1], by linarith only [hγi_pos], ?_⟩
      nlinarith only [hi.2, hH₀_ge, hγ₁_pos]
    · refine ⟨by nlinarith only [hα_eq, hγ_min_pos, hi.1, hd₀_ge41], by nlinarith only [hγi_pos, hd₀_ge41], ?_⟩
      dsimp only [γ_scale]
      nlinarith only [hi.2, hd₀_ge41, hγ₁_pos]
  have hdisj : ∀ k₁ k₂ : Fin (2 * N), k₁ ≠ k₂ → bExp k₁ ≤ aExp k₂ ∨ bExp k₂ ≤ aExp k₁ := by
    intro k₁ k₂ hne
    have hstep : ∀ u v : Fin (2 * N), u.val / 2 < v.val / 2 → bExp v ≤ aExp u := by
      intro u v hlt
      have hγ_step : γ_scale ⟨v.val / 2, by omega⟩ ≤ γ_scale ⟨u.val / 2, by omega⟩ / (8 * (d₀ : ℝ)) := by
        dsimp only [γ_scale]
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left hγ₁_pos.le (pow_pos (by linarith only [hd₀_ge41]) _)
          (pow_le_pow_right₀ (by linarith only [hd₀_ge41]) (by omega))
      have hv_pos : 0 < γ_scale ⟨v.val / 2, by omega⟩ := lt_of_lt_of_le hγ_min_pos (hγ_bounds ⟨v.val / 2, by omega⟩).1
      have hu_pos : 0 < γ_scale ⟨u.val / 2, by omega⟩ := lt_of_lt_of_le hγ_min_pos (hγ_bounds ⟨u.val / 2, by omega⟩).1
      have hb_le : bExp v ≤ 2 * (d₀ : ℝ) * γ_scale ⟨v.val / 2, by omega⟩ := by
        dsimp only [bExp, aExp]; split_ifs
        · nlinarith only [hv_pos, hd₀_ge41]
        · linarith
      have ha_ge : γ_scale ⟨u.val / 2, by omega⟩ / 2 ≤ aExp u := by
        dsimp only [aExp]; split_ifs
        · exact le_rfl
        · nlinarith only [hu_pos, hd₀_ge41]
      have hmid : 2 * (d₀ : ℝ) * (γ_scale ⟨u.val / 2, by omega⟩ / (8 * (d₀ : ℝ))) =
          γ_scale ⟨u.val / 2, by omega⟩ / 4 := by field_simp [show (d₀ : ℝ) ≠ 0 by linarith only [hd₀_ge41]]; ring
      have h1 : 2 * (d₀ : ℝ) * γ_scale ⟨v.val / 2, by omega⟩ ≤
          γ_scale ⟨u.val / 2, by omega⟩ / 4 := by
        calc _ ≤ 2 * (d₀ : ℝ) * (γ_scale ⟨u.val / 2, by omega⟩ / (8 * (d₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left hγ_step (by positivity)
          _ = _ := hmid
      linarith only [hb_le, ha_ge, h1, hu_pos]
    rcases lt_trichotomy (k₁.val / 2) (k₂.val / 2) with hlt | heq | hgt
    · exact Or.inr (hstep k₁ k₂ hlt)
    · have hmod : k₁.val % 2 ≠ k₂.val % 2 := fun hm => hne (Fin.ext (by omega))
      have h1 : k₁.val % 2 = 0 ∨ k₁.val % 2 = 1 := by omega
      have h2 : k₂.val % 2 = 0 ∨ k₂.val % 2 = 1 := by omega
      have heqFin : (⟨k₁.val / 2, by omega⟩ : Fin N) = ⟨k₂.val / 2, by omega⟩ := Fin.ext heq
      have hpos2 : 0 < γ_scale ⟨k₂.val / 2, by omega⟩ := lt_of_lt_of_le hγ_min_pos (hγ_bounds ⟨k₂.val / 2, by omega⟩).1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · left; dsimp only [bExp, aExp]; rw [if_pos h1, if_neg (by omega), heqFin]
        nlinarith only [hpos2, hd₀_ge41]
      · right; dsimp only [bExp, aExp]; rw [if_pos h2, if_neg (by omega), heqFin]
        nlinarith only [hpos2, hd₀_ge41]
      · omega
    · exact Or.inl (hstep k₂ k₁ hgt)
  exact ⟨hratio_2, hinterv, hdisj⟩

/-- **Proposition 4.1(ii)**: given `d₀ > 40`, sets `H₀ = 4 d₀` and builds a fixed `α > 0`
and finite nonempty set `Γ` of `N` scales depending only on `d₀`, such that for every
progression `u ≡ a [MOD D]` satisfying the Lemma 3.3 lower bound `(3/4 - 1/100) V`,
there exist `γ ∈ Γ`, a prime `r ∈ (x^{d₀ γ}, x^{2 d₀ γ}]`, a root `t_r² ≡ -1 [MOD r]`,
and `≫ x / (g φ(D) r log x)` primes satisfying eqs. (4.1)–(4.2) with `≥ 10 d₀` prime
factors of `p + 1` in `(x^{γ/2}, x^γ]`. -/
theorem prop_windows_ii
    (hSmooth : HasSmoothMass) (hPM : HasPNTAndMertens)
    (win : SmoothWindow) {R₁ : ℝ} (hR₁ : 0 < R₁) {d₀ : ℕ} (hd₀ : 40 < d₀) :
    ∃ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) (γ_scale : Fin N → ℝ),
      0 < N ∧ (∀ i : Fin N, α < γ_scale i / 2 ∧ (4 * (d₀ : ℝ)) * γ_scale i < b0) ∧
      ∃ c_w : ℝ, 0 < c_w ∧ ∃ x₀ : ℝ, 100 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ g D a : ℕ, 0 < g → 0 < D → 30 ∣ D → g.primeFactors ⊆ D.primeFactors →
            ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ → Nat.Coprime a D →
            ((3 / 4 - 1 / 100 : ℝ) * (dickmanConst hSmooth hα0 hα1 win hR₁ * x / ((g : ℝ) * (D.totient : ℝ))) ≤
              ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
                if u ≡ a [MOD D] ∧ (g * u + 1).Prime
                then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) →
            ∃ i₀ : Fin N, ∃ wp : WindowPrimes x g D a α (γ_scale i₀) (4 * (d₀ : ℝ)) true d₀,
              c_w ≤ wp.c_prop := by
  set K : ℕ := 10 * d₀
  set H₀ : ℝ := 4 * (d₀ : ℝ)
  have hH₀_ge : 40 ≤ H₀ := by
    dsimp only [H₀]
    have hd₀R : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀
    linarith
  have hH₀_pos : 0 < H₀ := by linarith
  set μ : ℝ := multiScaleMean K
  set M₂ : ℝ := multiScaleSecondMoment K
  have hμ_pos : 0 < μ := multiScaleMean_pos K
  have hM₂_pos : 0 < M₂ := multiScaleSecondMoment_pos K
  set N : ℕ := ⌈100000 * M₂ / μ ^ 2⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 100000 * M₂ / μ ^ 2 < (N : ℝ) := by
    have h1 := Nat.le_ceil (100000 * M₂ / μ ^ 2)
    dsimp only [N]; push_cast; linarith
  set γ_ratio : ℝ := (8 * (d₀ : ℝ)) ^ (N - 1)
  have hd₀_ge41 : (41 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hratio_ge1 : 1 ≤ γ_ratio := one_le_pow₀ (by linarith)
  have hlog_ratio_nn : 0 ≤ Real.log (H₀ * γ_ratio) :=
    Real.log_nonneg (by nlinarith)
  set γ₁ : ℝ := min (b0 / (2 * H₀))
    (min (1 / (2000 * (2 * ((K + 1 : ℕ) : ℝ)) * H₀))
      (1 / (1000000 * (8 * H₀ * (Real.log (H₀ * γ_ratio) + 1)))))
  have hγ₁_pos : 0 < γ₁ := by
    dsimp only [γ₁]; unfold b0
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let γ_scale : Fin N → ℝ := fun i => γ₁ / (8 * (d₀ : ℝ)) ^ i.val
  set γ_min : ℝ := γ₁ / γ_ratio
  have hγ_min_pos : 0 < γ_min := div_pos hγ₁_pos (by linarith)
  set α : ℝ := γ_min / 4
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hH₀γ₁_lt : H₀ * γ₁ < b0 := by
    have h1 : γ₁ ≤ b0 / (2 * H₀) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hH₀_pos.le
    rw [show H₀ * (b0 / (2 * H₀)) = b0 / 2 by field_simp [hH₀_pos.ne']] at h2
    unfold b0 at h2 ⊢; linarith
  have hα1 : α < 1 := by
    have h1 : γ_min ≤ γ₁ := div_le_self hγ₁_pos.le hratio_ge1
    unfold b0 at hH₀γ₁_lt
    dsimp only [α]; nlinarith
  have hγ_bounds : ∀ i : Fin N, γ_min ≤ γ_scale i ∧ γ_scale i ≤ γ₁ := fun i => by
    dsimp only [γ_scale, γ_min, γ_ratio]
    refine ⟨div_le_div_of_nonneg_left hγ₁_pos.le (pow_pos (by linarith) _)
      (pow_le_pow_right₀ (by linarith) (by omega)),
      div_le_self hγ₁_pos.le (one_le_pow₀ (by linarith))⟩
  have hscale_ok : ∀ i : Fin N, α < γ_scale i / 2 ∧ H₀ * γ_scale i < b0 := fun i =>
    ⟨by have := (hγ_bounds i).1; dsimp only [α]; linarith,
     lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγ_bounds i).2 hH₀_pos.le) hH₀γ₁_lt⟩
  refine ⟨α, hα0, hα1, N, γ_scale, hN_pos, hscale_ok, ?_⟩
  set hα := dickmanConst hSmooth hα0 hα1 win hR₁
  have hγm_le_γ₁ : γ_min ≤ γ₁ := div_le_self hγ₁_pos.le hratio_ge1
  -- Set up the 2N disjoint intervals for multiScaleCoeff
  let aExp : Fin (2 * N) → ℝ := fun k =>
    let i : Fin N := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then γ_scale i / 2 else (d₀ : ℝ) * γ_scale i
  let bExp : Fin (2 * N) → ℝ := fun k => 2 * aExp k
  let isQuad : Fin (2 * N) → Bool := fun k => decide (k.val % 2 = 1)
  obtain ⟨hratio_2, hinterv, hdisj⟩ :=
    prop_windows_ii_intervals hd₀ hN_pos hγ₁_pos hγ_min_pos rfl hγ_bounds
  -- Apply Lemma 3.4 for multiScaleCoeff and linearCoeff
  have hdeg_bd : (H₀ * γ₁) * ((2 * (K + 1) : ℕ) : ℝ) ≤ 1 / 1000 := by
    have h1 : γ₁ ≤ 1 / (2000 * (2 * ((K + 1 : ℕ) : ℝ)) * H₀) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hH₀_pos.le)
      (Nat.cast_nonneg (α := ℝ) (2 * (K + 1)))
    have hne1 : H₀ ≠ 0 := hH₀_pos.ne'
    have hne2 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    have hsimp : H₀ * (1 / (2000 * (2 * ((K + 1 : ℕ) : ℝ)) * H₀)) * ((2 * (K + 1) : ℕ) : ℝ) = 1 / 2000 := by
      push_cast; field_simp [hne1, hne2]
    linarith
  have hE1_lt : poissonExpect (multiScaleCoeff N K μ) (2 * (K + 1)) aExp bExp < 1 / 100000 := by
    rw [multiScaleCoeff_poissonExpect hN_pos aExp bExp hratio_2]
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_posR]
    have h1 : M₂ / μ ^ 2 < (1 / 100000 : ℝ) * (N : ℝ) := by
      have : 100000 * (M₂ / μ ^ 2) < (N : ℝ) := by simpa [mul_div_assoc] using hN_gt
      linarith
    linarith
  have hlem1 := lem_sieve_upper_bound hSmooth hPM win hα0 hα1 hR₁
    (show α < H₀ * γ₁ by dsimp only [α]; nlinarith [hγm_le_γ₁, hH₀_ge])
    (show H₀ * γ₁ ≤ 1 / 10000 by unfold b0 at hH₀γ₁_lt; linarith)
    (m := 2 * N) (deg := 2 * (K + 1)) aExp bExp isQuad hinterv hdisj hdeg_bd
    (multiScaleCoeff N K μ) (multiScaleCoeff_nonneg hN_pos hμ_pos.ne')
  have hhα : 0 < hα := hlem1.1
  obtain ⟨x₁, hx₁, hS1⟩ := hlem1.2 (1 / 100 : ℝ) (by norm_num)
  have hE2_lt : poissonExpect (linearCoeff (8 * H₀ * γ₁)) 1
      (fun _ : Fin 1 => γ_min) (fun _ => H₀ * γ₁) < 1 / 100000 := by
    rw [linearCoeff_poissonExpect]
    have hrat : H₀ * γ₁ / γ_min = H₀ * γ_ratio := by
      dsimp only [γ_min]; field_simp [hγ₁_pos.ne', (show γ_ratio ≠ 0 by linarith)]
    rw [hrat]
    have h1 : γ₁ ≤ 1 / (1000000 * (8 * H₀ * (Real.log (H₀ * γ_ratio) + 1))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 8 * H₀ * γ₁ * Real.log (H₀ * γ_ratio) ≤
        8 * H₀ * (1 / (1000000 * (8 * H₀ * (Real.log (H₀ * γ_ratio) + 1)))) * (Real.log (H₀ * γ_ratio) + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith) hlog_ratio_nn (by positivity)
    have hsimp : 8 * H₀ * (1 / (1000000 * (8 * H₀ * (Real.log (H₀ * γ_ratio) + 1)))) *
        (Real.log (H₀ * γ_ratio) + 1) = 1 / 1000000 := by
      field_simp [hH₀_pos.ne', show Real.log (H₀ * γ_ratio) + 1 ≠ 0 by linarith]
    linarith
  obtain ⟨x₂, hx₂, hS2⟩ := (lem_sieve_upper_bound hSmooth hPM win hα0 hα1 hR₁
    (show α < H₀ * γ₁ by dsimp only [α]; nlinarith [hγm_le_γ₁, hH₀_ge])
    (show H₀ * γ₁ ≤ 1 / 10000 by unfold b0 at hH₀γ₁_lt; linarith)
    (m := 1) (deg := 1) (fun _ => γ_min) (fun _ => H₀ * γ₁) (fun _ => false)
    (fun _ => ⟨by dsimp only [α]; linarith, by nlinarith [hγm_le_γ₁, hH₀_ge], le_rfl⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by unfold b0 at hH₀γ₁_lt; push_cast; linarith)
    (linearCoeff (8 * H₀ * γ₁)) (linearCoeff_nonneg (by positivity))).2 (1 / 100 : ℝ) (by norm_num)
  -- Mertens bound for ∑_{q ∈ (x^{d₀ γ_i}, x^{2 d₀ γ_i}]} 1/q ≤ 2!
  obtain ⟨_, ⟨cM, C₂, hC₂, hM2⟩, _, _⟩ := hPM
  let xM : ℝ := max (3 ^ (1 / ((d₀ : ℝ) * γ_min))) (Real.exp (2 * C₂ / ((d₀ : ℝ) * γ_min)))
  let K_α : ℝ := (R₁ / (α / 2)) ^ R₁ + 1
  let K_sq : ℝ := 160 / hα * ((R₁ + 1) / (γ_min / 2)) ^ (R₁ + 1) + 1
  let x₀ : ℝ := max (max (max x₁ x₂) (max xM (max 100 ((2 : ℝ) ^ (1 / γ_min)))))
    (max (K_α ^ (2 / α)) (K_sq ^ (2 / γ_min)))
  refine ⟨hα / (8 * (N : ℝ)), div_pos hhα (mul_pos (by norm_num) (Nat.cast_pos.mpr hN_pos)), x₀, by
    have h1 : (100 : ℝ) ≤ max 100 ((2 : ℝ) ^ (1 / γ_min)) := le_max_left _ _
    exact ((h1.trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _),
    fun x hx g D a hg hD h30D hgD hgD_bd haD hlow => ?_⟩
  have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx)
  have hx2 : x₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx)
  have hxM : xM ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
  have hx100 : 100 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
  have hxpos : 0 < x := by linarith only [hx100]
  have hxγ2 : 2 ≤ x ^ γ_min := by
    have h1 : (2 : ℝ) ^ (1 / γ_min) ≤ x :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / γ_min)) ^ γ_min := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ_min_pos.ne', Real.rpow_one]
      _ ≤ x ^ γ_min := Real.rpow_le_rpow (by positivity) h1 hγ_min_pos.le
  have hγm_le_half : γ_min ≤ 1 / 2 := by
    unfold b0 at hH₀γ₁_lt; nlinarith only [hγm_le_γ₁, hH₀γ₁_lt, hH₀_ge, hγ₁_pos]
  obtain ⟨hlogR1_xa, hsq_small, h1_small⟩ :=
    window_analytic_thresholds hα0 hγ_min_pos hγm_le_half hhα hR₁ hx100
      ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hU1 := hS1 x hx1 g D a hg hD h30D hgD hgD_bd haD
  have hU2 := hS2 x hx2 g D a hg hD h30D hgD hgD_bd haD
  have hV_pos : 0 < hα * x / ((g : ℝ) * (D.totient : ℝ)) :=
    div_pos (mul_pos hhα hxpos) (mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)))
  have hU1' : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
      if u ≡ a [MOD D] ∧ (g * u + 1).Prime
      then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) *
        evalFalling (multiScaleCoeff N K μ) (2 * (K + 1)) (Bvec x aExp bExp isQuad (g * u + 1))
      else 0) ≤ (1 / 20 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) :=
    hU1.trans (mul_le_mul_of_nonneg_right (by linarith) hV_pos.le)
  have hU2' : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
      if u ≡ a [MOD D] ∧ (g * u + 1).Prime
      then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) *
        evalFalling (linearCoeff (8 * H₀ * γ₁)) 1 (Bvec x (fun _ => γ_min) (fun _ => H₀ * γ₁) (fun _ => false) (g * u + 1))
      else 0) ≤ (1 / 20 : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) :=
    hU2.trans (mul_le_mul_of_nonneg_right (by linarith) hV_pos.le)
  have hgood := extract_good_primes_from_sieve win hα0 hγ_min_pos hhα hR₁ hx100 hxγ2
    hlogR1_xa hsq_small h1_small hg hD hgD_bd
    (fun p => evalFalling (multiScaleCoeff N K μ) (2 * (K + 1)) (Bvec x aExp bExp isQuad p))
    (fun p => evalFalling (linearCoeff (8 * H₀ * γ₁)) 1 (Bvec x (fun _ => γ_min) (fun _ => H₀ * γ₁) (fun _ => false) p))
    (fun p => multiScaleCoeff_nonneg hN_pos hμ_pos.ne' _)
    (fun p => linearCoeff_nonneg (by positivity) _)
    hlow hU1' hU2'
  set Ugood := (Finset.range (⌊x / g⌋₊ + 1)).filter (fun u =>
    u ≡ a [MOD D] ∧ (g * u + 1).Prime ∧ (x + 1) / 2 < ((g * u + 1 : ℕ) : ℝ) ∧
    ((g * u + 1 : ℕ) : ℝ) ≤ x ∧ isSmooth (x ^ α) (g * u) ∧
    (∀ ℓ : ℕ, ℓ.Prime → x ^ γ_min < (ℓ : ℝ) → ¬ ℓ ^ 2 ∣ g * u + 2) ∧
    evalFalling (multiScaleCoeff N K μ) (2 * (K + 1)) (Bvec x aExp bExp isQuad (g * u + 1)) < 1 ∧
    evalFalling (linearCoeff (8 * H₀ * γ₁)) 1 (Bvec x (fun _ => γ_min) (fun _ => H₀ * γ₁) (fun _ => false) (g * u + 1)) < 1)
  have hinj : Set.InjOn (fun u => g * u + 1) (Ugood : Set ℕ) := fun u₁ _ u₂ _ hEq => by
    dsimp only at hEq
    exact Nat.eq_of_mul_eq_mul_left hg (by omega)
  set S_all := Ugood.image (fun u => g * u + 1)
  have hS_all_card : (hα / 2) * x / ((g : ℝ) * (D.totient : ℝ) * Real.log x) ≤ (S_all.card : ℝ) := by
    rw [Finset.card_image_of_injOn hinj]; exact hgood
  -- For every p ∈ S_all, some scale i : Fin N satisfies K ≤ B_i(p) ∧ 1 ≤ C_i(p)
  have hex_scale : ∀ p ∈ S_all, ∃ i : Fin N,
      K ≤ divCount x (γ_scale i / 2) (γ_scale i) false p ∧
      1 ≤ divCount x ((d₀ : ℝ) * γ_scale i) (2 * (d₀ : ℝ) * γ_scale i) true p := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    have hF1 := (Finset.mem_filter.mp hu).2.2.2.2.2.2.2.1
    rw [multiScaleCoeff_evalFalling hN_pos hμ_pos.ne'] at hF1
    by_contra hnone; push Not at hnone
    have hsum0 : (∑ i : Fin N,
        ((Bvec x aExp bExp isQuad (g * u + 1) (idxB i)).choose K : ℝ) *
          (Bvec x aExp bExp isQuad (g * u + 1) (idxC i) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hBi : Bvec x aExp bExp isQuad (g * u + 1) (idxB i) =
          divCount x (γ_scale i / 2) (γ_scale i) false (g * u + 1) := by
        dsimp only [Bvec, aExp, bExp, isQuad, idxB]
        have hm0 : (2 * i.val) % 2 = 0 := by omega
        have hd : (2 * i.val) / 2 = i.val := by omega
        have hfin : (⟨(2 * i.val) / 2, by omega⟩ : Fin N) = i := Fin.ext hd
        simp only [hm0, ↓reduceIte]
        rw [hfin, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
      have hCi : Bvec x aExp bExp isQuad (g * u + 1) (idxC i) =
          divCount x ((d₀ : ℝ) * γ_scale i) (2 * (d₀ : ℝ) * γ_scale i) true (g * u + 1) := by
        dsimp only [Bvec, aExp, bExp, isQuad, idxC]
        have hm1 : (2 * i.val + 1) % 2 = 1 := by omega
        have hd : (2 * i.val + 1) / 2 = i.val := by omega
        have hfin : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin N) = i := Fin.ext hd
        simp only [hm1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, decide_true]
        rw [hfin, ← mul_assoc]
      rw [hBi, hCi]
      by_cases hK : K ≤ divCount x (γ_scale i / 2) (γ_scale i) false (g * u + 1)
      · have hC0 : divCount x ((d₀ : ℝ) * γ_scale i) (2 * (d₀ : ℝ) * γ_scale i) true (g * u + 1) = 0 := by
          have := hnone i hK; omega
        simp [hC0]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hK)]; simp
    rw [hsum0, mul_zero, sub_zero, one_pow] at hF1
    linarith only [hF1]
  exact prop_windows_ii_select_r hd₀ hN_pos hγ_min_pos hhα hC₂ hx100 hg hD hγ_bounds hscale_ok
    hM2 hxM S_all hS_all_card fun p hp => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, hua, hpr, hlo, hhi, hsm, hsq, _, hF2⟩ := Finset.mem_filter.mp hu
      exact ⟨hpr, hlo, hhi, ⟨u, rfl, hua⟩, by simpa using hsm, by simpa [add_assoc] using hsq,
        hex_scale (g * u + 1) hp, hF2⟩

/-! ### Part 6: Section 4.1 (sign selection & common `A₀`) and Lemma 4.2 (the reserve) -/

/-- Uniform random sign assignment on odd primes outside `Loc`:
retains a subset `S' ⊆ S` where every odd prime `ℓ ∉ Loc` dividing `p - 1` has `σ ℓ = true`
and every odd prime `ℓ ∉ Loc` dividing `p + 1` has `σ ℓ = false`, with
`∑_{p ∈ S} (1/2)^ω(p^2 - 1) ≤ |S'|`. -/
theorem sign_selection_exists (S Loc : Finset ℕ) (hS_odd : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∃ (σ : ℕ → Bool) (S' : Finset ℕ),
      S' ⊆ S ∧
      (∀ p ∈ S', (∀ ℓ ∈ (p - 1).primeFactors, 2 < ℓ → ℓ ∉ Loc → σ ℓ = true) ∧
        (∀ ℓ ∈ (p + 1).primeFactors, 2 < ℓ → ℓ ∉ Loc → σ ℓ = false)) ∧
      (∑ p ∈ S, ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card) ≤ (S'.card : ℝ) := by
  let U : Finset ℕ := S.biUnion (fun p => (p ^ 2 - 1).primeFactors.filter (fun ℓ => 2 < ℓ ∧ ℓ ∉ Loc))
  let good : (U → Bool) → ℕ → Prop := fun τ p =>
    (∀ ℓ ∈ (p - 1).primeFactors, 2 < ℓ → ℓ ∉ Loc → ∃ hℓ : ℓ ∈ U, τ ⟨ℓ, hℓ⟩ = true) ∧
    (∀ ℓ ∈ (p + 1).primeFactors, 2 < ℓ → ℓ ∉ Loc → ∃ hℓ : ℓ ∈ U, τ ⟨ℓ, hℓ⟩ = false)
  -- For each fixed p ∈ S, count how many τ : U → Bool satisfy `good τ p`
  have hcount_p : ∀ p ∈ S,
      (2 : ℝ) ^ U.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card ≤
        (((Finset.univ : Finset (U → Bool)).filter (fun τ => good τ p)).card : ℝ) := by
    intro p hp
    have hp2 : 2 < p := (hS_odd p hp).2
    have hfac_sub : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have : p ^ 2 = (p - 1) * (p + 1) + 1 := by
        zify [show 1 ≤ p by omega]; ring
      omega
    have hU_m_sub : (p - 1).primeFactors.filter (fun ℓ => 2 < ℓ ∧ ℓ ∉ Loc) ⊆ U := fun ℓ hℓ => by
      obtain ⟨hℓf, h2, hL⟩ := Finset.mem_filter.mp hℓ
      refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨?_, h2, hL⟩⟩
      rw [hfac_sub, Nat.primeFactors_mul (by omega) (by omega)]
      exact Finset.mem_union_left _ hℓf
    have hU_p_sub : (p + 1).primeFactors.filter (fun ℓ => 2 < ℓ ∧ ℓ ∉ Loc) ⊆ U := fun ℓ hℓ => by
      obtain ⟨hℓf, h2, hL⟩ := Finset.mem_filter.mp hℓ
      refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨?_, h2, hL⟩⟩
      rw [hfac_sub, Nat.primeFactors_mul (by omega) (by omega)]
      exact Finset.mem_union_right _ hℓf
    let Um := (p - 1).primeFactors.filter (fun ℓ => 2 < ℓ ∧ ℓ ∉ Loc)
    let Up := (p + 1).primeFactors.filter (fun ℓ => 2 < ℓ ∧ ℓ ∉ Loc)
    have hdisj : Disjoint Um Up := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      have hℓd1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1
      have hℓd2 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1
      have h2lt := (Finset.mem_filter.mp h1).2.1
      have hsub2 : (p + 1) - (p - 1) = 2 := by omega
      have hd2 : ℓ ∣ 2 := hsub2 ▸ Nat.dvd_sub hℓd2 hℓd1
      have := Nat.le_of_dvd (by omega) hd2
      omega
    let Upair : Finset U := Finset.univ.filter (fun u : U => u.1 ∈ Um ∪ Up)
    let Ufree : Finset U := Finset.univ.filter (fun u : U => u.1 ∉ Um ∪ Up)
    -- Map free assignments (Ufree → Bool) injectively into good assignments (U → Bool)!
    let extend : (Ufree → Bool) → (U → Bool) := fun φ u =>
      if h1 : u.1 ∈ Um then true
      else if h2 : u.1 ∈ Up then false
      else φ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hu => by
        rcases Finset.mem_union.mp hu with hm | hp'
        · exact h1 hm
        · exact h2 hp'⟩⟩
    have hinj : Function.Injective extend := by
      intro φ₁ φ₂ hEq
      ext ⟨u, hu⟩
      have hu_not : u.1 ∉ Um ∪ Up := (Finset.mem_filter.mp hu).2
      have h1 : u.1 ∉ Um := fun h => hu_not (Finset.mem_union_left _ h)
      have h2 : u.1 ∉ Up := fun h => hu_not (Finset.mem_union_right _ h)
      have hval := congrFun hEq u
      simpa only [extend, dif_neg h1, dif_neg h2] using hval
    have hmaps : ∀ φ : Ufree → Bool, good (extend φ) p := by
      intro φ
      refine ⟨fun ℓ hℓ h2 hL => ?_, fun ℓ hℓ h2 hL => ?_⟩
      · have hm : ℓ ∈ Um := Finset.mem_filter.mpr ⟨hℓ, h2, hL⟩
        exact ⟨hU_m_sub hm, by dsimp only [extend]; rw [dif_pos hm]⟩
      · have hp' : ℓ ∈ Up := Finset.mem_filter.mpr ⟨hℓ, h2, hL⟩
        have hnm : ℓ ∉ Um := fun hm => Finset.disjoint_left.mp hdisj hm hp'
        exact ⟨hU_p_sub hp', by dsimp only [extend]; rw [dif_neg hnm, dif_pos hp']⟩
    have hcard_ge : 2 ^ Ufree.card ≤ ((Finset.univ : Finset (U → Bool)).filter (fun τ => good τ p)).card := by
      have hsub : (Finset.univ : Finset (Ufree → Bool)).image extend ⊆
          (Finset.univ : Finset (U → Bool)).filter (fun τ => good τ p) := fun τ hτ => by
        obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hτ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps φ⟩
      calc 2 ^ Ufree.card
          = Fintype.card (Ufree → Bool) := by simp
        _ = ((Finset.univ : Finset (Ufree → Bool)).image extend).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ _ := Finset.card_le_card hsub
    have hcard_sum : Ufree.card + Upair.card = U.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
        (p := fun u : U => u.1 ∈ Um ∪ Up)
      rw [Finset.card_univ, Fintype.card_coe] at h1
      change Upair.card + Ufree.card = U.card at h1
      omega
    have hUpair_le : Upair.card ≤ (p ^ 2 - 1).primeFactors.card := by
      have himg : Upair.image Subtype.val ⊆ (p ^ 2 - 1).primeFactors := by
        intro ℓ hℓ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hℓ
        have hmem := (Finset.mem_filter.mp hu).2
        rw [hfac_sub, Nat.primeFactors_mul (by omega) (by omega)]
        rcases Finset.mem_union.mp hmem with hm | hp'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mp hm).1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp hp').1
      have h1 : Upair.card = (Upair.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      rw [h1]
      exact Finset.card_le_card himg
    have hpow_le : (2 : ℝ) ^ U.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card ≤
        ((2 ^ Ufree.card : ℕ) : ℝ) := by
      rw [← hcard_sum, pow_add, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ Upair.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card ≤ 1 := by
        calc (2 : ℝ) ^ Upair.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card
            ≤ (2 : ℝ) ^ (p ^ 2 - 1).primeFactors.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hUpair_le) (by positivity)
          _ = (2 * (1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      calc (2 : ℝ) ^ Ufree.card * (2 : ℝ) ^ Upair.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card
          = (2 : ℝ) ^ Ufree.card * ((2 : ℝ) ^ Upair.card * ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card) := by ring
        _ ≤ (2 : ℝ) ^ Ufree.card * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ Ufree.card := mul_one _
    exact hpow_le.trans (by exact_mod_cast hcard_ge)
  -- Sum over all τ : U → Bool and apply pigeonhole!
  have hswap : (∑ τ : U → Bool, ((S.filter (fun p => good τ p)).card : ℝ)) =
      ∑ p ∈ S, (((Finset.univ : Finset (U → Bool)).filter (fun τ => good τ p)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have hsum_ge : ((Finset.univ : Finset (U → Bool)).card : ℝ) *
      (∑ p ∈ S, ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card) ≤
      ∑ τ : U → Bool, ((S.filter (fun p => good τ p)).card : ℝ) := by
    rw [hswap, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
    exact Finset.sum_le_sum hcount_p
  obtain ⟨τ₀, _, hτ₀⟩ := exists_ge_of_sum_ge (Finset.univ : Finset (U → Bool))
    ⟨fun _ => false, Finset.mem_univ _⟩
    (fun τ => ((S.filter (fun p => good τ p)).card : ℝ))
    (∑ p ∈ S, ((1 / 2 : ℝ)) ^ (p ^ 2 - 1).primeFactors.card) hsum_ge
  let σ : ℕ → Bool := fun ℓ => if hℓ : ℓ ∈ U then τ₀ ⟨ℓ, hℓ⟩ else false
  refine ⟨σ, S.filter (fun p => good τ₀ p), Finset.filter_subset _ _, fun p hp => ?_, hτ₀⟩
  obtain ⟨hm, hp'⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨fun ℓ hℓ h2 hL => ?_, fun ℓ hℓ h2 hL => ?_⟩
  · obtain ⟨hℓU, hval⟩ := hm ℓ hℓ h2 hL
    simp only [σ, dif_pos hℓU, hval]
  · obtain ⟨hℓU, hval⟩ := hp' ℓ hℓ h2 hL
    simp only [σ, dif_pos hℓU, hval]

/-- Harmonic-weighted pigeonhole for choosing a common `A₀ ≤ M` (Section 4.1):
given `S` and `A : ℕ → ℕ` with `1 ≤ A p ≤ M` for all `p ∈ S`, there exists `A₀ ∈ [1, M]`
such that `|S| ≤ A₀ * |{p ∈ S : A p = A₀}| * (log M + 1)`. -/
theorem select_common_A0 (S : Finset ℕ) (hS : S.Nonempty) {M : ℕ} (hM : 1 ≤ M)
    (A : ℕ → ℕ) (hA : ∀ p ∈ S, 1 ≤ A p ∧ A p ≤ M) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ A₀ ≤ M ∧ (S.filter (fun p => A p = A₀)).Nonempty ∧
      (S.card : ℝ) ≤ (A₀ : ℝ) * ((S.filter (fun p => A p = A₀)).card : ℝ) *
        (Real.log (M : ℝ) + 1) := by
  let score : ℕ → ℝ := fun p => (A p : ℝ) * ((S.filter (fun q => A q = A p)).card : ℝ)
  obtain ⟨p₀, hp₀, hmax⟩ := S.exists_max_image score hS
  have hA₀_ge1 : 1 ≤ A p₀ := (hA p₀ hp₀).1
  have hA₀_le : A p₀ ≤ M := (hA p₀ hp₀).2
  refine ⟨A p₀, hA₀_ge1, hA₀_le, ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩, ?_⟩
  have hfib : (S.card : ℝ) = ∑ a ∈ Finset.Icc 1 M, ((S.filter (fun q => A q = a)).card : ℝ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 M) (g := A)
      (fun p hp => Finset.mem_Icc.mpr (hA p hp)) (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1.symm
  have hle_a : ∀ a ∈ Finset.Icc 1 M,
      ((S.filter (fun q => A q = a)).card : ℝ) ≤ score p₀ * (1 / (a : ℝ)) := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    by_cases hne : (S.filter (fun q => A q = a)).Nonempty
    · obtain ⟨q, hq⟩ := hne
      obtain ⟨hqS, hAq⟩ := Finset.mem_filter.mp hq
      have h1 := hmax q hqS
      dsimp only [score] at h1
      rw [hAq] at h1
      rw [mul_one_div, le_div_iff₀ ha_pos, mul_comm]
      exact h1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  calc (S.card : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((S.filter (fun q => A q = a)).card : ℝ) := hfib
    _ ≤ ∑ a ∈ Finset.Icc 1 M, score p₀ * (1 / (a : ℝ)) := Finset.sum_le_sum hle_a
    _ = score p₀ * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ score p₀ * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one M hM) (by dsimp only [score]; positivity)

/-- Universal LCM `L_* = lcm_{f ∈ F} (f² - 1) ∨ lcm_{p ∈ P_rem} ((p² - 1) / Q_p)` from eq. (4.6). -/
def universalLcm (x H₀ γ : ℝ) (F P_rem : Finset ℕ) : ℕ :=
  Nat.lcm (F.lcm (fun p => p ^ 2 - 1))
    (P_rem.lcm (fun p => (p ^ 2 - 1) / bigPart x H₀ γ p))

/-- Packaged output of Section 4.1 + Lemma 4.2 (the reserve). -/
structure ReserveData (x : ℝ) (g D : ℕ) (α γ H₀ : ℝ) (isCaseII : Bool) (d₀ : ℕ) where
  σ : ℕ → Bool
  A₀ : ℕ
  r : ℕ
  L : ℕ
  t : ℕ
  F : Finset ℕ
  P_rem : Finset ℕ
  hA₀_pos : 0 < A₀
  hA₀_le : (A₀ : ℝ) ≤ x ^ (1 / 8 : ℝ)
  hL_eq : L = A₀ * r
  hL_pos : 0 < L
  hL_le : (L : ℝ) ≤ x ^ (1 / 7 : ℝ)
  hL_cop : Nat.Coprime L (g * D)
  ht_ord4 : t ^ 4 ≡ 1 [MOD L]
  hdisj : Disjoint F P_rem
  hF_card : F.card = ⌊x ^ (if isCaseII then (3 * (d₀ : ℝ) - 1) * γ else 99 * γ)⌋₊
  hA₀_dvd_Lstar : A₀ ∣ universalLcm x H₀ γ F P_rem
  hLstar_pos : 0 < universalLcm x H₀ γ F P_rem
  hLstar_log : Real.log (universalLcm x H₀ γ F P_rem : ℝ) ≤
    (8 / γ + 2 * (if isCaseII then (10 * d₀ : ℝ) else 100) + 2) * x ^ γ
  hmem : ∀ p ∈ F ∪ P_rem,
    p.Prime ∧ (x + 1) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
    isSmooth (x ^ α) (p - 1) ∧
    (∀ ℓ ∈ (p - 1).primeFactors, 2 < ℓ → ℓ ∉ (g * D).primeFactors → σ ℓ = true) ∧
    (∀ ℓ ∈ (p + 1).primeFactors, 2 < ℓ → ℓ ∉ (g * D).primeFactors → σ ℓ = false) ∧
    intervalPart x γ (H₀ * γ) (p + 1) = A₀ ∧
    p ≡ t [MOD L] ∧
    Squarefree (bigPart x H₀ γ p) ∧
    ((L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x) ∧
    (isCaseII → (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ^ (1 - 3 * (d₀ : ℝ) * γ)) ∧
    (∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ))

/-- Helper: every `x^γ`-smooth integer `n ≤ X` divides `∏_{ℓ ≤ x^γ, prime} ℓ^(Nat.log ℓ X)`. -/
private lemma smooth_dvd_smoothLcm {y : ℝ} {n X : ℕ} (_hy : 0 ≤ y) (hn : 0 < n) (hnX : n ≤ X)
    (hsm : isSmooth y n) :
    n ∣ ∏ ℓ ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, ℓ ^ (Nat.log ℓ X) := by
  have hfac := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  rw [← hfac]
  have hsub : n.primeFactors ⊆ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime := by
    intro ℓ hℓ
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hsm.2 ℓ hℓ))),
      Nat.prime_of_mem_primeFactors hℓ⟩
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun ℓ hℓ => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hpow_le : ℓ ^ (n.factorization ℓ) ≤ X :=
    (Nat.le_of_dvd hn (Nat.ordProj_dvd n ℓ)).trans hnX
  exact pow_dvd_pow ℓ (Nat.le_log_of_pow_le hℓp.one_lt hpow_le)

/-- Helper: picking `K` distinct elements from a Finset of cardinality `≥ K`. -/
private lemma exists_inj_fin_of_card_ge {S : Finset ℕ} {K : ℕ} (hK : K ≤ S.card) :
    ∃ f : Fin K → ℕ, Function.Injective f ∧ ∀ i : Fin K, f i ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hK
  let e : Fin K ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨fun i => (e i).1, fun i j hEq => e.injective (Subtype.ext hEq), fun i => hTS (e i).2⟩

/-- Helper: product of pairwise coprime natural divisors divides `n`. -/
private lemma nat_prod_dvd_of_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hc : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)))
    (hd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hc (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (hc.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- Helper for Lemma 4.2 (Steps 1–2): sign selection outside `g D`, common `A₀ ≤ x^(1/8)`,
modulus `L = A₀ r ≤ x^(1/7)` coprime to `g D`, residue `t mod L` of order `≤ 4`, and
lower bound `|S₂| ≥ x^(1 - δ₀ - 3 δ_gap) / L`. -/
private lemma reserve_sign_and_A0
    {x α γ H₀ δ₀ δ_gap ε_ω C_ω : ℝ} {g D a d₀ : ℕ} {isCaseII : Bool}
    (hγ0 : 0 < γ) (hH₀_lt : H₀ * γ < b0)
    (hd₀_case : isCaseII = true → 40 < d₀ ∧ H₀ = 4 * (d₀ : ℝ))
    (hδ_gap_pos : 0 < δ_gap) (hδ_gap_lt1 : δ_gap < 1)
    (hε_ω_pos : 0 < ε_ω) (h2ε : 2 * ε_ω = δ_gap)
    (hC_ω : 0 < C_ω)
    (hω_bd : ∀ n : ℕ, 0 < n → (2 : ℝ) ^ n.primeFactors.card ≤ C_ω * (n : ℝ) ^ ε_ω)
    (hx100 : 100 ≤ x) (hxγ_ge4 : 4 ≤ x ^ γ)
    (hC_log_le : (4 * C_ω * (2 : ℝ) ^ (2 * ε_ω) * ((2 : ℝ) / δ_gap) ^ 2 + 1) ≤ x ^ δ_gap)
    (hg : 0 < g) (hD : 0 < D) (hgD_lt_xγ : ((g * D : ℕ) : ℝ) < x ^ γ)
    (wp : WindowPrimes x g D a α γ H₀ isCaseII d₀)
    (P₀ : Finset ℕ) (hP₀_sub : P₀ ⊆ wp.S)
    (hP₀_card : x ^ (1 - δ₀) / (wp.r : ℝ) ≤ (P₀.card : ℝ)) :
    ∃ (σ : ℕ → Bool) (A₀ t : ℕ) (S₁ S₂ : Finset ℕ),
      S₁ ⊆ P₀ ∧
      (∀ p ∈ S₁,
        (∀ ℓ ∈ (p - 1).primeFactors, 2 < ℓ → ℓ ∉ (g * D).primeFactors → σ ℓ = true) ∧
        (∀ ℓ ∈ (p + 1).primeFactors, 2 < ℓ → ℓ ∉ (g * D).primeFactors → σ ℓ = false)) ∧
      S₂ = S₁.filter (fun p => intervalPart x γ (H₀ * γ) (p + 1) = A₀) ∧
      1 ≤ A₀ ∧ (A₀ : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      S₂.Nonempty ∧
      0 < A₀ * wp.r ∧
      ((A₀ * wp.r : ℕ) : ℝ) ≤ x ^ (1 / 7 : ℝ) ∧
      Nat.Coprime (A₀ * wp.r) (g * D) ∧
      t ^ 4 ≡ 1 [MOD A₀ * wp.r] ∧
      (∀ p ∈ S₂, p ≡ t [MOD A₀ * wp.r]) ∧
      (∀ p ∈ S₂, A₀ ∣ p + 1) ∧
      (∀ ℓ ∈ A₀.primeFactors, x ^ γ < (ℓ : ℝ)) ∧
      x ^ (1 - δ₀ - 3 * δ_gap) / ((A₀ * wp.r : ℕ) : ℝ) ≤ (S₂.card : ℝ) := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at this
  have hP₀_odd : ∀ p ∈ P₀, p.Prime ∧ 2 < p := fun p hp => by
    have hm := wp.hmem p (hP₀_sub hp)
    refine ⟨hm.1, ?_⟩
    have : (2 : ℝ) < (p : ℝ) := by linarith only [hm.2.1, hx100]
    exact_mod_cast this
  obtain ⟨σ, S₁, hS₁_sub, hS₁_sign, hS₁_sum⟩ := sign_selection_exists P₀ (g * D).primeFactors hP₀_odd
  have h2ω_le : ∀ p ∈ P₀, (2 : ℝ) ^ (p ^ 2 - 1).primeFactors.card ≤ C_ω * x ^ (2 * ε_ω) := by
    intro p hp
    have hm := wp.hmem p (hP₀_sub hp)
    have hp2 : 2 < p := (hP₀_odd p hp).2
    have hpos : 0 < p ^ 2 - 1 := by
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    have hle : ((p ^ 2 - 1 : ℕ) : ℝ) ≤ x ^ (2 : ℕ) := by
      have h1 : (p : ℝ) ≤ x := hm.2.2.1
      have h2 : ((p ^ 2 - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : p ^ 2 - 1 ≤ p ^ 2 := Nat.sub_le _ _
        exact_mod_cast this
      exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg p) h1 2)
    calc (2 : ℝ) ^ (p ^ 2 - 1).primeFactors.card
        ≤ C_ω * ((p ^ 2 - 1 : ℕ) : ℝ) ^ ε_ω := hω_bd (p ^ 2 - 1) hpos
      _ ≤ C_ω * (x ^ (2 : ℕ)) ^ ε_ω :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hε_ω_pos.le) hC_ω.le
      _ = C_ω * x ^ (2 * ε_ω) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, Nat.cast_ofNat]
  have hS₁_card : (P₀.card : ℝ) / (C_ω * x ^ (2 * ε_ω)) ≤ (S₁.card : ℝ) := by
    refine le_trans ?_ hS₁_sum
    have hconst : (P₀.card : ℝ) / (C_ω * x ^ (2 * ε_ω)) =
        ∑ _p ∈ P₀, (1 : ℝ) / (C_ω * x ^ (2 * ε_ω)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hconst]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (h2ω_le p hp)
  have hr_pos : 0 < wp.r := by
    have hrs := wp.hr_spec
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs; omega
    · simp only [hC, ↓reduceIte] at hrs; exact hrs.1.pos
  have hS₁_ne : S₁.Nonempty := by
    have hP₀_pos : 0 < (P₀.card : ℝ) :=
      lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hxpos _) (Nat.cast_pos.mpr hr_pos)) hP₀_card
    have hS₁_pos : 0 < (S₁.card : ℝ) :=
      lt_of_lt_of_le (div_pos hP₀_pos (mul_pos hC_ω (Real.rpow_pos_of_pos hxpos _))) hS₁_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hS₁_pos)
  set M_A : ℕ := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hM_A_ge1 : 1 ≤ M_A := Nat.le_floor (by
    have := Real.one_le_rpow (by linarith only [hx100] : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simpa using this)
  obtain ⟨A₀, hA₀_ge1, hA₀_leM, hS₂_ne, hS₂_bd⟩ :=
    select_common_A0 S₁ hS₁_ne hM_A_ge1 (fun p => intervalPart x γ (H₀ * γ) (p + 1)) fun p hp =>
      ⟨intervalPart_pos x γ (H₀ * γ) (p + 1),
       Nat.le_floor (wp.hmem p (hP₀_sub (hS₁_sub hp))).2.2.2.2.2.2.1⟩
  set S₂ := S₁.filter (fun p => intervalPart x γ (H₀ * γ) (p + 1) = A₀)
  have hA₀_le : (A₀ : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
    (by exact_mod_cast hA₀_leM : (A₀ : ℝ) ≤ (M_A : ℝ)).trans (Nat.floor_le (by positivity))
  set L : ℕ := A₀ * wp.r
  have hL_pos : 0 < L := Nat.mul_pos hA₀_ge1 hr_pos
  have hA₀_dvd_p1 : ∀ p ∈ S₂, A₀ ∣ p + 1 := fun p hp => by
    rw [← (Finset.mem_filter.mp hp).2]
    exact intervalPart_dvd (Nat.succ_ne_zero p)
  have hA₀_primes_gt : ∀ ℓ ∈ A₀.primeFactors, x ^ γ < (ℓ : ℝ) := by
    obtain ⟨p₀, hp₀⟩ := hS₂_ne
    intro ℓ hℓ
    have hAeq : A₀ = intervalPart x γ (H₀ * γ) (p₀ + 1) := (Finset.mem_filter.mp hp₀).2.symm
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓd : ℓ ∣ intervalPart x γ (H₀ * γ) (p₀ + 1) := hAeq ▸ Nat.dvd_of_mem_primeFactors hℓ
    obtain ⟨q, hq, hℓq⟩ := (hℓp.prime.dvd_finsetProd_iff _).mp hℓd
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hℓ_eq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓp hqp).mp (hℓp.dvd_of_dvd_pow hℓq)
    rw [hℓ_eq]; exact (Finset.mem_filter.mp hq).2.1
  have hA₀_cop_r : Nat.Coprime A₀ wp.r := by
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
      rw [hrs.1]; exact Nat.coprime_one_right A₀
    · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
      refine (hrs.1.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      obtain ⟨p₀, hp₀⟩ := hS₂_ne
      have hm := wp.hmem p₀ (hP₀_sub (hS₁_sub (Finset.mem_filter.mp hp₀).1))
      simp only [hC, ↓reduceIte] at hm
      have hr_p1 : wp.r ∣ p₀ + 1 := hd.trans (hA₀_dvd_p1 p₀ hp₀)
      have hr_p2 : wp.r ∣ p₀ ^ 2 + 1 := by
        have hmod : p₀ ≡ wp.t_r [MOD wp.r] := by
          rw [Nat.ModEq, hm.2.2.2.2.2.2.2.2, Nat.mod_eq_of_lt hrs.2.2.2.1]
        exact (((hmod.pow 2).add_right 1).dvd_iff (dvd_refl _)).mpr hrs.2.2.2.2
      have hd2 : wp.r ∣ 2 := by
        have h1 : wp.r ∣ (p₀ + 1) * (p₀ - 1) := dvd_mul_of_dvd_left hr_p1 (p₀ - 1)
        have h2 : (p₀ ^ 2 + 1) - (p₀ + 1) * (p₀ - 1) = 2 := by
          have hp1 : 1 ≤ p₀ := hm.1.one_lt.le
          have hle : (p₀ + 1) * (p₀ - 1) ≤ p₀ ^ 2 + 1 := by
            cases p₀ with
            | zero => simp
            | succ m => simp; nlinarith
          zify [hp1, hle]; ring
        exact h2 ▸ Nat.dvd_sub hr_p2 h1
      have hr_le2 := Nat.le_of_dvd (by omega) hd2
      have hxr : (2 : ℝ) < (wp.r : ℝ) := lt_of_le_of_lt (by
        have h2 : x ^ γ ≤ x ^ ((d₀ : ℝ) * γ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by
            have : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (hd₀_case hC).1
            nlinarith only [this, hγ0])
        linarith only [hxγ_ge4, h2]) hrs.2.1
      have : 2 < wp.r := by exact_mod_cast hxr
      omega
  have hL_cop : Nat.Coprime L (g * D) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.coprime_of_dvd fun q hq hqA hqgD => ?_
      have hq1 : x ^ γ < (q : ℝ) := hA₀_primes_gt q (Nat.mem_primeFactors.mpr ⟨hq, hqA, by omega⟩)
      have hq2 : (q : ℝ) ≤ ((g * D : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hg hD) hqgD
      linarith only [hq1, hq2, hgD_lt_xγ]
    · rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
        rw [hrs.1]; exact Nat.coprime_one_left _
      · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
        refine hrs.1.coprime_iff_not_dvd.mpr fun hd => ?_
        have h1 : (wp.r : ℝ) ≤ ((g * D : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hg hD) hd
        have h2 : x ^ γ ≤ x ^ ((d₀ : ℝ) * γ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by
            have : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (hd₀_case hC).1
            nlinarith only [this, hγ0])
        linarith only [hrs.2.1, h1, h2, hgD_lt_xγ]
  have hL_le : (L : ℝ) ≤ x ^ (1 / 7 : ℝ) := by
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
      dsimp only [L]; rw [hrs.1, mul_one]
      exact hA₀_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num))
    · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
      have hH := (hd₀_case hC).2
      dsimp only [L]; push_cast
      calc (A₀ : ℝ) * (wp.r : ℝ)
          ≤ x ^ (1 / 8 : ℝ) * x ^ (2 * (d₀ : ℝ) * γ) :=
            mul_le_mul hA₀_le hrs.2.2.1 (Nat.cast_nonneg _) (by positivity)
        _ = x ^ (1 / 8 + 2 * (d₀ : ℝ) * γ) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ (1 / 7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by
            unfold b0 at hH₀_lt; rw [hH] at hH₀_lt; linarith only [hH₀_lt])
  let t : ℕ := (Nat.chineseRemainder hA₀_cop_r (A₀ - 1) wp.t_r).val
  have ht_modA : t ≡ A₀ - 1 [MOD A₀] := (Nat.chineseRemainder hA₀_cop_r (A₀ - 1) wp.t_r).property.1
  have ht_modr : t ≡ wp.t_r [MOD wp.r] := (Nat.chineseRemainder hA₀_cop_r (A₀ - 1) wp.t_r).property.2
  have ht_ord4 : t ^ 4 ≡ 1 [MOD L] := by
    rw [show L = A₀ * wp.r from rfl, ← Nat.modEq_and_modEq_iff_modEq_mul hA₀_cop_r]
    refine ⟨?_, ?_⟩
    · have h1 : t + 1 ≡ 0 [MOD A₀] := by
        have h := ht_modA.add_right 1
        rw [Nat.sub_add_cancel hA₀_ge1] at h
        exact h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      have h2 : A₀ ∣ t + 1 := Nat.modEq_zero_iff_dvd.mp h1
      by_cases ht0 : t = 0
      · rw [ht0] at h2; have hA1 : A₀ = 1 := Nat.dvd_one.mp h2; subst hA1; exact Nat.modEq_one
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have heq : t ^ 4 = (t + 1) * ((t - 1) * (t ^ 2 + 1)) + 1 := by zify [ht1]; ring
        have hmul : A₀ ∣ (t + 1) * ((t - 1) * (t ^ 2 + 1)) := dvd_mul_of_dvd_left h2 _
        rw [heq]; simpa using (Nat.modEq_zero_iff_dvd.mpr hmul).add_right 1
    · rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
        rw [hrs.1]; exact Nat.modEq_one
      · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
        have hsq : wp.r ∣ t ^ 2 + 1 :=
          (((ht_modr.pow 2).add_right 1).dvd_iff (dvd_refl _)).mpr hrs.2.2.2.2
        have h4 : wp.r ∣ (t ^ 2 + 1) * (t ^ 2 - 1) := dvd_mul_of_dvd_left hsq _
        by_cases ht0 : t = 0
        · rw [ht0] at hsq; have := Nat.dvd_one.mp hsq; exact absurd this hrs.1.ne_one
        · have heq : t ^ 4 = (t ^ 2 + 1) * (t ^ 2 - 1) + 1 := by
            have : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t (Nat.pos_of_ne_zero ht0)
            zify [this]; ring
          rw [heq]; simpa using (Nat.modEq_zero_iff_dvd.mpr h4).add_right 1
  have hp_modL : ∀ p ∈ S₂, p ≡ t [MOD L] := by
    intro p hp
    rw [show L = A₀ * wp.r from rfl, ← Nat.modEq_and_modEq_iff_modEq_mul hA₀_cop_r]
    refine ⟨?_, ?_⟩
    · refine Nat.ModEq.trans ?_ ht_modA.symm
      obtain ⟨k, hk⟩ := hA₀_dvd_p1 p hp
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk
        · exact hpos
      have heq : p = A₀ * (k - 1) + (A₀ - 1) := by
        have : A₀ * k = A₀ * (k - 1) + A₀ := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hk_pos]
        omega
      rw [heq]
      have h0 : A₀ * (k - 1) + (A₀ - 1) ≡ 0 + (A₀ - 1) [MOD A₀] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right A₀ (k - 1))).add_right (A₀ - 1)
      simpa only [zero_add] using h0
    · refine Nat.ModEq.trans ?_ ht_modr.symm
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
        rw [hrs.1]; exact Nat.modEq_one
      · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
        have hm := wp.hmem p (hP₀_sub (hS₁_sub (Finset.mem_filter.mp hp).1))
        simp only [hC, ↓reduceIte] at hm
        rw [Nat.ModEq, hm.2.2.2.2.2.2.2.2, Nat.mod_eq_of_lt hrs.2.2.2.1]
  have hS₂_card : x ^ (1 - δ₀ - 3 * δ_gap) / (L : ℝ) ≤ (S₂.card : ℝ) := by
    have hlogM_le : Real.log (M_A : ℝ) + 1 ≤ 2 * Real.log x := by
      have h1 : (M_A : ℝ) ≤ x := (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      have h2 : Real.log (M_A : ℝ) ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hM_A_ge1) h1
      linarith only [h2, hlogx_ge1]
    have hden_le : C_ω * x ^ (2 * ε_ω) * (Real.log (M_A : ℝ) + 1) ≤ x ^ (3 * δ_gap) := by
      have hlog_bd : Real.log x ≤ ((1 : ℝ) / δ_gap) * x ^ δ_gap := by
        have h1 := log_rpow_le_rpow (by linarith only [hx100] : (1 : ℝ) ≤ x) one_pos hδ_gap_pos
        simpa only [Real.rpow_one] using h1
      have hcoef_le : 2 * C_ω * ((1 : ℝ) / δ_gap) ≤
          4 * C_ω * (2 : ℝ) ^ (2 * ε_ω) * ((2 : ℝ) / δ_gap) ^ 2 + 1 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ε_ω) := Real.one_le_rpow (by norm_num) (by linarith only [hε_ω_pos])
        have h2 : (1 : ℝ) / δ_gap ≤ ((2 : ℝ) / δ_gap) ^ 2 := by
          have hge1 : 1 ≤ (2 : ℝ) / δ_gap := by rw [one_le_div hδ_gap_pos]; linarith only [hδ_gap_lt1]
          calc (1 : ℝ) / δ_gap ≤ (2 : ℝ) / δ_gap := div_le_div_of_nonneg_right (by norm_num) hδ_gap_pos.le
            _ ≤ ((2 : ℝ) / δ_gap) ^ 2 := le_self_pow₀ hge1 (by norm_num)
        have hprod : 2 * C_ω * ((1 : ℝ) / δ_gap) ≤
            (4 * C_ω * (2 : ℝ) ^ (2 * ε_ω)) * ((2 : ℝ) / δ_gap) ^ 2 :=
          mul_le_mul (by nlinarith only [h1, hC_ω]) h2 (by positivity) (by positivity)
        linarith only [hprod]
      calc C_ω * x ^ (2 * ε_ω) * (Real.log (M_A : ℝ) + 1)
          ≤ C_ω * x ^ (2 * ε_ω) * (2 * Real.log x) :=
            mul_le_mul_of_nonneg_left hlogM_le (by positivity)
        _ ≤ C_ω * x ^ (2 * ε_ω) * (2 * (((1 : ℝ) / δ_gap) * x ^ δ_gap)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_bd (by norm_num)) (by positivity)
        _ = (2 * C_ω * ((1 : ℝ) / δ_gap)) * (x ^ δ_gap * x ^ δ_gap) := by rw [h2ε]; ring
        _ ≤ (4 * C_ω * (2 : ℝ) ^ (2 * ε_ω) * ((2 : ℝ) / δ_gap) ^ 2 + 1) * (x ^ δ_gap * x ^ δ_gap) :=
            mul_le_mul_of_nonneg_right hcoef_le (by positivity)
        _ ≤ x ^ δ_gap * (x ^ δ_gap * x ^ δ_gap) := mul_le_mul_of_nonneg_right hC_log_le (by positivity)
        _ = x ^ (3 * δ_gap) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
    have hL_cast : (L : ℝ) = (A₀ : ℝ) * (wp.r : ℝ) := by dsimp only [L]; push_cast; rfl
    have h1 : (P₀.card : ℝ) ≤ (A₀ : ℝ) * (S₂.card : ℝ) * (C_ω * x ^ (2 * ε_ω) * (Real.log (M_A : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_right hS₁_card (mul_nonneg hC_ω.le (Real.rpow_nonneg hxpos.le (2 * ε_ω)))
      rw [div_mul_cancel₀ _ (mul_pos hC_ω (Real.rpow_pos_of_pos hxpos (2 * ε_ω))).ne'] at hmul
      calc (P₀.card : ℝ) ≤ (S₁.card : ℝ) * (C_ω * x ^ (2 * ε_ω)) := hmul
        _ ≤ ((A₀ : ℝ) * (S₂.card : ℝ) * (Real.log (M_A : ℝ) + 1)) * (C_ω * x ^ (2 * ε_ω)) :=
            mul_le_mul_of_nonneg_right hS₂_bd (by positivity)
        _ = _ := by ring
    have h2 : x ^ (1 - δ₀) / (wp.r : ℝ) ≤ (A₀ : ℝ) * (S₂.card : ℝ) * x ^ (3 * δ_gap) :=
      hP₀_card.trans (h1.trans (mul_le_mul_of_nonneg_left hden_le (by positivity)))
    rw [div_le_iff₀ (Nat.cast_pos.mpr hr_pos)] at h2
    rw [div_le_iff₀ (Nat.cast_pos.mpr hL_pos), hL_cast]
    have hsplit : x ^ (1 - δ₀) = x ^ (1 - δ₀ - 3 * δ_gap) * x ^ (3 * δ_gap) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    rw [hsplit] at h2
    have h3 : x ^ (1 - δ₀ - 3 * δ_gap) * x ^ (3 * δ_gap) ≤
        ((S₂.card : ℝ) * ((A₀ : ℝ) * (wp.r : ℝ))) * x ^ (3 * δ_gap) := by linarith only [h2]
    exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hxpos _)
  exact ⟨σ, A₀, t, S₁, S₂, hS₁_sub, hS₁_sign, rfl, hA₀_ge1, hA₀_le, hS₂_ne, hL_pos,
    hL_le, hL_cop, ht_ord4, hp_modL, hA₀_dvd_p1, hA₀_primes_gt, hS₂_card⟩

/-- Helper for Lemma 4.2 (Step 5): proves `A₀ ∣ L_*`, `0 < L_*`, and
`log L_* ≤ (8 / γ + 2 K + 2) * x^γ` via `L_* ∣ M_sm^2 * M_big` and PNT at `x^γ`. -/
private lemma reserve_universal_lcm_bound
    {x α γ H₀ : ℝ} {g D a d₀ K A₀ y_res u_res : ℕ} {isCaseII : Bool}
    (hγ0 : 0 < γ) (hα_lt : α < γ / 2) (hγ_lt1 : γ < 1)
    (hK_eq : (K : ℝ) = if isCaseII then (10 * d₀ : ℝ) else 100)
    (hx100 : 100 ≤ x) (hlogx_ge2 : 2 ≤ Real.log x) (hlogx_le_xγ2 : Real.log x ≤ x ^ (γ / 2) / 2)
    (hpi_bd : |(((Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime).card : ℝ) /
      (x ^ γ / Real.log (x ^ γ)) - 1| ≤ 1)
    (wp : WindowPrimes x g D a α γ H₀ isCaseII d₀)
    (S₂ F P_rem : Finset ℕ)
    (hS₂_sub : S₂ ⊆ wp.S)
    (hF_sub : F ⊆ S₂) (hP_sub : P_rem ⊆ S₂) (hF_ne : F.Nonempty)
    (hA₀_ge1 : 1 ≤ A₀) (hA₀_eq : ∀ p ∈ S₂, intervalPart x γ (H₀ * γ) (p + 1) = A₀)
    (hA₀_dvd_p1 : ∀ p ∈ S₂, A₀ ∣ p + 1)
    (hy_pos : 0 < y_res) (hy_eq : y_res = ⌊x ^ γ / Real.log x⌋₊)
    (l_of : ℕ → Fin K → ℕ) (E_of : ℕ → ℕ)
    (hu_res : u_res ∈ S₂)
    (hl_prime : ∀ p ∈ S₂, ∀ i : Fin K, (l_of p i).Prime)
    (hl_mem : ∀ p ∈ S₂, ∀ i : Fin K, l_of p i ∈ Finset.Icc 1 (⌊x⌋₊ + 1))
    (hE_mem : ∀ p ∈ S₂, E_of p ∈ Finset.Icc 1 (⌊x⌋₊ + 1))
    (hfact_p1 : ∀ p ∈ S₂, A₀ * E_of p * (∏ i : Fin K, l_of p i) = p + 1)
    (hF_label : ∀ f ∈ F, E_of f = E_of u_res ∧ ∀ i : Fin K, idx y_res (l_of f i) = idx y_res (l_of u_res i)) :
    A₀ ∣ universalLcm x H₀ γ F P_rem ∧
    0 < universalLcm x H₀ γ F P_rem ∧
    Real.log (universalLcm x H₀ γ F P_rem : ℝ) ≤
      (8 / γ + 2 * (if isCaseII then (10 * d₀ : ℝ) else 100) + 2) * x ^ γ := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith only [hlogx_ge2]
  set X_res : ℕ := ⌊x⌋₊ + 1
  set Lstar : ℕ := universalLcm x H₀ γ F P_rem
  have hS₂_gt2 : ∀ p ∈ S₂, 2 < p := fun p hp => by
    have hm := wp.hmem p (hS₂_sub hp)
    have : (2 : ℝ) < (p : ℝ) := by linarith only [hm.2.1, hx100]
    exact_mod_cast this
  have hA₀_dvd_Lstar : A₀ ∣ Lstar := by
    obtain ⟨f, hf⟩ := hF_ne
    have hA_f1 : A₀ ∣ f + 1 := hA₀_dvd_p1 f (hF_sub hf)
    have hf_pos : 1 ≤ f := (wp.hmem f (hS₂_sub (hF_sub hf))).1.one_lt.le
    have hf2 : 1 ≤ f ^ 2 := by nlinarith
    have hf1_dvd : f + 1 ∣ f ^ 2 - 1 := ⟨f - 1, by zify [hf_pos, hf2]; ring⟩
    exact (hA_f1.trans hf1_dvd).trans ((Finset.dvd_lcm hf).trans (Nat.dvd_lcm_left _ _))
  have hLstar_pos : 0 < Lstar := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1' : F.lcm (fun p => p ^ 2 - 1) ≠ 0 := by
      intro hz
      obtain ⟨f', hf', hf'0⟩ := Finset.lcm_eq_zero_iff.mp hz
      have hp2 : 2 < f' := hS₂_gt2 f' (hF_sub hf')
      have : 4 ≤ f' ^ 2 := by nlinarith
      omega
    have h2' : P_rem.lcm (fun p => (p ^ 2 - 1) / bigPart x H₀ γ p) ≠ 0 := by
      intro hz
      obtain ⟨p', hp', hp'0⟩ := Finset.lcm_eq_zero_iff.mp hz
      have hp2 : 2 < p' := hS₂_gt2 p' (hP_sub hp')
      have hle_sq : p' + 1 ≤ p' ^ 2 - 1 := by
        have : p' + 2 ≤ p' ^ 2 := by nlinarith
        omega
      have hQ_le : bigPart x H₀ γ p' ≤ p' ^ 2 - 1 :=
        (Nat.le_of_dvd (Nat.succ_pos p') (bigPart_dvd x H₀ γ p')).trans hle_sq
      exact (Nat.div_pos hQ_le (bigPart_pos x H₀ γ p')).ne' hp'0
    exact Nat.lcm_ne_zero h1' h2' h0
  set M_sm : ℕ := ∏ ℓ ∈ (Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime, ℓ ^ (Nat.log ℓ X_res)
  set j_u : Fin K → ℕ := fun i => idx y_res (l_of u_res i)
  set M_int : ℕ := ∏ i : Fin K, intervalProduct y_res (j_u i)
  set M_big : ℕ := A₀ * E_of u_res * M_int
  have hM_sm_pos : 0 < M_sm := Finset.prod_pos fun _ℓ hℓ => pow_pos (Finset.mem_filter.mp hℓ).2.pos _
  have hM_int_bounds : 0 < M_int ∧ M_int ≤ (2 * X_res) ^ (K * y_res) := by
    refine common_multiple_size j_u fun i => ?_
    have hl_mem_u := Finset.mem_Icc.mp (hl_mem u_res hu_res i)
    refine ⟨(idx_bounds hl_mem_u.1).1, ?_⟩
    have hint := (idx_interval hy_pos hl_mem_u.1).1
    have hy_le_X : y_res ≤ X_res := by
      have h1 : (y_res : ℝ) ≤ x ^ γ / Real.log x := by rw [hy_eq]; exact Nat.floor_le (by positivity)
      have h2 : x ^ γ / Real.log x ≤ x := (div_le_self (by positivity) hlogx_ge1).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hγ_lt1.le).trans (by rw [Real.rpow_one]))
      have h3 : (y_res : ℝ) ≤ (X_res : ℝ) := h1.trans (h2.trans (by
        have := (Nat.lt_floor_add_one x).le; dsimp only [X_res]; push_cast; linarith only [this]))
      exact_mod_cast h3
    have hmul : j_u i * y_res = (j_u i - 1) * y_res + y_res := by
      have h1 := (idx_bounds (y := y_res) hl_mem_u.1).1
      rw [← Nat.add_one_mul, Nat.sub_add_cancel h1]
    dsimp only [j_u] at hmul ⊢
    omega
  have hM_big_pos : 0 < M_big :=
    Nat.mul_pos (Nat.mul_pos hA₀_ge1 (Finset.mem_Icc.mp (hE_mem u_res hu_res)).1) hM_int_bounds.1
  have hLstar_dvd : Lstar ∣ M_sm ^ 2 * M_big := by
    refine Nat.lcm_dvd (Finset.lcm_dvd fun f hf => ?_) (Finset.lcm_dvd fun p hp => ?_)
    · have hf2 := hF_sub hf
      have hm := wp.hmem f (hS₂_sub hf2)
      have hfm1_sm : isSmooth (x ^ γ) (f - 1) :=
        ⟨hm.2.2.2.2.1.1, fun ℓ hℓ => (hm.2.2.2.2.1.2 ℓ hℓ).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hα_lt, hγ0]))⟩
      have hfm1_le : f - 1 ≤ X_res := by
        have : f ≤ ⌊x⌋₊ := Nat.le_floor hm.2.2.1
        dsimp only [X_res]; omega
      have hdvd1 : f - 1 ∣ M_sm := smooth_dvd_smoothLcm (by positivity) hm.2.2.2.2.1.1 hfm1_le hfm1_sm
      have hlab := hF_label f hf
      have hprod_dvd : (∏ i : Fin K, l_of f i) ∣ M_int :=
        common_multiple hy_pos (l_of f) j_u (fun i => (hl_prime f hf2 i).pos) hlab.2
      have hdvd2 : f + 1 ∣ M_big := by
        rw [← hfact_p1 f hf2, hlab.1]
        exact Nat.mul_dvd_mul_left (A₀ * E_of u_res) hprod_dvd
      have hsq_eq : f ^ 2 - 1 = (f - 1) * (f + 1) := by
        have hf1 : 1 ≤ f := hm.1.one_lt.le
        have hf2 : 1 ≤ f ^ 2 := by nlinarith
        zify [hf1, hf2]; ring
      rw [hsq_eq]
      exact (Nat.mul_dvd_mul hdvd1 hdvd2).trans (Nat.mul_dvd_mul_right (dvd_pow_self M_sm (by omega : 2 ≠ 0)) M_big)
    · have hp2 : p ∈ S₂ := hP_sub hp
      have hm := wp.hmem p (hS₂_sub hp2)
      have hpm1_sm : isSmooth (x ^ γ) (p - 1) :=
        ⟨hm.2.2.2.2.1.1, fun ℓ hℓ => (hm.2.2.2.2.1.2 ℓ hℓ).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hα_lt, hγ0]))⟩
      have hpm1_le : p - 1 ≤ X_res := by
        have : p ≤ ⌊x⌋₊ := Nat.le_floor hm.2.2.1
        dsimp only [X_res]; omega
      have hdvd1 : p - 1 ∣ M_sm := smooth_dvd_smoothLcm (by positivity) hm.2.2.2.2.1.1 hpm1_le hpm1_sm
      set Qp := bigPart x H₀ γ p
      have hQ_dvd : Qp ∣ p + 1 := bigPart_dvd x H₀ γ p
      have hA_eq : intervalPart x γ (H₀ * γ) (p + 1) = A₀ := hA₀_eq p hp2
      have hAQ_cop : Nat.Coprime A₀ Qp := hA_eq ▸ intervalPart_coprime_bigPart x H₀ γ p
      have hAQ_dvd : A₀ * Qp ∣ p + 1 := hAQ_cop.mul_dvd_of_dvd_of_dvd (hA₀_dvd_p1 p hp2) hQ_dvd
      have hA_dvd_div : A₀ ∣ (p + 1) / Qp := by
        obtain ⟨k, hk⟩ := hAQ_dvd
        refine ⟨k, ?_⟩
        have hk' : p + 1 = Qp * (A₀ * k) := by rw [hk]; ring
        rw [hk', Nat.mul_div_cancel_left _ (bigPart_pos x H₀ γ p)]
      set R_sm := ((p + 1) / Qp) / A₀
      have hR_sm_eq : R_sm * A₀ = (p + 1) / Qp := Nat.div_mul_cancel hA_dvd_div
      have hR_sm_pos : 0 < R_sm := by
        by_contra h0; push Not at h0
        have hR0 : R_sm = 0 := Nat.eq_zero_of_le_zero h0
        rw [hR0, zero_mul] at hR_sm_eq
        have hQ_le : Qp ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hQ_dvd
        exact (Nat.div_pos hQ_le (bigPart_pos x H₀ γ p)).ne' hR_sm_eq.symm
      have hR_sm_le : R_sm ≤ X_res := by
        have hp_le : p + 1 ≤ X_res := by
          have : p ≤ ⌊x⌋₊ := Nat.le_floor hm.2.2.1
          dsimp only [X_res]; omega
        exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hp_le)
      have hR_sm_smooth : isSmooth (x ^ γ) R_sm := by
        refine ⟨hR_sm_pos, fun ℓ hℓ => ?_⟩
        by_contra hgt; push Not at hgt
        have hℓp := Nat.prime_of_mem_primeFactors hℓ
        have hℓ_dvd_R : ℓ ∣ R_sm := Nat.dvd_of_mem_primeFactors hℓ
        have hℓ_dvd_p1 : ℓ ∣ p + 1 := by
          have h1 : R_sm * (A₀ * Qp) = p + 1 := by
            calc R_sm * (A₀ * Qp) = (R_sm * A₀) * Qp := by ring
              _ = ((p + 1) / Qp) * Qp := by rw [hR_sm_eq]
              _ = p + 1 := Nat.div_mul_cancel hQ_dvd
          exact hℓ_dvd_R.trans ⟨A₀ * Qp, h1.symm⟩
        have hnosq : ¬ ℓ ^ 2 ∣ p + 1 := hm.2.2.2.2.2.1 ℓ hℓp hgt
        by_cases hleH : (ℓ : ℝ) ≤ x ^ (H₀ * γ)
        · have hℓ_dvd_A : ℓ ∣ A₀ := by
            rw [← hA_eq]; unfold intervalPart
            have hmem : ℓ ∈ (p + 1).primeFactors.filter (fun (q : ℕ) => x ^ γ < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (H₀ * γ)) :=
              Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓ_dvd_p1, Nat.succ_ne_zero p⟩, hgt, hleH⟩
            have hv : 0 < (p + 1).factorization ℓ :=
              Nat.Prime.factorization_pos_of_dvd hℓp (Nat.succ_ne_zero p) hℓ_dvd_p1
            exact (dvd_pow_self ℓ hv.ne').trans (Finset.dvd_prod_of_mem _ hmem)
          have hℓ2 : ℓ ^ 2 ∣ p + 1 := by
            rw [sq]
            have h1 := Nat.mul_dvd_mul hℓ_dvd_R hℓ_dvd_A
            rw [hR_sm_eq] at h1
            exact h1.trans (Nat.div_dvd_of_dvd hQ_dvd)
          exact hnosq hℓ2
        · push Not at hleH
          have hℓ_dvd_Q : ℓ ∣ Qp := by
            unfold Qp bigPart
            exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓ_dvd_p1, Nat.succ_ne_zero p⟩, hleH⟩)
          have hℓ2 : ℓ ^ 2 ∣ p + 1 := by
            rw [sq]
            have h1 : ℓ ∣ (p + 1) / Qp := hℓ_dvd_R.trans ⟨A₀, hR_sm_eq.symm⟩
            have h2 := Nat.mul_dvd_mul h1 hℓ_dvd_Q
            rwa [Nat.div_mul_cancel hQ_dvd] at h2
          exact hnosq hℓ2
      have hdvd2 : R_sm ∣ M_sm := smooth_dvd_smoothLcm (by positivity) hR_sm_pos hR_sm_le hR_sm_smooth
      have hdiv_eq : (p ^ 2 - 1) / Qp = (p - 1) * ((p + 1) / Qp) := by
        have hp1 : 1 ≤ p := hm.1.one_lt.le
        have hp2 : 1 ≤ p ^ 2 := by nlinarith
        have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp1, hp2]; ring
        rw [hsq, Nat.mul_div_assoc _ hQ_dvd]
      rw [hdiv_eq, ← hR_sm_eq]
      have hA_dvd_Mbig : A₀ ∣ M_big := by
        dsimp only [M_big]; exact ⟨E_of u_res * M_int, by ring⟩
      calc (p - 1) * (R_sm * A₀) = ((p - 1) * R_sm) * A₀ := by ring
        _ ∣ (M_sm * M_sm) * M_big := Nat.mul_dvd_mul (Nat.mul_dvd_mul hdvd1 hdvd2) hA_dvd_Mbig
        _ = M_sm ^ 2 * M_big := by rw [sq]
  have hLstar_log : Real.log (Lstar : ℝ) ≤
      (8 / γ + 2 * (if isCaseII then (10 * d₀ : ℝ) else 100) + 2) * x ^ γ := by
    have hle_M : (Lstar : ℝ) ≤ (M_sm : ℝ) ^ 2 * (M_big : ℝ) := by
      have hnat := Nat.le_of_dvd (Nat.mul_pos (pow_pos hM_sm_pos 2) hM_big_pos) hLstar_dvd
      exact_mod_cast hnat
    have hlog_le : Real.log (Lstar : ℝ) ≤ 2 * Real.log (M_sm : ℝ) + Real.log (M_big : ℝ) := by
      calc Real.log (Lstar : ℝ)
          ≤ Real.log ((M_sm : ℝ) ^ 2 * (M_big : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr hLstar_pos) hle_M
        _ = 2 * Real.log (M_sm : ℝ) + Real.log (M_big : ℝ) := by
            rw [Real.log_mul (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM_sm_pos.ne'))
              (Nat.cast_ne_zero.mpr hM_big_pos.ne'), Real.log_pow]
            push_cast; rfl
    have hX_le2x : (X_res : ℝ) ≤ 2 * x := by
      have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
      dsimp only [X_res]; push_cast; linarith only [this, hx100]
    have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hxpos.ne']
      have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith only [hlog2_lt1, hlogx_ge1]
    have hlog4x : Real.log (4 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hxpos.ne']
      have hlog4 : Real.log 4 < 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith only [this]
      linarith only [hlog4, hlogx_ge2]
    have hlog_Msm : 2 * Real.log (M_sm : ℝ) ≤ (8 / γ) * x ^ γ := by
      have hpi := (abs_le.mp hpi_bd).2
      have hlogxγ : Real.log (x ^ γ) = γ * Real.log x := Real.log_rpow hxpos γ
      have hpi_le : (((Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤
          2 * (x ^ γ / (γ * Real.log x)) := by
        have hden_pos : 0 < x ^ γ / Real.log (x ^ γ) :=
          div_pos (Real.rpow_pos_of_pos hxpos γ) (by rw [hlogxγ]; exact mul_pos hγ0 hlogx_pos)
        have h1 : (((Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime).card : ℝ) /
            (x ^ γ / Real.log (x ^ γ)) ≤ 2 := by linarith only [hpi]
        have h2 := (div_le_iff₀ hden_pos).mp h1
        rw [hlogxγ] at h2; linarith only [h2]
      have hM_log : Real.log (M_sm : ℝ) ≤
          (((Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime).card : ℝ) * (2 * Real.log x) := by
        dsimp only [M_sm]
        rw [Nat.cast_prod, Real.log_prod fun ℓ hℓ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (Finset.mem_filter.mp hℓ).2.ne_zero)]
        calc ∑ ℓ ∈ (Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime, Real.log ((ℓ ^ Nat.log ℓ X_res : ℕ) : ℝ)
            ≤ ∑ _ℓ ∈ (Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime, (2 * Real.log x) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              have hℓp := (Finset.mem_filter.mp hℓ).2
              have hpow_le : ℓ ^ Nat.log ℓ X_res ≤ X_res :=
                Nat.pow_log_le_self ℓ (by dsimp only [X_res]; omega)
              have h1 : Real.log ((ℓ ^ Nat.log ℓ X_res : ℕ) : ℝ) ≤ Real.log (X_res : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (pow_pos hℓp.pos _)) (by exact_mod_cast hpow_le)
              exact h1.trans ((Real.log_le_log (by dsimp only [X_res]; positivity) hX_le2x).trans hlog2x)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc 2 * Real.log (M_sm : ℝ)
          ≤ 2 * ((((Finset.range (⌊x ^ γ⌋₊ + 1)).filter Nat.Prime).card : ℝ) * (2 * Real.log x)) :=
            mul_le_mul_of_nonneg_left hM_log (by norm_num)
        _ ≤ 2 * ((2 * (x ^ γ / (γ * Real.log x))) * (2 * Real.log x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpi_le (by positivity)) (by norm_num)
        _ = (8 / γ) * x ^ γ := by field_simp [hγ0.ne', hlogx_pos.ne']; ring
    have hlog_Mbig : Real.log (M_big : ℝ) ≤ (2 * (K : ℝ) + 2) * x ^ γ := by
      have hAE_le : ((A₀ * E_of u_res : ℕ) : ℝ) ≤ 2 * x := by
        have h1 : A₀ * E_of u_res ≤ A₀ * E_of u_res * ∏ i : Fin K, l_of u_res i :=
          Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => (hl_prime u_res hu_res i).pos)
        have h2 : u_res + 1 ≤ X_res := by
          have := (wp.hmem u_res (hS₂_sub hu_res)).2.2.1
          have : u_res ≤ ⌊x⌋₊ := Nat.le_floor this
          dsimp only [X_res]; omega
        rw [hfact_p1 u_res hu_res] at h1
        have hcast : ((A₀ * E_of u_res : ℕ) : ℝ) ≤ (X_res : ℝ) := by exact_mod_cast h1.trans h2
        exact hcast.trans hX_le2x
      have hlog_AE : Real.log ((A₀ * E_of u_res : ℕ) : ℝ) ≤ 2 * x ^ γ := by
        have h1 : Real.log ((A₀ * E_of u_res : ℕ) : ℝ) ≤ Real.log (2 * x) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hA₀_ge1 (Finset.mem_Icc.mp (hE_mem u_res hu_res)).1)) hAE_le
        have h2 : Real.log x ≤ x ^ γ :=
          hlogx_le_xγ2.trans (by
            have h3 : x ^ (γ / 2) ≤ x ^ γ :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ0])
            linarith only [h3, Real.rpow_pos_of_pos hxpos (γ / 2)])
        linarith only [h1, hlog2x, h2]
      have hlog_int : Real.log (M_int : ℝ) ≤ 2 * (K : ℝ) * x ^ γ := by
        have h1 : (M_int : ℝ) ≤ ((2 * X_res : ℕ) : ℝ) ^ (K * y_res) := by exact_mod_cast hM_int_bounds.2
        have h2 : Real.log (M_int : ℝ) ≤ (K : ℝ) * (y_res : ℝ) * Real.log ((2 * X_res : ℕ) : ℝ) := by
          calc Real.log (M_int : ℝ)
              ≤ Real.log (((2 * X_res : ℕ) : ℝ) ^ (K * y_res)) :=
                Real.log_le_log (Nat.cast_pos.mpr hM_int_bounds.1) h1
            _ = ((K * y_res : ℕ) : ℝ) * Real.log ((2 * X_res : ℕ) : ℝ) := by rw [Real.log_pow]
            _ = (K : ℝ) * (y_res : ℝ) * Real.log ((2 * X_res : ℕ) : ℝ) := by rw [Nat.cast_mul]
        have h2X_le : ((2 * X_res : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith only [hX_le2x]
        have hlog2X : Real.log ((2 * X_res : ℕ) : ℝ) ≤ 2 * Real.log x :=
          (Real.log_le_log (by dsimp only [X_res]; positivity) h2X_le).trans hlog4x
        have hy_le : (y_res : ℝ) ≤ x ^ γ / Real.log x := by rw [hy_eq]; exact Nat.floor_le (by positivity)
        calc Real.log (M_int : ℝ)
            ≤ (K : ℝ) * (y_res : ℝ) * Real.log ((2 * X_res : ℕ) : ℝ) := h2
          _ ≤ (K : ℝ) * (x ^ γ / Real.log x) * (2 * Real.log x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy_le (Nat.cast_nonneg K)) hlog2X
                (Real.log_nonneg (by dsimp only [X_res]; norm_cast; omega)) (by positivity)
          _ = 2 * (K : ℝ) * x ^ γ := by field_simp [hlogx_pos.ne']
      have hmul : (M_big : ℝ) = ((A₀ * E_of u_res : ℕ) : ℝ) * (M_int : ℝ) := by
        dsimp only [M_big]; push_cast; rfl
      rw [hmul, Real.log_mul
        (Nat.cast_ne_zero.mpr (Nat.mul_pos hA₀_ge1 (Finset.mem_Icc.mp (hE_mem u_res hu_res)).1).ne')
        (Nat.cast_ne_zero.mpr hM_int_bounds.1.ne')]
      linarith only [hlog_AE, hlog_int]
    rw [← hK_eq]
    linarith only [hlog_le, hlog_Msm, hlog_Mbig]
  exact ⟨hA₀_dvd_Lstar, hLstar_pos, hLstar_log⟩

/-- Helper for Lemma 4.2 (Step 6): verifies eq. (4.4) (`L Q_p ≤ 2 x`, case (ii)
`L Q_p ≤ 2 x^(1 - 3 d₀ γ)`, and `x^(H₀ γ) < q ≤ x^(1 - γ)` for all `q ∣ Q_p`). -/
private lemma reserve_eq_4_4
    {x α γ H₀ : ℝ} {g D a d₀ K A₀ p : ℕ} {isCaseII : Bool}
    (hγ0 : 0 < γ) (hH₀_ge : 40 ≤ H₀)
    (hK_def : K = if isCaseII then 10 * d₀ else 100)
    (hd₀_case : isCaseII = true → 40 < d₀ ∧ H₀ = 4 * (d₀ : ℝ))
    (hx100 : 100 ≤ x) (hxγ_ge4 : 4 ≤ x ^ γ)
    (wp : WindowPrimes x g D a α γ H₀ isCaseII d₀)
    (hp_wp : p ∈ wp.S)
    (hA_eq : intervalPart x γ (H₀ * γ) (p + 1) = A₀)
    (hA₀_dvd_p1 : A₀ ∣ p + 1)
    (l_p : Fin K → ℕ) (hinj : Function.Injective l_p)
    (hli : ∀ i : Fin K, (l_p i).Prime ∧ l_p i ∣ p + 1 ∧ ¬ l_p i ∣ A₀ ∧
      (if isCaseII then x ^ (γ / 2) < (l_p i : ℝ) ∧ (l_p i : ℝ) ≤ x ^ γ
       else x ^ (40 * γ) < (l_p i : ℝ) ∧ (l_p i : ℝ) ≤ x ^ b0)) :
    ((A₀ * wp.r : ℕ) : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
    (isCaseII = true → ((A₀ * wp.r : ℕ) : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ^ (1 - 3 * (d₀ : ℝ) * γ)) ∧
    (∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ)) := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hm := wp.hmem p hp_wp
  have hAQ_dvd : A₀ * bigPart x H₀ γ p ∣ p + 1 :=
    (hA_eq ▸ intervalPart_coprime_bigPart x H₀ γ p).mul_dvd_of_dvd_of_dvd hA₀_dvd_p1 (bigPart_dvd x H₀ γ p)
  have hAQ_le : (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x := by
    have h1 : A₀ * bigPart x H₀ γ p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hAQ_dvd
    have h2 : (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h2, hm.2.2.1, hx100]
  have hLQ_caseII : isCaseII = true → ((A₀ * wp.r : ℕ) : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ^ (1 - 3 * (d₀ : ℝ) * γ) := by
    intro hC
    have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
    have hprod_l_dvd : (∏ i : Fin K, l_p i) ∣ p + 1 :=
      nat_prod_dvd_of_coprime Finset.univ l_p (p + 1)
        (fun i _ j _ hij => (Nat.coprime_primes (hli i).1 (hli j).1).mpr fun hEq => hij (hinj hEq))
        fun i _ => (hli i).2.1
    have hcop_AQ_l : Nat.Coprime (A₀ * bigPart x H₀ γ p) (∏ i : Fin K, l_p i) := by
      refine Nat.Coprime.mul_left
        (Nat.Coprime.prod_right fun i _ => ((hli i).1.coprime_iff_not_dvd.mpr (hli i).2.2.1).symm)
        (Nat.Coprime.prod_right fun i _ => ?_)
      have hli_le : (l_p i : ℝ) ≤ x ^ γ := by
        have := (hli i).2.2.2; simp only [hC, ↓reduceIte] at this; exact this.2
      refine ((hli i).1.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      obtain ⟨q, hq, hlq⟩ := ((hli i).1.prime.dvd_finsetProd_iff _).mp hd
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have heq := (Nat.prime_dvd_prime_iff_eq (hli i).1 hqp).mp hlq
      have hq_gt := (Finset.mem_filter.mp hq).2
      have hx_le : x ^ γ ≤ x ^ (H₀ * γ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by nlinarith only [hH₀_ge, hγ0])
      rw [← heq] at hq_gt; linarith only [hli_le, hq_gt, hx_le]
    have htot_dvd : A₀ * bigPart x H₀ γ p * (∏ i : Fin K, l_p i) ∣ p + 1 :=
      hcop_AQ_l.mul_dvd_of_dvd_of_dvd hAQ_dvd hprod_l_dvd
    have hprod_ge : x ^ (5 * (d₀ : ℝ) * γ) ≤ ((∏ i : Fin K, l_p i : ℕ) : ℝ) := by
      have hK_eq : K = 10 * d₀ := by rw [hK_def, hC]; rfl
      rw [Nat.cast_prod]
      calc x ^ (5 * (d₀ : ℝ) * γ)
          = (x ^ (γ / 2)) ^ K := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, hK_eq]; push_cast; congr 1; ring
        _ = ∏ _i : Fin K, x ^ (γ / 2) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin K, (l_p i : ℝ) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
            have := (hli i).2.2.2; simp only [hC, ↓reduceIte] at this; exact this.1.le
    have htot_le : (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) * x ^ (5 * (d₀ : ℝ) * γ) ≤ 2 * x := by
      have h1 : ((A₀ * bigPart x H₀ γ p * ∏ i : Fin K, l_p i : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.le_of_dvd (Nat.succ_pos p) htot_dvd
      push_cast at h1
      have h2 : (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) * x ^ (5 * (d₀ : ℝ) * γ) ≤
          (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) * ((∏ i : Fin K, l_p i : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      push_cast at h2; linarith only [h1, h2, hm.2.2.1, hx100]
    have hAQ_bd : (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ^ (1 - 5 * (d₀ : ℝ) * γ) := by
      have h1 : (A₀ : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ (2 * x) / x ^ (5 * (d₀ : ℝ) * γ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)]; exact htot_le
      refine h1.trans_eq ?_
      rw [mul_div_assoc, Real.rpow_sub hxpos, Real.rpow_one]
    push_cast
    calc (A₀ : ℝ) * (wp.r : ℝ) * (bigPart x H₀ γ p : ℝ)
        = ((A₀ : ℝ) * (bigPart x H₀ γ p : ℝ)) * (wp.r : ℝ) := by ring
      _ ≤ (2 * x ^ (1 - 5 * (d₀ : ℝ) * γ)) * x ^ (2 * (d₀ : ℝ) * γ) :=
          mul_le_mul hAQ_bd hrs.2.2.1 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * x ^ (1 - 3 * (d₀ : ℝ) * γ) := by
          rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
  have hLQ_le : ((A₀ * wp.r : ℕ) : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x := by
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
      rw [hrs.1, mul_one]; exact hAQ_le
    · refine (hLQ_caseII hC).trans ?_
      have h1 : x ^ (1 - 3 * (d₀ : ℝ) * γ) ≤ x := by
        calc x ^ (1 - 3 * (d₀ : ℝ) * γ) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by
                have : (0 : ℝ) ≤ 3 * (d₀ : ℝ) * γ := by positivity
                linarith only [this])
          _ = x := Real.rpow_one x
      linarith only [h1]
  have hQ_primes : ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨ℓ, hℓ, hqℓ⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqd
    have hℓp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1
    have hq_eq : q = ℓ := (Nat.prime_dvd_prime_iff_eq hqp hℓp).mp hqℓ
    have hq_gt : x ^ (H₀ * γ) < (q : ℝ) := hq_eq ▸ (Finset.mem_filter.mp hℓ).2
    refine ⟨hq_gt, ?_⟩
    have hq_dvd_p1 : q ∣ p + 1 := hqd.trans (bigPart_dvd x H₀ γ p)
    have hli_gt : ∀ i : Fin K, x ^ (γ / 2) < (l_p i : ℝ) := fun i => by
      have := (hli i).2.2.2
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at this
        exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ0])) this.1
      · simp only [hC, ↓reduceIte] at this; exact this.1
    have hK_ge4 : 4 ≤ K := by
      rw [hK_def]; rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · simp [hC]
      · simp [hC]; have := (hd₀_case hC).1; omega
    let idx4 : Finset (Fin K) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hidx4_card : idx4.card = 4 := by
      have h01 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin K) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h03 : (⟨0, by omega⟩ : Fin K) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin K) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h13 : (⟨1, by omega⟩ : Fin K) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
      have h23 : (⟨2, by omega⟩ : Fin K) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
      simp [idx4, h01, h02, h03, h12, h13, h23]
    let idx_ne4 := idx4.filter (fun i => l_p i ≠ q)
    have hne_ge3 : 3 ≤ idx_ne4.card := by
      have hbad_le1 : (idx4.filter (fun i => l_p i = q)).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj =>
          hinj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      have hsum := Finset.card_filter_add_card_filter_not (s := idx4) (p := fun i => l_p i = q)
      change (idx4.filter (fun i => l_p i = q)).card + idx_ne4.card = idx4.card at hsum
      omega
    obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq hne_ge3
    have hT3_dvd : q * (∏ i ∈ T3, l_p i) ∣ p + 1 := by
      have hT3_prod : (∏ i ∈ T3, l_p i) ∣ p + 1 :=
        nat_prod_dvd_of_coprime T3 l_p (p + 1)
          (fun i _ j _ hij => (Nat.coprime_primes (hli i).1 (hli j).1).mpr fun hEq => hij (hinj hEq))
          fun i _ => (hli i).2.1
      have hc_qT3 : Nat.Coprime q (∏ i ∈ T3, l_p i) :=
        Nat.Coprime.prod_right fun i hi =>
          (Nat.coprime_primes hqp (hli i).1).mpr ((Finset.mem_filter.mp (hT3_sub hi)).2).symm
      exact hc_qT3.mul_dvd_of_dvd_of_dvd hq_dvd_p1 hT3_prod
    have hT3_ge : 2 * x ^ γ ≤ ((∏ i ∈ T3, l_p i : ℕ) : ℝ) := by
      have h2_le : 2 ≤ x ^ (γ / 2) := by
        have hsq : x ^ (γ / 2) * x ^ (γ / 2) = x ^ γ := by rw [← Real.rpow_add hxpos]; congr 1; ring
        nlinarith only [hxγ_ge4, hsq, Real.rpow_pos_of_pos hxpos (γ / 2)]
      rw [Nat.cast_prod]
      calc 2 * x ^ γ ≤ x ^ (γ / 2) * x ^ γ := mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = (x ^ (γ / 2)) ^ (3 : ℕ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
            congr 1; push_cast; ring
        _ = ∏ _i ∈ T3, x ^ (γ / 2) := by rw [Finset.prod_const, hT3_card]
        _ ≤ ∏ i ∈ T3, (l_p i : ℝ) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => (hli_gt i).le
    have hq_mul : (q : ℝ) * (2 * x ^ γ) ≤ 2 * x := by
      have h1 : ((q * ∏ i ∈ T3, l_p i : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.le_of_dvd (Nat.succ_pos p) hT3_dvd
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left hT3_ge (Nat.cast_nonneg q)
      push_cast at h2; linarith only [h1, h2, hm.2.2.1, hx100]
    have hq_xγ : (q : ℝ) * x ^ γ ≤ x := by linarith only [hq_mul]
    have h1 : (q : ℝ) ≤ x / x ^ γ := (le_div_iff₀ (Real.rpow_pos_of_pos hxpos γ)).mpr hq_xγ
    exact h1.trans_eq (by rw [Real.rpow_sub hxpos, Real.rpow_one])
  exact ⟨hLQ_le, hLQ_caseII, hQ_primes⟩

/-- **Section 4.1 & Lemma 4.2 (the reserve)**:
Given ANY retained subcollection `P₀ ⊆ wp.S` of size `≥ x ^ (1 - δ₀) / r` (allowing
Frobenius-class restriction in Section 9), selects signs `σ`, common `A₀`, progression
`t mod L` (`L = A₀ r`, `ord_L(t) ≤ 4`), and disjoint lists `F, P_rem ⊆ P₀` with
`|F| = ⌊x^λ⌋₊`, `|P_rem| ≥ x^{1 - δ} / L`, `A₀ ∣ L_*`, and `log L_* ≤ C_γ x^γ`. -/
theorem lem_reserve
    (hPM : HasPNTAndMertens)
    {α γ H₀ R₁ δ₀ δ : ℝ} (isCaseII : Bool) (d₀ : ℕ)
    (_hα0 : 0 < α) (hγ0 : 0 < γ) (hα_lt : α < γ / 2)
    (hH₀_ge : 40 ≤ H₀) (hH₀_lt : H₀ * γ < b0)
    (hH₀_caseI : isCaseII = false → H₀ = 40)
    (hd₀_case : isCaseII = true → 40 < d₀ ∧ H₀ = 4 * (d₀ : ℝ))
    (hR₁ : 0 < R₁) (hδ₀ : 0 < δ₀) (hδ_gap : 2 * δ₀ < δ) (hδ_small : δ < γ / 2) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ g D a : ℕ, 0 < g → 0 < D → ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ →
          ∀ wp : WindowPrimes x g D a α γ H₀ isCaseII d₀,
            ∀ P₀ : Finset ℕ, P₀ ⊆ wp.S →
              x ^ (1 - δ₀) / (wp.r : ℝ) ≤ (P₀.card : ℝ) →
              ∃ rd : ReserveData x g D α γ H₀ isCaseII d₀,
                rd.r = wp.r ∧
                rd.F ∪ rd.P_rem ⊆ P₀ ∧
                x ^ (1 - δ) / (rd.L : ℝ) ≤ (rd.P_rem.card : ℝ) := by
  set K : ℕ := if isCaseII then 10 * d₀ else 100
  set lam : ℝ := if isCaseII then (3 * (d₀ : ℝ) - 1) * γ else 99 * γ
  have hK_pos : 0 < K := by
    dsimp only [K]; split_ifs with h
    · have := (hd₀_case h).1; omega
    · omega
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; split_ifs with h
    · have : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (hd₀_case h).1
      nlinarith only [this, hγ0]
    · linarith only [hγ0]
  have hlam_le_half : lam ≤ 1 / 2 := by
    dsimp only [lam]; split_ifs with h
    · have hH := (hd₀_case h).2
      unfold b0 at hH₀_lt; rw [hH] at hH₀_lt; linarith only [hH₀_lt, hγ0]
    · unfold b0 at hH₀_lt; nlinarith only [hH₀_lt, hH₀_ge, hγ0]
  have hγ_le_b0 : γ < 1 / 400000 := by
    unfold b0 at hH₀_lt; nlinarith only [hH₀_lt, hH₀_ge, hγ0]
  obtain ⟨_, _, _, hPNT⟩ := hPM
  obtain ⟨x_pnt, hx_pnt, hpi_bd⟩ := hPNT 1 one_pos
  set ε_ω : ℝ := (δ - 2 * δ₀) / 8
  have hε_ω_pos : 0 < ε_ω := by dsimp only [ε_ω]; linarith only [hδ_gap]
  obtain ⟨C_ω, hC_ω, hω_bd⟩ := base_pow_omega_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hε_ω_pos
  set δ_gap : ℝ := (δ - 2 * δ₀) / 4
  have hδ_gap_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith only [hδ_gap]
  have hδ_gap_lt1 : δ_gap < 1 := by dsimp only [δ_gap]; linarith only [hδ₀, hδ_small, hγ_le_b0]
  let C_log : ℝ := 4 * C_ω * (2 : ℝ) ^ (2 * ε_ω) * ((2 : ℝ) / δ_gap) ^ 2 + 1
  let C_res : ℝ := (2 : ℝ) ^ (3 * K + 3) * ((((2 * K + 2 : ℕ) : ℝ) / (γ / 4)) ^ (2 * K + 2)) + 1
  let K_gD : ℝ := (R₁ / (γ / 2)) ^ R₁ + 1
  let x₀ : ℝ :=
    max (max (max 100 (x_pnt ^ (1 / γ))) (max (Real.exp (2 / γ)) ((4 : ℝ) ^ (1 / γ))))
      (max (max (C_log ^ (1 / δ_gap)) (C_res ^ (4 / γ)))
        (max (K_gD ^ (2 / γ)) (max ((4 : ℝ) ^ (1 / (γ / 4))) ((16 : ℝ) ^ (1 / (1 / 4 : ℝ))))))
  refine ⟨x₀, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _),
    fun x hx g D a hg hD hgD_bd wp P₀ hP₀_sub hP₀_card => ?_⟩
  have hx100 : 100 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx)
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have h1' : Real.exp (2 / γ) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
    have h2' := Real.log_le_log (Real.exp_pos _) h1'
    rw [Real.log_exp] at h2'
    have : (2 : ℝ) ≤ 2 / γ := by rw [le_div_iff₀ hγ0]; linarith only [hγ_le_b0]
    linarith only [h2', this]
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith only [hlogx_ge2]
  have hxγ_pnt : x_pnt ≤ x ^ γ := by
    have h1 : x_pnt ^ (1 / γ) ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx)
    calc x_pnt = (x_pnt ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul (by linarith only [hx_pnt]), one_div_mul_cancel hγ0.ne', Real.rpow_one]
      _ ≤ x ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ0.le
  have hxγ_ge4 : 4 ≤ x ^ γ := by
    have h1 : (4 : ℝ) ^ (1 / γ) ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hx)
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ0.ne', Real.rpow_one]
      _ ≤ x ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ0.le
  have hC_log_le : C_log ≤ x ^ δ_gap := by
    have h1 : C_log ^ (1 / δ_gap) ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx)
    have hCp : 0 < C_log := by dsimp only [C_log]; positivity
    calc C_log = (C_log ^ (1 / δ_gap)) ^ δ_gap := by
          rw [← Real.rpow_mul hCp.le, one_div_mul_cancel hδ_gap_pos.ne', Real.rpow_one]
      _ ≤ x ^ δ_gap := Real.rpow_le_rpow (by positivity) h1 hδ_gap_pos.le
  have hCres_le : C_res ≤ x ^ (γ / 4) := by
    have h1' : C_res ^ (4 / γ) ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx)
    have hCp : 0 < C_res := by dsimp only [C_res]; positivity
    calc C_res = (C_res ^ (4 / γ)) ^ (γ / 4) := by
          rw [← Real.rpow_mul hCp.le, show (4 / γ) * (γ / 4) = 1 by field_simp [hγ0.ne'], Real.rpow_one]
      _ ≤ x ^ (γ / 4) := Real.rpow_le_rpow (by positivity) h1' (by linarith only [hγ0])
  have hlogx_le_xγ2 : Real.log x ≤ x ^ (γ / 2) / 2 := by
    have hlog1 : Real.log x ≤ (1 / (γ / 4)) * x ^ (γ / 4) := by
      have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (γ / 4))
      rw [Real.log_rpow hxpos] at h4
      calc Real.log x = (1 / (γ / 4)) * ((γ / 4) * Real.log x) := by field_simp [hγ0.ne']
        _ ≤ (1 / (γ / 4)) * x ^ (γ / 4) := mul_le_mul_of_nonneg_left (by linarith only [h4]) (by positivity)
    have hC_ge : 2 * (1 / (γ / 4)) ≤ C_res := by
      have h1' : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * K + 3) := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (3 * K + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2' : (1 : ℝ) / (γ / 4) ≤ ((2 * K + 2 : ℕ) : ℝ) / (γ / 4) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ 2 * K + 2)) (by linarith only [hγ0])
      have h3' : 1 ≤ ((2 * K + 2 : ℕ) : ℝ) / (γ / 4) := by
        rw [one_le_div (by linarith only [hγ0])]
        have : (1 : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * K + 2)
        linarith only [this, hγ_le_b0]
      have h4' : ((2 * K + 2 : ℕ) : ℝ) / (γ / 4) ≤ (((2 * K + 2 : ℕ) : ℝ) / (γ / 4)) ^ (2 * K + 2) :=
        le_self_pow₀ h3' (by omega)
      have hprod : 2 * (1 / (γ / 4)) ≤
          (2 : ℝ) ^ (3 * K + 3) * (((2 * K + 2 : ℕ) : ℝ) / (γ / 4)) ^ (2 * K + 2) :=
        mul_le_mul (by linarith only [h1']) (h2'.trans h4') (by positivity) (by positivity)
      dsimp only [C_res]; linarith only [hprod]
    calc Real.log x ≤ (1 / (γ / 4)) * x ^ (γ / 4) := hlog1
      _ ≤ (x ^ (γ / 4) / 2) * x ^ (γ / 4) := mul_le_mul_of_nonneg_right (by linarith only [hC_ge, hCres_le]) (by positivity)
      _ = x ^ (γ / 2) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hxpos]; congr 2; ring
  have hgD_lt_xγ : ((g * D : ℕ) : ℝ) < x ^ γ := by
    have hK_le : K_gD ≤ x ^ (γ / 2) := by
      have h1 : K_gD ^ (2 / γ) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hx)
      have hKp : 0 < K_gD := by dsimp only [K_gD]; positivity
      calc K_gD = (K_gD ^ (2 / γ)) ^ (γ / 2) := by
            rw [← Real.rpow_mul hKp.le, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ0.ne'], Real.rpow_one]
        _ ≤ x ^ (γ / 2) := Real.rpow_le_rpow (by positivity) h1 (by linarith only [hγ0])
    have hstrict : (R₁ / (γ / 2)) ^ R₁ < K_gD := by dsimp only [K_gD]; linarith
    calc ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ := hgD_bd
      _ ≤ (R₁ / (γ / 2)) ^ R₁ * x ^ (γ / 2) := log_rpow_le_rpow (by linarith only [hx100]) hR₁ (by linarith only [hγ0])
      _ < K_gD * x ^ (γ / 2) := mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hxpos _)
      _ ≤ x ^ (γ / 2) * x ^ (γ / 2) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = x ^ γ := by rw [← Real.rpow_add hxpos]; congr 1; ring
  -- Steps 1–2 via helper `reserve_sign_and_A0`
  obtain ⟨σ, A₀, t, S₁, S₂, hS₁_sub, hS₁_sign, hS₂_def, hA₀_ge1, hA₀_le, hS₂_ne,
    hL_pos, hL_le, hL_cop, ht_ord4, hp_modL, hA₀_dvd_p1, hA₀_primes_gt, hS₂_card⟩ :=
    reserve_sign_and_A0 hγ0 hH₀_lt hd₀_case hδ_gap_pos hδ_gap_lt1 hε_ω_pos
      (by dsimp only [ε_ω, δ_gap]; ring) hC_ω hω_bd hx100 hxγ_ge4 hC_log_le
      hg hD hgD_lt_xγ wp P₀ hP₀_sub hP₀_card
  set L : ℕ := A₀ * wp.r
  have hS₂_sub_S₁ : S₂ ⊆ S₁ := by rw [hS₂_def]; exact Finset.filter_subset _ _
  have hS₂_sub_wp : S₂ ⊆ wp.S := (hS₂_sub_S₁.trans hS₁_sub).trans hP₀_sub
  have hA₀_eq : ∀ p ∈ S₂, intervalPart x γ (H₀ * γ) (p + 1) = A₀ := fun p hp => by
    rw [hS₂_def] at hp; exact (Finset.mem_filter.mp hp).2
  have hr_pos : 0 < wp.r := by
    have hrs := wp.hr_spec
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs; omega
    · simp only [hC, ↓reduceIte] at hrs; exact hrs.1.pos
  -- Step 3: Apply Williams.Reserve.large_reserve on S₂!
  set X_res : ℕ := ⌊x⌋₊ + 1
  set y_res : ℕ := ⌊x ^ γ / Real.log x⌋₊
  have hy_ge2 : 2 ≤ y_res := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogx_pos]
    calc (2 : ℝ) * Real.log x ≤ 2 * (x ^ (γ / 2) / 2) := mul_le_mul_of_nonneg_left hlogx_le_xγ2 (by norm_num)
      _ = x ^ (γ / 2) := by ring
      _ ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ0])
  have hy_pos : 0 < y_res := by omega
  have hpick_l : ∀ p ∈ S₂, ∃ l : Fin K → ℕ,
      Function.Injective l ∧
      (∀ i : Fin K, (l i).Prime ∧ l i ∣ p + 1 ∧ ¬ l i ∣ A₀ ∧
        (if isCaseII then x ^ (γ / 2) < (l i : ℝ) ∧ (l i : ℝ) ≤ x ^ γ
         else x ^ (40 * γ) < (l i : ℝ) ∧ (l i : ℝ) ≤ x ^ b0)) := by
    intro p hp
    have hm := wp.hmem p (hS₂_sub_wp hp)
    have hAeq : intervalPart x γ (H₀ * γ) (p + 1) = A₀ := hA₀_eq p hp
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      have hK_le : K ≤ ((intervalPrimes x (40 * γ) b0).filter (fun ℓ => primeDivEvent false ℓ p)).card := by
        dsimp only [K]; simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact hm.2.2.2.2.2.2.2
      obtain ⟨l, hinj, hmem_l⟩ := exists_inj_fin_of_card_ge hK_le
      refine ⟨l, hinj, fun i => ?_⟩
      obtain ⟨hI, hdvd⟩ := Finset.mem_filter.mp (hmem_l i)
      obtain ⟨hlp, hgt, hle⟩ := (mem_intervalPrimes_iff hxpos).mp hI
      refine ⟨hlp, hdvd, fun hdiv => ?_, hgt, hle⟩
      have hdiv' : l i ∣ intervalPart x γ (H₀ * γ) (p + 1) := hAeq.symm ▸ hdiv
      obtain ⟨q, hq, hlq⟩ := (hlp.prime.dvd_finsetProd_iff _).mp hdiv'
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have heq : l i = q := (Nat.prime_dvd_prime_iff_eq hlp hqp).mp (hlp.dvd_of_dvd_pow hlq)
      have hq_le := (Finset.mem_filter.mp hq).2.2
      have hH40 : H₀ = 40 := hH₀_caseI hC
      rw [← heq, hH40] at hq_le
      linarith only [hgt, hq_le]
    · simp only [hC, ↓reduceIte] at hm ⊢
      have hK_le : K ≤ ((intervalPrimes x (γ / 2) γ).filter (fun ℓ => primeDivEvent false ℓ p)).card := by
        dsimp only [K]; simp only [hC, ↓reduceIte]; exact hm.2.2.2.2.2.2.2.1
      obtain ⟨l, hinj, hmem_l⟩ := exists_inj_fin_of_card_ge hK_le
      refine ⟨l, hinj, fun i => ?_⟩
      obtain ⟨hI, hdvd⟩ := Finset.mem_filter.mp (hmem_l i)
      obtain ⟨hlp, hgt, hle⟩ := (mem_intervalPrimes_iff hxpos).mp hI
      refine ⟨hlp, hdvd, fun hdiv => ?_, hgt, hle⟩
      have h1 := hA₀_primes_gt (l i) (Nat.mem_primeFactors.mpr ⟨hlp, hdiv, by omega⟩)
      linarith only [h1, hle]
  let l_of : ℕ → Fin K → ℕ := fun p =>
    if hp : p ∈ S₂ then (hpick_l p hp).choose else fun _ => 1
  have hl_spec : ∀ p ∈ S₂, Function.Injective (l_of p) ∧
      ∀ i : Fin K, (l_of p i).Prime ∧ l_of p i ∣ p + 1 ∧ ¬ l_of p i ∣ A₀ ∧
        (if isCaseII then x ^ (γ / 2) < (l_of p i : ℝ) ∧ (l_of p i : ℝ) ≤ x ^ γ
         else x ^ (40 * γ) < (l_of p i : ℝ) ∧ (l_of p i : ℝ) ≤ x ^ b0) := fun p hp => by
    dsimp only [l_of]; rw [dif_pos hp]; exact (hpick_l p hp).choose_spec
  have hprod_dvd_p1 : ∀ p ∈ S₂, A₀ * (∏ i : Fin K, l_of p i) ∣ p + 1 := by
    intro p hp
    obtain ⟨hinj, hli⟩ := hl_spec p hp
    have hprod_l_dvd : (∏ i : Fin K, l_of p i) ∣ p + 1 :=
      nat_prod_dvd_of_coprime Finset.univ (l_of p) (p + 1)
        (fun i _ j _ hij => (Nat.coprime_primes (hli i).1 (hli j).1).mpr fun hEq => hij (hinj hEq))
        fun i _ => (hli i).2.1
    have hcop_Al : Nat.Coprime A₀ (∏ i : Fin K, l_of p i) :=
      Nat.Coprime.prod_right fun i _ => ((hli i).1.coprime_iff_not_dvd.mpr (hli i).2.2.1).symm
    exact hcop_Al.mul_dvd_of_dvd_of_dvd (hA₀_dvd_p1 p hp) hprod_l_dvd
  let E_of : ℕ → ℕ := fun p => (p + 1) / (A₀ * ∏ i : Fin K, l_of p i)
  have hfact_p1 : ∀ p ∈ S₂, A₀ * E_of p * (∏ i : Fin K, l_of p i) = p + 1 := by
    intro p hp
    have h1 := Nat.mul_div_cancel' (hprod_dvd_p1 p hp)
    dsimp only [E_of]
    calc A₀ * ((p + 1) / (A₀ * ∏ i : Fin K, l_of p i)) * ∏ i : Fin K, l_of p i
        = (A₀ * ∏ i : Fin K, l_of p i) * ((p + 1) / (A₀ * ∏ i : Fin K, l_of p i)) := by ring
      _ = p + 1 := h1
  set b_res : ℕ := if isCaseII then ⌊x ^ (γ / 2)⌋₊ else y_res
  have hb_min : ∀ p ∈ S₂, ∀ i : Fin K, b_res ≤ min y_res (l_of p i) := by
    intro p hp i
    have hli := (hl_spec p hp).2 i
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · simp only [b_res, hC, Bool.false_eq_true, ↓reduceIte]
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at hli
      refine le_min le_rfl ?_
      have hy_le : (y_res : ℝ) ≤ x ^ (40 * γ) := by
        have h1 : (y_res : ℝ) ≤ x ^ γ / Real.log x := Nat.floor_le (by positivity)
        have h2 : x ^ γ / Real.log x ≤ x ^ γ := div_le_self (by positivity) hlogx_ge1
        exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ0])))
      have : (y_res : ℝ) < (l_of p i : ℝ) := lt_of_le_of_lt hy_le hli.2.2.2.1
      exact Nat.le_of_lt (by exact_mod_cast this)
    · simp only [b_res, hC, ↓reduceIte]
      simp only [hC, ↓reduceIte] at hli
      refine le_min ?_ ?_
      · refine Nat.floor_mono ?_
        rw [le_div_iff₀ hlogx_pos]
        calc x ^ (γ / 2) * Real.log x
            ≤ x ^ (γ / 2) * (x ^ (γ / 2) / 2) := mul_le_mul_of_nonneg_left hlogx_le_xγ2 (by positivity)
          _ ≤ x ^ (γ / 2) * x ^ (γ / 2) := by
              have : 0 ≤ x ^ (γ / 2) * x ^ (γ / 2) := by positivity
              linarith only [this]
          _ = x ^ γ := by rw [← Real.rpow_add hxpos]; congr 1; ring
      · exact Nat.le_of_lt ((Nat.floor_lt (by positivity)).mpr hli.2.2.2.1)
  have hE_mem : ∀ p ∈ S₂, E_of p ∈ Finset.Icc 1 X_res := by
    intro p hp
    have hEq := hfact_p1 p hp
    have hp_le : p + 1 ≤ X_res := by
      have : p ≤ ⌊x⌋₊ := Nat.le_floor (wp.hmem p (hS₂_sub_wp hp)).2.2.1
      dsimp only [X_res]; omega
    have hE_pos : 0 < E_of p := by
      by_contra h0; push Not at h0
      have hE0 : E_of p = 0 := Nat.eq_zero_of_le_zero h0
      rw [hE0, mul_zero, zero_mul] at hEq
      exact Nat.succ_ne_zero p hEq.symm
    exact Finset.mem_Icc.mpr ⟨hE_pos, (Nat.div_le_self _ _).trans hp_le⟩
  have hl_mem : ∀ p ∈ S₂, ∀ i : Fin K, l_of p i ∈ Finset.Icc 1 X_res := by
    intro p hp i
    have hli := (hl_spec p hp).2 i
    have hp_le : p + 1 ≤ X_res := by
      have : p ≤ ⌊x⌋₊ := Nat.le_floor (wp.hmem p (hS₂_sub_wp hp)).2.2.1
      dsimp only [X_res]; omega
    exact Finset.mem_Icc.mpr ⟨hli.1.pos, (Nat.le_of_dvd (Nat.succ_pos p) hli.2.1).trans hp_le⟩
  have hsucc_le : ∀ p ∈ S₂, A₀ * E_of p * (∏ i : Fin K, l_of p i) ≤ X_res := by
    intro p hp
    rw [hfact_p1 p hp]
    have : p ≤ ⌊x⌋₊ := Nat.le_floor (wp.hmem p (hS₂_sub_wp hp)).2.2.1
    dsimp only [X_res]; omega
  obtain ⟨u_res, hu_res, F_all, hF_all_sub, hF_all_label, hF_all_bd⟩ :=
    large_reserve S₂ E_of l_of hS₂_ne hE_mem hl_mem hsucc_le hb_min
  -- Verify `⌊x^lam⌋₊ ≤ F_all.card`!
  have hF_all_ge : ⌊x ^ lam⌋₊ ≤ F_all.card := by
    have hH_le : harmonicWeight X_res ≤ 2 * Real.log x := by
      unfold harmonicWeight
      have hX_ge1 : 1 ≤ X_res := by dsimp only [X_res]; omega
      have h1 := harmonic_sum_le_log_add_one X_res hX_ge1
      have hX_le : (X_res : ℝ) ≤ 2 * x := by
        have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
        dsimp only [X_res]; push_cast; linarith only [this, hx100]
      have hlogX : Real.log (X_res : ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log (Nat.cast_pos.mpr hX_ge1) hX_le
      have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
        Real.log_mul (by norm_num) hxpos.ne'
      have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith only [h1, hlogX, hlog2x, hlog2_lt1, hlogx_ge2]
    have hX_le2x : (X_res : ℝ) ≤ 2 * x := by
      have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
      dsimp only [X_res]; push_cast; linarith only [this, hx100]
    have hb_ge : (if isCaseII then x ^ (γ / 2) / 2 else x ^ γ / (2 * Real.log x)) ≤ (b_res : ℝ) := by
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · simp only [b_res, hC, Bool.false_eq_true, ↓reduceIte]
        have h1 : x ^ γ / Real.log x - 1 ≤ (y_res : ℝ) := by
          linarith only [(Nat.lt_floor_add_one (x ^ γ / Real.log x)).le]
        have h2 : (2 : ℝ) ≤ (y_res : ℝ) := by exact_mod_cast hy_ge2
        have hdiv : x ^ γ / (2 * Real.log x) = (x ^ γ / Real.log x) / 2 := by ring
        linarith only [h1, h2, hdiv]
      · simp only [b_res, hC, ↓reduceIte]
        have h1 : 2 ≤ x ^ (γ / 2) := by
          have hsq : x ^ (γ / 2) * x ^ (γ / 2) = x ^ γ := by rw [← Real.rpow_add hxpos]; congr 1; ring
          nlinarith only [hxγ_ge4, hsq, Real.rpow_pos_of_pos hxpos (γ / 2)]
        have hfl_ge2 : 2 ≤ ⌊x ^ (γ / 2)⌋₊ := Nat.le_floor h1
        have hfl_lt : x ^ (γ / 2) < (⌊x ^ (γ / 2)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (2 : ℝ) ≤ (⌊x ^ (γ / 2)⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
        linarith only [hfl_lt, h2]
    have hlog_pow : (Real.log x) ^ (2 * K + 2) ≤
        ((((2 * K + 2 : ℕ) : ℝ) / (γ / 4)) ^ (2 * K + 2)) * x ^ (γ / 4) := by
      have hposK : (0 : ℝ) < ((2 * K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * K + 2)
      have h1 := log_rpow_le_rpow (by linarith only [hx100] : (1 : ℝ) ≤ x) hposK (by linarith only [hγ0] : 0 < γ / 4)
      simpa only [Real.rpow_natCast] using h1
    have hF_real : x ^ lam ≤ (F_all.card : ℝ) := by
      have hA_mul_S2 : x ^ (1 - δ₀ - 3 * δ_gap) / (wp.r : ℝ) ≤ (S₂.card : ℝ) * (A₀ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hS₂_card (Nat.cast_nonneg A₀)
        have hL_cast : (L : ℝ) = (A₀ : ℝ) * (wp.r : ℝ) := by dsimp only [L]; push_cast; rfl
        have hA0_ne : (A₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hL_cast, div_mul_eq_mul_div, mul_comm (x ^ (1 - δ₀ - 3 * δ_gap)),
          mul_div_mul_left _ _ hA0_ne] at h1
        exact h1
      have hnum_le : ((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1) ≤
          ((2 : ℝ) ^ (2 * K + 2) * (Real.log x) ^ (K + 1)) * x := by
        push_cast
        have hH_nn : 0 ≤ harmonicWeight X_res := Finset.sum_nonneg fun _ _ => by positivity
        have hpow_H : harmonicWeight X_res ^ (K + 1) ≤ (2 * Real.log x) ^ (K + 1) :=
          pow_le_pow_left₀ hH_nn hH_le (K + 1)
        calc (2 : ℝ) ^ K * (X_res : ℝ) * harmonicWeight X_res ^ (K + 1)
            ≤ (2 : ℝ) ^ K * (2 * x) * (2 * Real.log x) ^ (K + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX_le2x (by positivity)) hpow_H (pow_nonneg hH_nn _) (by positivity)
          _ = ((2 : ℝ) ^ (2 * K + 2) * (Real.log x) ^ (K + 1)) * x := by
              rw [mul_pow, show 2 * K + 2 = K + 1 + (K + 1) by omega, pow_add, pow_add]; ring
      have hδ_lt_γ2 : δ₀ + 3 * δ_gap < γ / 2 := by
        have : δ₀ + 3 * δ_gap < δ := by dsimp only [δ_gap]; linarith only [hδ_gap, hδ₀]
        linarith only [this, hδ_small]
      have hdenom_small_gen : ∀ m : ℕ, m ≤ 2 * K + 2 → (2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ m ≤ x ^ (γ / 2) := by
        intro m hm
        have hlog_inc : (Real.log x) ^ m ≤ (Real.log x) ^ (2 * K + 2) := pow_le_pow_right₀ hlogx_ge1 hm
        have h2_le : (2 : ℝ) ^ (3 * K + 2) ≤ (2 : ℝ) ^ (3 * K + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ m
            ≤ (2 : ℝ) ^ (3 * K + 3) * (Real.log x) ^ (2 * K + 2) :=
              mul_le_mul h2_le hlog_inc (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ (3 * K + 3) * (((((2 * K + 2 : ℕ) : ℝ) / (γ / 4)) ^ (2 * K + 2)) * x ^ (γ / 4)) :=
              mul_le_mul_of_nonneg_left hlog_pow (by positivity)
          _ ≤ C_res * x ^ (γ / 4) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (by dsimp only [C_res]; linarith) (by positivity)
          _ ≤ x ^ (γ / 4) * x ^ (γ / 4) := mul_le_mul_of_nonneg_right hCres_le (by positivity)
          _ = x ^ (γ / 2) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
        have hK_eq : K = 100 := by dsimp only [K]; simp [hC]
        have hlam_eq : lam = 99 * γ := by dsimp only [lam]; simp [hC]
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hb_ge
        have hr1 : (wp.r : ℝ) = 1 := by rw [hrs.1]; norm_num
        rw [hr1, div_one] at hA_mul_S2
        have hbK : (x ^ γ / (2 * Real.log x)) ^ K ≤ (b_res : ℝ) ^ K :=
          pow_le_pow_left₀ (by positivity) hb_ge K
        have hLHS : x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * γ) / ((2 : ℝ) ^ K * (Real.log x) ^ K) ≤
            (S₂.card : ℝ) * ((A₀ * b_res ^ K : ℕ) : ℝ) := by
          push_cast
          have hpowx : (x ^ γ) ^ K = x ^ ((K : ℝ) * γ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, mul_comm]
          have h1 : x ^ (1 - δ₀ - 3 * δ_gap) * (x ^ γ / (2 * Real.log x)) ^ K =
              x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * γ) / ((2 : ℝ) ^ K * (Real.log x) ^ K) := by
            rw [div_pow, mul_pow, hpowx, mul_div_assoc', ← Real.rpow_add hxpos]
          rw [← h1, ← mul_assoc]
          exact mul_le_mul hA_mul_S2 hbK (by positivity) (by positivity)
        have hcomb : x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * γ) ≤
            (F_all.card : ℝ) * ((2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (2 * K + 1) * x) := by
          have hmul := mul_le_mul_of_nonneg_right (hLHS.trans hF_all_bd) (by positivity : 0 ≤ (2 : ℝ) ^ K * (Real.log x) ^ K)
          rw [div_mul_cancel₀ _ (by positivity)] at hmul
          refine hmul.trans ?_
          have hstep : ((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1) *
              ((2 : ℝ) ^ K * (Real.log x) ^ K) ≤
              (2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (2 * K + 1) * x := by
            calc _ ≤ ((2 : ℝ) ^ (2 * K + 2) * (Real.log x) ^ (K + 1)) * x * ((2 : ℝ) ^ K * (Real.log x) ^ K) :=
                  mul_le_mul_of_nonneg_right hnum_le (by positivity)
              _ = (2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (2 * K + 1) * x := by
                  rw [show 3 * K + 2 = (2 * K + 2) + K by omega, show 2 * K + 1 = (K + 1) + K by omega,
                    pow_add, pow_add]; ring
          calc (F_all.card : ℝ) * (((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1)) *
                ((2 : ℝ) ^ K * (Real.log x) ^ K)
              = (F_all.card : ℝ) * (((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1) *
                  ((2 : ℝ) ^ K * (Real.log x) ^ K)) := by ring
            _ ≤ (F_all.card : ℝ) * ((2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (2 * K + 1) * x) :=
                mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        have hexp_ge : lam + 1 + γ / 2 ≤ 1 - δ₀ - 3 * δ_gap + (K : ℝ) * γ := by
          rw [hlam_eq, hK_eq]; push_cast; linarith only [hδ_lt_γ2]
        have hpow_ge : x ^ lam * (x ^ (γ / 2) * x) ≤ x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * γ) := by
          calc x ^ lam * (x ^ (γ / 2) * x)
              = x ^ (lam + 1 + γ / 2) := by
                  rw [mul_comm (x ^ (γ / 2)) x, ← mul_assoc, ← Real.rpow_add_one hxpos.ne', ← Real.rpow_add hxpos]
            _ ≤ x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * γ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hexp_ge
        have hfin : x ^ lam * (x ^ (γ / 2) * x) ≤ (F_all.card : ℝ) * (x ^ (γ / 2) * x) :=
          hpow_ge.trans (hcomb.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hdenom_small_gen (2 * K + 1) (by omega)) hxpos.le) (Nat.cast_nonneg _)))
        exact le_of_mul_le_mul_right hfin (by positivity)
      · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
        have hK_eq : K = 10 * d₀ := by dsimp only [K]; simp [hC]
        have hlam_eq : lam = (3 * (d₀ : ℝ) - 1) * γ := by dsimp only [lam]; simp [hC]
        simp only [hC, ↓reduceIte] at hb_ge
        have hbK : (x ^ (γ / 2) / 2) ^ K ≤ (b_res : ℝ) ^ K :=
          pow_le_pow_left₀ (by positivity) hb_ge K
        have hLHS : x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * (γ / 2) - 2 * (d₀ : ℝ) * γ) / (2 : ℝ) ^ K ≤
            (S₂.card : ℝ) * ((A₀ * b_res ^ K : ℕ) : ℝ) := by
          push_cast
          have hA_mul' : x ^ (1 - δ₀ - 3 * δ_gap - 2 * (d₀ : ℝ) * γ) ≤ (S₂.card : ℝ) * (A₀ : ℝ) := by
            have h1 : x ^ (1 - δ₀ - 3 * δ_gap) / x ^ (2 * (d₀ : ℝ) * γ) ≤
                x ^ (1 - δ₀ - 3 * δ_gap) / (wp.r : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hr_pos) hrs.2.2.1
            have h2 : x ^ (1 - δ₀ - 3 * δ_gap) / x ^ (2 * (d₀ : ℝ) * γ) =
                x ^ (1 - δ₀ - 3 * δ_gap - 2 * (d₀ : ℝ) * γ) := (Real.rpow_sub hxpos _ _).symm
            rw [← h2]; exact h1.trans hA_mul_S2
          have hpowx : (x ^ (γ / 2)) ^ K = x ^ ((K : ℝ) * (γ / 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, mul_comm]
          have h1 : x ^ (1 - δ₀ - 3 * δ_gap - 2 * (d₀ : ℝ) * γ) * (x ^ (γ / 2) / 2) ^ K =
              x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * (γ / 2) - 2 * (d₀ : ℝ) * γ) / (2 : ℝ) ^ K := by
            rw [div_pow, hpowx, mul_div_assoc', ← Real.rpow_add hxpos]; congr 2; ring
          rw [← h1, ← mul_assoc]
          exact mul_le_mul hA_mul' hbK (by positivity) (by positivity)
        have hcomb : x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * (γ / 2) - 2 * (d₀ : ℝ) * γ) ≤
            (F_all.card : ℝ) * ((2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (K + 1) * x) := by
          have hmul := mul_le_mul_of_nonneg_right (hLHS.trans hF_all_bd) (by positivity : 0 ≤ (2 : ℝ) ^ K)
          rw [div_mul_cancel₀ _ (by positivity)] at hmul
          refine hmul.trans ?_
          have hstep : ((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1) * (2 : ℝ) ^ K ≤
              (2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (K + 1) * x := by
            calc _ ≤ ((2 : ℝ) ^ (2 * K + 2) * (Real.log x) ^ (K + 1)) * x * (2 : ℝ) ^ K :=
                  mul_le_mul_of_nonneg_right hnum_le (by positivity)
              _ = (2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (K + 1) * x := by
                  rw [show 3 * K + 2 = (2 * K + 2) + K by omega, pow_add]; ring
          calc (F_all.card : ℝ) * (((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1)) * (2 : ℝ) ^ K
              = (F_all.card : ℝ) * (((2 ^ K * X_res : ℕ) : ℝ) * harmonicWeight X_res ^ (K + 1) * (2 : ℝ) ^ K) := by ring
            _ ≤ (F_all.card : ℝ) * ((2 : ℝ) ^ (3 * K + 2) * (Real.log x) ^ (K + 1) * x) :=
                mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        have hexp_ge : lam + 1 + γ / 2 ≤ 1 - δ₀ - 3 * δ_gap + (K : ℝ) * (γ / 2) - 2 * (d₀ : ℝ) * γ := by
          rw [hlam_eq, hK_eq]; push_cast; linarith only [hδ_lt_γ2]
        have hpow_ge : x ^ lam * (x ^ (γ / 2) * x) ≤
            x ^ (1 - δ₀ - 3 * δ_gap + (K : ℝ) * (γ / 2) - 2 * (d₀ : ℝ) * γ) := by
          calc x ^ lam * (x ^ (γ / 2) * x)
              = x ^ (lam + 1 + γ / 2) := by
                  rw [mul_comm (x ^ (γ / 2)) x, ← mul_assoc, ← Real.rpow_add_one hxpos.ne', ← Real.rpow_add hxpos]
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hexp_ge
        have hfin : x ^ lam * (x ^ (γ / 2) * x) ≤ (F_all.card : ℝ) * (x ^ (γ / 2) * x) :=
          hpow_ge.trans (hcomb.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hdenom_small_gen (K + 1) (by omega)) hxpos.le) (Nat.cast_nonneg _)))
        exact le_of_mul_le_mul_right hfin (by positivity)
    exact Nat.floor_le_of_le hF_real
  -- Step 4: Reserve `F ⊆ F_all` of exact size `⌊x^lam⌋₊` and set `P_rem = S₂ \ F`!
  obtain ⟨F, hF_sub_all, hF_card⟩ := Finset.exists_subset_card_eq hF_all_ge
  have hF_sub_S2 : F ⊆ S₂ := hF_sub_all.trans hF_all_sub
  set P_rem := S₂ \ F
  have hdisj_FP : Disjoint F P_rem := disjoint_sdiff_self_right
  have hunion_FP : F ∪ P_rem = S₂ := Finset.union_sdiff_of_subset hF_sub_S2
  have hP_rem_card : x ^ (1 - δ) / (L : ℝ) ≤ (P_rem.card : ℝ) := by
    have hcard_eq : P_rem.card + F.card = S₂.card := by
      have := Finset.card_sdiff_add_card_eq_card hF_sub_S2
      omega
    have hF_le : (F.card : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [hF_card]
      exact (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) hlam_le_half)
    have h2_le : 2 * x ^ (1 - δ) / (L : ℝ) ≤ x ^ (1 - δ₀ - 3 * δ_gap) / (L : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
      have h2_x : (2 : ℝ) ≤ x ^ δ_gap := by
        have h2' : (2 : ℝ) ≤ C_log := by
          have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ε_ω) := Real.one_le_rpow (by norm_num) (by linarith only [hε_ω_pos])
          have hB : (1 : ℝ) ≤ ((2 : ℝ) / δ_gap) ^ 2 := by
            have : 1 ≤ (2 : ℝ) / δ_gap := by rw [one_le_div hδ_gap_pos]; linarith only [hδ_gap_lt1]
            exact one_le_pow₀ this
          have hC_ge1 : (1 : ℝ) ≤ C_ω := by
            have := hω_bd 1 one_pos
            simpa using this
          have hprod : (1 : ℝ) ≤ 4 * C_ω * (2 : ℝ) ^ (2 * ε_ω) * ((2 : ℝ) / δ_gap) ^ 2 := by
            have h1 : (1 : ℝ) ≤ 4 * C_ω * (2 : ℝ) ^ (2 * ε_ω) := by nlinarith only [hA, hC_ge1]
            exact (one_mul 1).symm.trans_le (mul_le_mul h1 hB zero_le_one (by positivity))
          dsimp only [C_log]; linarith only [hprod]
        linarith only [h2', hC_log_le]
      calc 2 * x ^ (1 - δ) ≤ x ^ δ_gap * x ^ (1 - δ) := mul_le_mul_of_nonneg_right h2_x (by positivity)
        _ = x ^ (1 - δ + δ_gap) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (1 - δ₀ - 3 * δ_gap) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by dsimp only [δ_gap]; linarith only [hδ₀])
    have hF_le_half : (F.card : ℝ) ≤ x ^ (1 - δ) / (L : ℝ) := by
      have h1 : x ^ (1 / 2 : ℝ) * (L : ℝ) ≤ x ^ (1 / 2 + 1 / 7 : ℝ) := by
        calc x ^ (1 / 2 : ℝ) * (L : ℝ)
            ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 7 : ℝ) := mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = x ^ (1 / 2 + 1 / 7 : ℝ) := (Real.rpow_add hxpos _ _).symm
      have h2 : x ^ (1 / 2 + 1 / 7 : ℝ) ≤ x ^ (1 - δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hδ_small, hγ_le_b0])
      rw [le_div_iff₀ (Nat.cast_pos.mpr hL_pos)]
      exact (mul_le_mul_of_nonneg_right hF_le (Nat.cast_nonneg L)).trans (h1.trans h2)
    have hcast_eq : (P_rem.card : ℝ) + (F.card : ℝ) = (S₂.card : ℝ) := by exact_mod_cast hcard_eq
    have h2div : 2 * (x ^ (1 - δ) / (L : ℝ)) = 2 * x ^ (1 - δ) / (L : ℝ) := by ring
    linarith only [hcast_eq, h2_le, hF_le_half, hS₂_card, h2div]
  have hF_ne : F.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [hF_card]
    exact Nat.floor_pos.mpr (Real.one_le_rpow (by linarith only [hx100]) hlam_pos.le)
  -- Step 5 via helper `reserve_universal_lcm_bound`
  have hK_cast : (K : ℝ) = if isCaseII then (10 * d₀ : ℝ) else 100 := by
    dsimp only [K]; rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC <;> simp [hC]
  obtain ⟨hA₀_dvd_Lstar, hLstar_pos, hLstar_log⟩ :=
    reserve_universal_lcm_bound hγ0 hα_lt (by linarith only [hγ_le_b0]) hK_cast hx100 hlogx_ge2
      hlogx_le_xγ2 (hpi_bd (x ^ γ) hxγ_pnt) wp S₂ F P_rem hS₂_sub_wp hF_sub_S2 Finset.sdiff_subset
      hF_ne hA₀_ge1 hA₀_eq hA₀_dvd_p1 hy_pos rfl l_of E_of hu_res (fun p hp i => ((hl_spec p hp).2 i).1)
      hl_mem hE_mem hfact_p1 (fun f hf => hF_all_label f (hF_sub_all hf))
  -- Step 6: Package `ReserveData` using helper `reserve_eq_4_4`!
  refine ⟨{
    σ := σ
    A₀ := A₀
    r := wp.r
    L := L
    t := t
    F := F
    P_rem := P_rem
    hA₀_pos := hA₀_ge1
    hA₀_le := hA₀_le
    hL_eq := rfl
    hL_pos := hL_pos
    hL_le := hL_le
    hL_cop := hL_cop
    ht_ord4 := ht_ord4
    hdisj := hdisj_FP
    hF_card := hF_card
    hA₀_dvd_Lstar := hA₀_dvd_Lstar
    hLstar_pos := hLstar_pos
    hLstar_log := hLstar_log
    hmem := fun p hp => by
      rw [hunion_FP] at hp
      have hp1 : p ∈ S₁ := hS₂_sub_S₁ hp
      have hm := wp.hmem p (hS₂_sub_wp hp)
      have hsg := hS₁_sign p hp1
      obtain ⟨hinj, hli⟩ := hl_spec p hp
      obtain ⟨hLQ_le, hLQ_caseII, hQ_primes⟩ :=
        reserve_eq_4_4 hγ0 hH₀_ge rfl hd₀_case hx100 hxγ_ge4 wp (hS₂_sub_wp hp)
          (hA₀_eq p hp) (hA₀_dvd_p1 p hp) (l_of p) hinj hli
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hsg.1, hsg.2, hA₀_eq p hp, hp_modL p hp,
        bigPart_squarefree x H₀ γ p, hLQ_le, hLQ_caseII, hQ_primes⟩
  }, rfl, by rw [hunion_FP]; exact hS₂_sub_S₁.trans hS₁_sub, hP_rem_card⟩

end

end Williams.Windows
