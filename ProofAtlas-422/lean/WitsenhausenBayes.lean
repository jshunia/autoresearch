import Mathlib

/-! The Gaussian observation risk has an explicit best decoder. The estimates
below apply to any measurable real state under a probability measure.
They do not require a bound on its moments. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

def w (t y : ℝ) := gaussianPDFReal t 1 y

def bayes (μ : Measure ℝ) (T : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ x, T x * w (T x) y ∂μ) / (∫ x, w (T x) y ∂μ)

theorem w_pos (t y : ℝ) : 0 < w t y :=
  gaussianPDFReal_pos t 1 y one_ne_zero

theorem w_le (t y : ℝ) : w t y ≤ 1 := by
  unfold w gaussianPDFReal
  simp only [NNReal.coe_one, mul_one]
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three])
  exact mul_le_one₀ hc (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y-t)]))

theorem w_sq_le (t y : ℝ) : (y - t)^2 * w t y ≤ 2 := by
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three])
  unfold w gaussianPDFReal
  simp only [NNReal.coe_one, mul_one]
  rw [neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp ((y-t)^2/2), mul_le_of_le_one_right (sq_nonneg (y-t)) hc]

theorem w_moment_le (t y : ℝ) : t^2 * w t y ≤ 4 + 2 * y^2 := by
  have ht : t^2 ≤ 2*(y-t)^2 + 2*y^2 := by nlinarith [sq_nonneg (2*y-t)]
  nlinarith [mul_le_mul_of_nonneg_right ht (w_pos t y).le, w_sq_le t y,
    mul_le_of_le_one_right (sq_nonneg y) (w_le t y)]

theorem w_first_le (t y : ℝ) : ‖t * w t y‖ ≤ 5 + 2 * y^2 := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos t y)]
  have ht : |t| ≤ 1 + t^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t-1), sq_nonneg (t+1)]
  nlinarith [mul_le_mul_of_nonneg_right ht (w_pos t y).le, w_moment_le t y, w_le t y]

theorem w_tendsto {a b : ℕ → ℝ} {x y : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => w (a n) (b n)) atTop (𝓝 (w x y)) := by
  unfold w gaussianPDFReal
  exact tendsto_const_nhds.mul ((((hb.sub ha).pow 2).neg.div_const _).rexp)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ → ℝ}

theorem int_w (hT : Measurable T) (y : ℝ) :
    Integrable (fun x => w (T x) y) μ := by
  refine Integrable.mono' (integrable_const 1) (by unfold w gaussianPDFReal; fun_prop) ?_
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (w_pos _ _)] using w_le (T x) y

theorem int_wt (hT : Measurable T) (y : ℝ) :
    Integrable (fun x => T x * w (T x) y) μ :=
  Integrable.mono' (integrable_const (5+2*y^2)) (by unfold w gaussianPDFReal; fun_prop)
    (ae_of_all _ fun x => w_first_le (T x) y)

theorem int_wtt (hT : Measurable T) (y : ℝ) :
    Integrable (fun x => T x ^ 2 * w (T x) y) μ := by
  refine Integrable.mono' (integrable_const (4+2*y^2)) (by unfold w gaussianPDFReal; fun_prop) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (w_pos _ _).le)]
    exact w_moment_le (T x) y

theorem mass_pos (hT : Measurable T) (y : ℝ) :
    0 < ∫ x, w (T x) y ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (w_pos (T x) y).le) (int_w hT y)).mpr
  have h : Function.support (fun x => w (T x) y) = Set.univ := by
    ext x
    simp [Function.mem_support, (w_pos (T x) y).ne']
  simp [h]

theorem bayes_tendsto {S : ℕ → ℝ → ℝ} (hS : ∀ n, Measurable (S n))
    (hT : Measurable T) (hst : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (T x)))
    {a : ℕ → ℝ} {y : ℝ} (ha : Tendsto a atTop (𝓝 y)) :
    Tendsto (fun n => bayes μ (S n) (a n)) atTop (𝓝 (bayes μ T y)) := by
  unfold bayes
  refine Tendsto.div ?_ ?_ (mass_pos hT y).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => 6 + 2*y^2)
      (Eventually.of_forall fun n => (int_wt (hS n) (a n)).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · have h : ∀ᶠ n in atTop, 5 + 2*(a n)^2 < 6 + 2*y^2 :=
        ((ha.pow 2).const_mul 2 |>.const_add 5).eventually (gt_mem_nhds (by linarith))
      filter_upwards [h] with n hn
      exact ae_of_all _ fun x => (w_first_le (S n x) (a n)).trans hn.le
    · filter_upwards [hst] with x hx
      exact hx.mul (w_tendsto hx ha)
  · refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (int_w (hS n) (a n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_of_pos (w_pos _ _)]
        exact w_le _ _
    · filter_upwards [hst] with x hx
      exact w_tendsto hx ha

theorem bayes_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (hT : Measurable T) :
    Continuous (bayes μ T) := by
  apply continuous_iff_seqContinuous.mpr
  intro a y ha
  exact bayes_tendsto (μ := μ) (S := fun _ => T) (fun _ => hT) hT
    (ae_of_all _ fun _ => tendsto_const_nhds) ha

end ProofGraph.Witsenhausen
