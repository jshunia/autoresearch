import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The edge law lives on the nonnegative real line. We test absolute continuity
against ordinary Lebesgue measure after inclusion in ℝ. -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarFPP

/-- An absolutely continuous edge law puts zero mass at every edge weight. -/
theorem nullSingleton_of_absolutelyContinuous {ν : Measure ℝ≥0}
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume) : NullSingletonClass ν := by
  constructor
  intro x
  have h := hac (measure_singleton (μ := (volume : Measure ℝ)) (x : ℝ))
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at h
  convert h using 2
  ext y
  simp

/-- A positive exponential moment bounds the second moment, in the form used
by the strict-convexity theorem for general edge weights. -/
theorem finite_second_moment {ν : Measure ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun t : ℝ≥0 => Real.exp (a * t)) ν) :
    (∫⁻ t, (t : ℝ≥0∞) ^ (2 : ℝ) ∂ν) < ∞ := by
  have hsq : Integrable (fun t : ℝ≥0 => (t : ℝ) ^ 2) ν := by
    apply (hexp.const_mul (2 / a ^ 2)).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le t.2) 2
    norm_num at h
    calc
      (t : ℝ) ^ 2 ≤ (2 * Real.exp (a * t)) / a ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
        nlinarith only [h]
      _ = 2 / a ^ 2 * Real.exp (a * t) := by ring
  have hfin := (lintegral_ofReal_ne_top_iff_integrable hsq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t : ℝ≥0 => sq_nonneg (t : ℝ))).2 hsq
  simpa only [ENNReal.rpow_two, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal] using hfin.lt_top

end PlanarFPP
