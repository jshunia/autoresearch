import ElementaryRH.Harmonic.Boxes
import Mathlib.MeasureTheory.Integral.PeakFunction

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Topology

namespace ElementaryRH

def pois (x : ℝ) : ℝ := 2 * (1 + (2*π*x)^2)⁻¹

theorem pois_nonneg (x : ℝ) : 0 ≤ pois x := by unfold pois; positivity

theorem pois_mass : ∫ x, pois x = 1 := by
  unfold pois
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity)]
  field_simp

theorem pois_tail : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * pois x)
    (Bornology.cobounded ℝ) (𝓝 0) := by
  have t := tendsto_norm_cobounded_atTop (E := ℝ)
  refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (by positivity) (pois_nonneg x))
    ?_ ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop t)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with x hx
  simp only [Module.finrank_self,pow_one,pois,← div_eq_mul_inv]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hx).mpr
  rw [Real.norm_eq_abs,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (2*π)^2 by nlinarith [two_le_pi]) (sq_nonneg x),
    sq_abs x]

def damping (a t : ℝ) : ℂ := ↑(exp (-a*|t|))

theorem damping_int {a : ℝ} (ha : 0 < a) : Integrable (damping a) := by
  apply Integrable.ofReal (f := fun t => exp (-a*|t|))
  rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]

theorem damp_integral {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (damping a) ξ = 1 / boxSlope a ξ + -1 / boxSlope (-a) ξ := by
  have i := phase_int (damping_int ha) ξ
  rw [ft_eq,← setIntegral_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi),
    setIntegral_union (by simp) measurableSet_Ioi i.integrableOn i.integrableOn]
  have h1 : 0 < (boxSlope a ξ).re := by simpa [boxSlope] using ha
  have h2 : (boxSlope (-a) ξ).re < 0 := by simpa [boxSlope] using ha
  convert congrArg₂ (· + ·) (integral_exp_mul_complex_Iic h1 0)
    (integral_exp_mul_complex_Ioi h2 0) using 1
  · congr 1
    · apply setIntegral_congr_fun measurableSet_Iic
      intro x hx
      change phase x ξ * damping a x = _
      rw [damping,abs_of_nonpos (show x ≤ 0 from hx),phase,Complex.ofReal_exp,← Complex.exp_add]
      unfold boxSlope
      push_cast
      congr 1
      ring
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change phase x ξ * damping a x = _
      rw [damping,abs_of_pos (show 0 < x from hx),phase,Complex.ofReal_exp,← Complex.exp_add]
      unfold boxSlope
      push_cast
      congr 1
      ring
  · simp

theorem ft_damping {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    𝓕 (damping n⁻¹) ξ = ↑(n * pois (n*(-ξ))) := by
  have ha := inv_pos.mpr hn
  have h (a : ℝ) (h : a ≠ 0) : boxSlope a ξ ≠ 0 := by
    intro e
    exact h (by simpa [boxSlope] using congrArg Complex.re e)
  have h1 := h _ ha.ne'
  have h2 := h _ (neg_ne_zero.mpr ha.ne')
  have h3 : (↑(1+(2*π*(n*(-ξ)))^2:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1+(2*π*(n*(-ξ)))^2:ℝ) ≠ 0)
  rw [damp_integral ha,pois,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  rw [← mul_assoc,← div_eq_mul_inv,div_add_div _ _ h1 h2,div_eq_div_iff (mul_ne_zero h1 h2) h3]
  unfold boxSlope
  push_cast
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn']
  ring_nf
  simp only [Complex.I_sq]
  ring

end ElementaryRH
