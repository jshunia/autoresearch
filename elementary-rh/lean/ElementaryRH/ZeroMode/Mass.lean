import ElementaryRH.ZeroMode.CarryFold

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {a K R M y H η ε : ℝ}

def pay (a v : ℝ) := carry v * exp (a*v)
def floorMass := 2*c * exp (-1)
def expTail (H a : ℝ) := (Ioi H).indicator fun v => exp (a*v)

theorem expTail_int (H : ℝ) (ha : a < 0) : Integrable (expTail H a) :=
  (integrableOn_exp_mul_Ioi ha H).integrable_indicator measurableSet_Ioi

theorem expTail_mass (H : ℝ) : (∫ v, expTail H (-1/4) v) = 4 * exp (-H/4) := by
  rw [expTail,integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi (by norm_num),
    show -1/4*H = -H/4 by ring]
  ring

theorem pay_nonneg (a v : ℝ) : 0 ≤ pay a v := mul_nonneg (carry_bounds _).1 (exp_pos _).le

theorem pay_upper (a v : ℝ) : pay a v ≤ exp ((a-1)*v) := by
  rw [show (a-1)*v = -v+a*v by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (carry_bounds _).2 (exp_pos _).le

theorem pay_int (ha' : a ≤ 1/2) : Integrable (pay a) := by
  refine (expTail_int (-2) (show a-1 < 0 by linarith)).mono'
    (carry_integrable.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun v => ?_)
  change ‖pay a v‖ ≤ expTail (-2) (a-1) v
  rw [Real.norm_of_nonneg (pay_nonneg _ _),expTail]
  by_cases hv : v ∈ Ioi (-2:ℝ)
  · rw [indicator_of_mem hv]; exact pay_upper ..
  · have h : v ≤ -2 := le_of_not_gt hv
    rw [indicator_of_notMem hv,pay,carry_zero (by linarith [c_le]),zero_mul]

theorem floorMass_pos : 0 < floorMass := by
  have := c_pos
  unfold floorMass
  positivity

theorem pay_mass (ha : 0 ≤ a) (ha' : a ≤ 1/2) : floorMass ≤ ∫ v, pay a v := by
  rw [floorMass, ← carry_mass,← integral_mul_const]
  apply integral_mono (carry_integrable.mul_const _) (pay_int ha')
  intro v
  by_cases hv : v < -c
  · simp [pay,carry_zero hv]
  have d : -1 ≤ v := by linarith [c_le]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (carry_bounds _).1

theorem tail_threshold : ∃ H : ℝ, 1 ≤ H ∧ 84 * exp (-H/4) ≤ floorMass / 128 := by
  have p := floorMass_pos
  refine ⟨max 1 (-4 * log (floorMass / (128*84))),le_max_left ..,?_⟩
  have u := le_max_right (1:ℝ) (-4 * log (floorMass / (128*84)))
  have h := exp_le_exp.mpr (show -(max 1 (-4 * log (floorMass / (128*84))))/4 ≤
      log (floorMass / (128*84)) by linarith)
  rw [exp_log (by positivity)] at h
  linarith

theorem shift_threshold : ∃ ε : ℝ, 0 < ε ∧ loss ε ≤ 1/128 := by
  have p := shiftFactor_pos
  refine ⟨1/128/(5*shiftFactor),by positivity,?_⟩
  rw [loss,div_mul_cancel₀ _ (by positivity)]

end ElementaryRH
