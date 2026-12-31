import ElementaryRH.Elementary.Residual

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y t h d A T : ℝ} {k n : ℕ}

def gap (A t : ℝ) := max (A-|resid t|) 0
def cost (A T : ℝ) := 6*A + 368 + 30*exp T

theorem gap_nn (A t : ℝ) : 0 ≤ gap A t := le_max_right ..
theorem cost_nn (h : 0 ≤ A) (T : ℝ) : 0 ≤ cost A T := by unfold cost; positivity

theorem gap_upper (ha : 0 ≤ A) (he : ∀ t, T ≤ t → |resid t| ≤ A) (t : ℝ) :
    gap A t ≤ A - |resid t| + 5 * exp T * exp (-t) := by
  refine max_le (le_add_of_nonneg_right (by positivity)) ?_
  rcases le_total T t with p|p
  · exact add_nonneg (sub_nonneg.mpr (he _ p)) (by positivity)
  · rw [mul_assoc,← exp_add]
    linarith [resid_bound t,one_le_exp_iff.mpr (show 0 ≤ T + -t by linarith)]

theorem avg_exp (y : ℝ) : avg weight (fun t => exp (-t)) y = ratio y := by
  rw [avg,ratio,psi,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [weight,exp_neg,exp_step hn]
  have := inds_pos hn
  field_simp

theorem avg_abs (hy : 0 ≤ y) :
    y*|resid y| ≤ avg weight (fun t => |resid t|) y + 368 := by
  have e : |avg weight resid y| ≤ avg weight (fun t => |resid t|) y := by
    refine (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl ?_)
    intro i _
    rw [abs_mul,abs_of_nonneg (weight_nonneg _)]
  have t := abs_sub (y * resid y+avg weight resid y) (avg weight resid y)
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hy] at t
  linarith [residual_estimate hy]

theorem avg_gap (ha : 0 ≤ A) (he : ∀ t, T ≤ t → |resid t| ≤ A) (hy : 0 ≤ y) :
    avg weight (gap A) y ≤ y * gap A y + cost A T := by
  have e : avg weight (gap A) y ≤
      accum y * A - avg weight (fun t => |resid t|) y + 5*exp T*ratio y := by
    rw [← avg_exp,accum_sum,avg,avg,avg,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    have l := mul_le_mul_of_nonneg_left (gap_upper ha he (y-log n)) (weight_nonneg n)
    linarith only [l]
  have b : A - |resid y| ≤ gap A y := le_max_left ..
  unfold cost
  linarith only [e,avg_abs hy,mul_le_mul_of_nonneg_right (abs_le.mp (accum_bound hy)).2 ha,
    mul_le_mul_of_nonneg_left b hy,mul_le_mul_of_nonneg_left (ratio_range y).2 (exp_pos T).le]

theorem mass_gap (ha : 0 ≤ A) (he : ∀ t, T ≤ t → |resid t| ≤ A) (hy : 0 ≤ y) :
    avg mass (gap A) y ≤ y^2*gap A y + cost A T * (2*y+6) := by
  have e : avg mass (gap A) y ≤ y*avg weight (gap A) y + cost A T * accum y := by
    rw [mass_split,avg,avg,accum_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have h := sub_nonneg.mpr (step_range hn).2
    linarith only [mul_le_mul_of_nonneg_left (avg_gap ha he h) (weight_nonneg n)]
  linarith only [e,mul_le_mul_of_nonneg_left (avg_gap ha he hy) hy,
    mul_le_mul_of_nonneg_left (abs_le.mp (accum_bound hy)).2 (cost_nn ha T)]

end ElementaryRH.Selberg
