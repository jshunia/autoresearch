import ElementaryRH.Waves.Inversion

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

theorem oscillation_bound (hx : 0 < x) :
    |oscillation x| ≤ 4*envelope (x+c+c) + 5*envelope (x+c) + envelope x := by
  have l := abs_le.mp (smooth_bound hx)
  have h := abs_le.mp (smooth_bound (add_pos hx c_pos))
  have g := abs_le.mp (smooth_bound (add_pos (add_pos hx c_pos) c_pos))
  rw [oscillation,abs_le]
  constructor <;> linarith

theorem half_c : exp (-(1/2)*c) * exp (-(1/2)*c) = 1/2 := by
  rw [← exp_add,show -(1/2)*c + -(1/2)*c = -c by ring,exp_neg,exp_c,one_div]

theorem half_c_lt : exp (-(1/2)*c) ≤ 0.7072 := by
  nlinarith [half_c]

theorem envelope_sum (x : ℝ) :
    4*envelope (x+c+c) + 5*envelope (x+c) + envelope x ≤
    0.3268 * exp (-(1/2)*x) + 10*(|base|+2)*exp (-2*x) := by
  have d : exp (-(1/2)*(x+c)) ≤ 0.7072 * exp (-(1/2)*x) := by
    rw [mul_add,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right half_c_lt (exp_pos _).le
  have e : exp (-(1/2)*(x+c+c)) = 1/2 * exp (-(1/2)*x) := by
    rw [mul_add,mul_add,exp_add,exp_add,mul_assoc,half_c,mul_comm]
  have b (a : ℝ) : (|base|+2)*exp (-2*(a+c)) ≤ (|base|+2)*exp (-2*a) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [c_pos])) (by positivity)
  unfold envelope
  rw [e]
  linarith [b x,b (x+c)]

theorem eventual_oscillation :
    ∀ᶠ x : ℝ in atTop, |oscillation x| < 0.327 * exp (-(1/2)*x) := by
  have d : Tendsto (fun x : ℝ => 10*(|base|+2) * exp (-(3/2)*x)) atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (by norm_num : -(3/2:ℝ)<0) tendsto_id)
    simpa using h.const_mul (10*(|base|+2))
  filter_upwards [eventually_gt_atTop 0,d.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.0002))]
    with x hx h
  apply ((oscillation_bound hx).trans (envelope_sum x)).trans_lt
  have e := mul_lt_mul_of_pos_right h (exp_pos (-(1/2)*x))
  rw [mul_assoc,← exp_add,show -(3/2)*x + -(1/2)*x = -2*x by ring] at e
  linarith

theorem prime_power_block :
    ∀ᶠ x : ℝ in atTop, |band (log (2*x)) - band (log x)| < 0.327 * x * √x := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually eventual_oscillation] with x hx h
  have e : exp (-(1/2)*log x) = (√x)⁻¹ := by
    rw [neg_mul,exp_neg,sqrt_eq_rpow,rpow_def_of_pos hx,mul_comm]
  have f : exp (2*log x) = x^2 := by rw [two_mul,exp_add,exp_log hx,sq]
  rw [log_mul (by norm_num) hx.ne',add_comm (log 2),← show c = log 2 from rfl,
    oscillation_eq,abs_mul,abs_of_pos (exp_pos _),f]
  rw [e] at h
  apply (mul_lt_mul_of_pos_left h (by positivity : 0 < x^2)).trans_eq
  have p := sqrt_pos.mpr hx
  field_simp
  nlinarith [sq_sqrt hx.le]

end ElementaryRH.Laplace
