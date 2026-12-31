import ElementaryRH.Primitive.Triangle

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

def band (x : ℝ) := exp (2*x)*(smooth (x+c) - smooth x)
def oscillation (x : ℝ) := 4*smooth (x+c+c) - 5*smooth (x+c) + smooth x

theorem F_shift (x : ℝ) : F x = H (x+c) - H x := by
  rw [H,H,sub_sub_sub_comm,logAccum_diff (le_add_of_nonneg_right c_pos.le),
    add_sub_cancel_left,weighted,exp_add,exp_c,mul_comm (exp x)]
  rfl

theorem double_c (x : ℝ) : exp (2*(x+c)) = 4*exp (2*x) := by
  rw [mul_add,exp_add,two_mul c,exp_add,exp_c]
  ring

theorem band_eq (x : ℝ) : band x = primitive H (x+c)/4 - primitive H x := by
  rw [band,smooth,smooth,neg_mul,neg_mul,exp_neg,exp_neg,double_c]
  have h := exp_pos (2*x)
  field_simp

theorem F_local (a b : ℝ) : IntervalIntegrable F volume a b := by
  have h := (H_local (a+c) (b+c)).comp_add_right c
  rw [add_sub_cancel_right,add_sub_cancel_right] at h
  simp_rw [show F = (fun x => H (x+c) - H x) from funext F_shift]
  exact h.sub (H_local _ _)

theorem band_int (a b : ℝ) :
    IntervalIntegrable (fun x => F x * exp (2*x)) volume a b :=
  (F_local _ _).mul_continuousOn (by fun_prop)

theorem band_difference (a b : ℝ) :
    band b - band a = ∫ x in a..b, F x * exp (2*x) := by
  have j := (primitive_int (a+c) (b+c)).comp_add_right c
  rw [add_sub_cancel_right,add_sub_cancel_right] at j
  rw [band_eq,band_eq,sub_sub_sub_comm,← sub_div,primitive,primitive,primitive,primitive,
    intervalIntegral.integral_interval_sub_left (primitive_int ..) (primitive_int ..),
    intervalIntegral.integral_interval_sub_left (primitive_int ..) (primitive_int ..),
    ← intervalIntegral.integral_comp_add_right _ c,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (j.div_const _) (primitive_int ..)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  rw [double_c,F_shift]
  ring

theorem oscillation_eq (a : ℝ) : band (a+c) - band a = exp (2*a) * oscillation a := by
  rw [band,band,double_c,oscillation]
  ring

end ElementaryRH.Laplace
