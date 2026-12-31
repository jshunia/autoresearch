import ElementaryRH.Symmetric.Heat

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

theorem Lheat_nonneg (a : ℝ) (hx : 0 < x) : 0 ≤ Lheat a x :=
  mul_nonneg (div_nonneg (heat_pos hx).le hx.le) (exp_pos _).le

theorem heat_pair (hx : 0 < x) :
    Lheat 1 x + Lheat 0 x = heat x * (1/√x + 1/x) := by
  rw [Lheat,Lheat,real_power hx,← sqrt_eq_rpow,zero_mul,exp_zero,heatRay]
  have h := sqrt_pos_of_pos hx
  field_simp
  linear_combination heat x * sq_sqrt hx.le

def quad (y : ℝ) := 2 - 3/2*y + 11/8*y^2

theorem quad_bound (hy : 0 ≤ y) : 1/√(1+y) + 1/(1+y) ≤ quad y := by
  have hx : 1 ≤ 1+y := by linarith
  have ht : 1 ≤ √(1+y) := by simpa using sqrt_le_sqrt hx
  have h : 1/√(1+y) ≤ 1-y/2+3*y^2/8 := by
    apply (div_le_iff₀ (by positivity : 0 < √(1+y))).mpr
    suffices ∀ z : ℝ, 1 ≤ z → 1 ≤ (1-(z^2-1)/2+3*(z^2-1)^2/8)*z by
      simpa [sq_sqrt (show 0 ≤ 1+y by linarith)] using this _ ht
    intro z hz
    have e : 0 ≤ (z-1)^3*(3*z^2+9*z+8) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hz) _) (by nlinarith)
    linarith
  have e : 1/(1+y) ≤ 1-y+y^2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [pow_nonneg hy 3])
  unfold quad
  linarith

theorem quad_majorant (hy : 0 ≤ y) :
    Lheat 1 (1+y) + Lheat 0 (1+y) ≤ 1.001 * exp (-π) * (quad y * exp (-(π*y))) := by
  rw [heat_pair (by positivity)]
  refine (mul_le_mul (heat_bound (by linarith : 1 ≤ 1+y)) (quad_bound hy)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show -(π*(1+y)) = -π + -(π*y) by ring,exp_add]
  ring

theorem gauss_moment (n : ℕ) :
    (∫ y : ℝ in Set.Ioi 0, y^n * exp (-(π*y))) = (1/π)^(n+1) * (n.factorial:ℝ) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < (n:ℝ)+1) pi_pos
  rw [Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right,rpow_natCast] at h
  rw [h,← rpow_natCast (1/π) (n+1),Nat.cast_add_one]

theorem gauss_moment_int (n : ℕ) :
    IntegrableOn (fun y : ℝ => y^n * exp (-(π*y))) (Set.Ioi 0) := by
  simpa only [add_sub_cancel_right,rpow_natCast] using
    gamma_integrable (by positivity : 0 < (n:ℝ)+1) pi_pos

def quadTerm (y : ℝ) := quad y * exp (-(π*y))

theorem quad_term (y : ℝ) :
    quadTerm y = 2*(y^0*exp (-(π*y))) - 3/2*(y^1*exp (-(π*y))) +
      11/8*(y^2*exp (-(π*y))) := by unfold quadTerm quad; ring

theorem quad_int : IntegrableOn quadTerm (Set.Ioi 0) := by
  rw [funext quad_term]
  exact (((gauss_moment_int 0).const_mul 2).sub ((gauss_moment_int 1).const_mul (3/2))).add
    ((gauss_moment_int 2).const_mul _)

theorem quad_mass : (∫ y in Set.Ioi 0, quadTerm y) =
    2*(1/π) - 3/2*(1/π)^2 + 11/4*(1/π)^3 := by
  have i : IntegrableOn (fun y : ℝ => 2*(y^0*exp (-(π*y))) - 3/2*(y^1*exp (-(π*y)))) (Set.Ioi 0) :=
    ((gauss_moment_int 0).const_mul 2).sub ((gauss_moment_int 1).const_mul (3/2))
  simp_rw [quad_term]
  rw [integral_add i ((gauss_moment_int 2).const_mul (11/8)),
    integral_sub ((gauss_moment_int 0).const_mul 2) ((gauss_moment_int 1).const_mul (3/2))]
  simp_rw [integral_const_mul,gauss_moment]
  norm_num [Nat.factorial]
  ring

theorem shift_Ioi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a : ℝ) :
    (∫ x in Set.Ioi a, f x) = ∫ t in Set.Ioi (0:ℝ), f (a+t) := by
  have e : (fun x => a+x) '' Set.Ioi (0:ℝ) = Set.Ioi a := by
    ext x
    constructor
    · rintro ⟨t,(ht : 0 < t),rfl⟩
      exact lt_add_of_pos_right a ht
    · intro h
      exact ⟨x-a,show 0 < x-a from sub_pos.mpr h,add_sub_cancel ..⟩
  rw [← e, integral_image_eq_integral_abs_deriv_smul (f':=fun _ => (1:ℝ))
    measurableSet_Ioi (fun x _ => ((hasDerivAt_id' x).const_add a).hasDerivWithinAt)
      (fun _ _ _ _ h => add_left_cancel h)]
  simp

theorem quad_small : (∫ y in Set.Ioi 0, quadTerm y) ≤ 0.575 := by
  rw [quad_mass]
  have l := one_div_le_one_div_of_le pi_pos pi_lt_d2.le
  have u := one_div_le_one_div_of_le (by norm_num) pi_gt_d4.le
  have a := pow_le_pow_left₀ (by positivity) l 2
  have b := pow_le_pow_left₀ (by positivity) u 3
  norm_num at a b u ⊢
  linarith only [a,b,u]

theorem heat_integral_small : (I 1 + I 0).re < 1/40 := by
  have f : I 1 = ↑(∫ x in Set.Ioi 1, Lheat 1 x) := by simpa using I_real 1
  have g : I 0 = ↑(∫ x in Set.Ioi 1, Lheat 0 x) := by simpa using I_real 0
  rw [f,g,← Complex.ofReal_add,Complex.ofReal_re,← integral_add (Lheat_int 1) (Lheat_int 0),
    shift_Ioi]
  have hi : IntegrableOn (fun y => 1.001 * exp (-π) * quadTerm y) (Set.Ioi 0) :=
    quad_int.const_mul _
  refine lt_of_le_of_lt (integral_mono_of_nonneg ?_ hi ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h : 0 < 1+y := by linarith [show 0 < y from hy]
    exact add_nonneg (Lheat_nonneg _ h) (Lheat_nonneg _ h)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact quad_majorant (show 0 < y from hy).le
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left quad_small (by positivity : 0 ≤ 1.001*exp (-π))).trans_lt
      (by linarith [piexp])

end ElementaryRH.Moments
