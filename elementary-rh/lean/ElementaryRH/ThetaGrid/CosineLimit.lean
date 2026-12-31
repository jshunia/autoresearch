import ElementaryRH.ThetaGrid.RatioLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

variable {r L m n k d : ℕ}

variable {a : ℝ}

theorem cosine_eq {j : ℕ} (h : j < m) (L : ℕ) :
    cosine m L j = (1 - sin (angle (oddSize m) (j+1))^2)^L := by
  simp [cosine,h,pow_mul,cos_sq']

theorem cosine_sandwich {x : ℝ} (hx : sin x ^ 2 < 1) (L : ℕ) :
    exp (-(L*sin x^2)/(1-sin x^2)) ≤ (1-sin x^2)^L ∧
      (1-sin x^2)^L ≤ exp (-(L*sin x^2)) := by
  have b : 1-sin x^2 ≤ exp (-(sin x^2)) := by linarith [add_one_le_exp (-(sin x^2))]
  have l := pow_le_pow_left₀ (exp_pos _).le (one_sub_exp_bound hx) L
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hx.le) b L
  rw [← exp_nat_mul,mul_neg,← mul_div_assoc,← neg_div] at l
  rw [← exp_nat_mul,mul_neg] at h
  exact ⟨l,h⟩

theorem angle_limits (ha : 0 < a) (k : ℕ) :
    Tendsto (fun m => (lengthAt a m:ℝ) * sin (angle (oddSize m) k)^2)
      atTop (𝓝 (a * (π*k)^2)) := by
  have t : Tendsto (fun m => angle (oddSize m) k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_limit
  have w := ((continuous_sinc.tendsto 0).comp t).pow 2
  rw [sinc_zero,one_pow] at w
  have p := ((mesh_limit ha).mul_const ((π*k)^2)).mul w
  rw [mul_one] at p
  refine p.congr' (Eventually.of_forall fun m => ?_)
  have e (x : ℝ) : x * sinc x = sin x := by
    rcases eq_or_ne x 0 with h|h
    · simp [h]
    rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  simp only [mesh,Function.comp_apply]
  rw [← e (angle _ _),mul_pow (angle _ _),angle,div_pow]
  ring

theorem cosine_limit (ha : 0 < a) (j : ℕ) :
    Tendsto (fun m => cosine m (lengthAt a m) j)
      atTop (𝓝 (exp (-(a*π^2)*(j+1:ℝ)^2))) := by
  have t : Tendsto (fun m => angle (oddSize m) (j+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_limit
  have w := ((continuous_sin.tendsto 0).comp t).pow 2
  rw [sin_zero,zero_pow (by decide)] at w
  have e := (angle_limits ha (j+1)).neg
  push_cast at e
  rw [mul_pow,← mul_assoc,← neg_mul] at e
  have l := (continuous_exp.tendsto _).comp (e.div (w.const_sub 1) (by norm_num))
  rw [sub_zero,div_one] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l ((continuous_exp.tendsto _).comp e)
  · filter_upwards [eventually_gt_atTop j,w.eventually_lt_const zero_lt_one] with m hm hp
    rw [cosine_eq hm]
    exact (cosine_sandwich (x:=angle (oddSize m) (j+1)) hp _).1
  · filter_upwards [eventually_gt_atTop j,w.eventually_lt_const zero_lt_one] with m hm hp
    rw [cosine_eq hm]
    exact (cosine_sandwich (x:=angle (oddSize m) (j+1)) hp _).2

theorem cosine_bound (hm : a/2 ≤ mesh a m) (j : ℕ) :
    ‖cosine m (lengthAt a m) j‖ ≤ exp (-(2*a)*(j+1:ℝ)^2) := by
  by_cases hj : j < m
  · have p := size_pos m
    let x := angle (oddSize m) (j+1)
    have q : (2:ℝ)*(↑(j+1:ℕ):ℝ) < oddSize m := by
      exact_mod_cast (by unfold oddSize; omega : 2*(j+1)<oddSize m)
    have x₀ : 0 ≤ x := by unfold x angle; positivity
    have x₁ : x < π/2 := by
      unfold x angle
      rw [div_lt_div_iff₀ p (by norm_num)]
      linarith [mul_lt_mul_of_pos_left q pi_pos]
    have sx : sin x ^ 2 < 1 := by
      linarith [sin_sq_add_cos_sq x,sq_pos_of_pos (cos_pos_of_mem_Ioo
        (show x ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],x₁⟩))]
    have b := (cosine_sandwich sx (lengthAt a m)).2
    rw [cosine_eq hj,Real.norm_of_nonneg (pow_nonneg (sub_pos.mpr sx).le _)]
    apply b.trans
    rw [exp_le_exp,neg_mul,neg_le_neg_iff]
    have s := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity : (0:ℝ) ≤ 2/π) x₀) (mul_le_sin x₀ x₁.le) 2)
      (Nat.cast_nonneg (α:=ℝ) (lengthAt a m))
    refine le_trans ?_ s
    have d : (lengthAt a m:ℝ) * (2/π*x)^2 = 4*mesh a m*(j+1:ℝ)^2 := by
      unfold mesh x angle
      push_cast
      field_simp
      ring
    rw [d]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · simp [cosine,hj,(exp_pos _).le]

theorem cosine_sum_limit (ha : 0 < a) :
    Tendsto (fun m => ∑' j : ℕ, cosine m (lengthAt a m) j) atTop
      (𝓝 (∑' j : ℕ, exp (-(a*π^2)*(j+1:ℝ)^2))) := by
  refine tendsto_tsum_of_dominated_convergence (summable_bell (by positivity : 0 < 2*a))
    (cosine_limit ha) ?_
  filter_upwards [(mesh_limit ha).eventually_const_lt (by linarith : a/2 < a)] with m hm
  exact cosine_bound hm.le

end ElementaryRH.Binomial
