import ElementaryRH.Window.Localization

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {f : ℝ → ℝ} {B K a b y s M : ℝ}

theorem Signal.wave_meas (hf : Signal f B) (K a y : ℝ) : Measurable (wave f K a y) := by
  have h := hf.meas
  unfold wave
  fun_prop

theorem Signal.wave_bound (hf : Signal f B) (K a y : ℝ) {x : ℝ} (hx : |x| ≤ 2) :
    ‖wave f K a y x‖ ≤ exp (2*|a*K|)*B := by
  have h : a*K*x ≤ 2*|a*K| := (le_abs_self _).trans (by
    rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  rw [wave,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_eq_abs]
  exact mul_le_mul (exp_le_exp.mpr h) (hf.bound _) (abs_nonneg _) (exp_pos _).le

theorem Signal.ramp_estimate (hf : Signal f B) (hk : 0 < K) (hm : 0 ≤ M)
    (hb : NearBound f K a y M) {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ‖∫ x in Ioc 0 z, wave f K a y x‖ ≤
      2*r*(exp (2*|a*K|)*B) + 2*(2+log (1/r))*(5*M) := by
  have h := ramp_mult hz hz' hr hr'
  have hs (x : ℝ) (hx : 2 ≤ |x|) : (ramp z r x:ℂ) = 0 := by
    have p := abs_cases x
    rw [ramp, max_eq_right,zero_div,Complex.ofReal_zero]
    rcases p with p|p
    · linarith [min_le_left z x, le_max_right 0 (x-r)]
    · linarith [min_le_right z x, le_max_left 0 (x-r)]
  have th := hf.localize hk hm hb h hs 0
  rw [ft_eq] at th
  simp only [phase_zero,one_mul] at th
  have b (x : ℝ) (hx : x ∈ Icc 0 (z+r)) : ‖wave f K a y x‖ ≤ exp (2*|a*K|)*B :=
    hf.wave_bound K a y (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
  have i : IntegrableOn (wave f K a y) (Ioc 0 z) := by
    refine IntegrableOn.of_bound (by rw [volume_Ioc]; finiteness)
      (hf.wave_meas ..).aestronglyMeasurable (exp (2*|a*K|)*B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact b x ⟨hx.1.le,by linarith [hx.2]⟩
  have j : Integrable (fun x => (ramp z r x:ℂ)*wave f K a y x) := by
    apply (h.int.norm.mul_const (exp (2*|a*K|)*B)).mono'
      (h.int.aestronglyMeasurable.mul (hf.wave_meas ..).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Icc 0 (z+r)
    · rw [Pi.mul_apply,norm_mul]; exact mul_le_mul_of_nonneg_left (b x hx) (norm_nonneg _)
    · simp [ramp_off hx]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (ramp_approx (mul_nonneg (exp_pos _).le hf.nonneg) b i j hr) th)

theorem Signal.sharp (hf : Signal f B) (hk : 0 < K) (hm : 0 ≤ M)
    (hb : NearBound f K a y M) {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ K) (hr : 0 < r) (hr' : r ≤ 1) :
    |∫ u in Ioc 0 z, exp (a*u) * f (y+u)| ≤
      K * (2*r*(exp (2*|a*K|)*B) + 2*(2+log (1/r))*(5*M)) := by
  have h := hf.ramp_estimate hk hm hb (div_nonneg hz hk.le) ((div_le_one hk).mpr hz') hr hr'
  let g (u : ℝ) := exp (a*u) * f (y+u)
  have w : wave f K a y = fun x => (g (K*x):ℂ) := by
    funext x
    simp only [g,wave,mul_assoc,Complex.ofReal_mul]
  rw [w, integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    ← intervalIntegral.integral_of_le (div_nonneg hz hk.le),intervalIntegral.integral_comp_mul_left g hk.ne',
    mul_zero,mul_div_cancel₀ z hk.ne',intervalIntegral.integral_of_le hz,smul_eq_mul,
    abs_mul,abs_inv,abs_of_pos hk,← div_eq_inv_mul] at h
  rw [mul_comm K]
  exact (div_le_iff₀ hk).mp h

end ElementaryRH
