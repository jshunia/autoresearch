import ElementaryRH.Estimates.Abel

noncomputable section
open Real MeasureTheory Set Chebyshev Filter Asymptotics
open scoped ArithmeticFunction

namespace ElementaryRH

def growth (x : ℝ) : ℝ := (1 + log x)^810
def scale (x : ℝ) : ℝ := √x * growth x

def BandBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → ∀ t ∈ Icc x (2*x),
      |bandError x t| ≤ C * scale x / x

theorem growth_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ growth x :=
  one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hx))

theorem growth_pos {x : ℝ} (hx : 1 ≤ x) : 0 < growth x := zero_lt_one.trans_le (growth_one hx)

theorem growth_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : growth x ≤ growth y :=
  pow_le_pow_left₀ (by linarith [log_nonneg hx]) (by linarith [log_le_log (by linarith) hxy]) _

theorem growth_double {x : ℝ} (hx : 1 ≤ x) :
    growth (2*x) ≤ 2^810 * growth x := by
  unfold growth
  rw [← mul_pow,log_mul (by norm_num) (by linarith : x ≠ 0)]
  apply pow_le_pow_left₀
  · linarith [c_pos,log_nonneg hx]
  · linarith [c_le,log_nonneg hx]

theorem scale_sqrt {x : ℝ} (hx : 1 ≤ x) : √x ≤ scale x :=
  le_mul_of_one_le_right (sqrt_nonneg _) (growth_one hx)

theorem scale_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ scale x :=
  (Real.one_le_sqrt.mpr hx).trans (scale_sqrt hx)

theorem scale_pos {x : ℝ} (hx : 1 ≤ x) : 0 < scale x := zero_lt_one.trans_le (scale_one hx)

theorem scale_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : scale x ≤ scale y :=
  mul_le_mul (sqrt_le_sqrt hxy) (growth_mono hx hxy) (growth_pos hx).le (sqrt_nonneg _)

theorem scale_half {x : ℝ} (hx : 2 ≤ x) : scale (x/2) ≤ 3/4 * scale x := by
  have hr : √(x/2) ≤ 3/4 * √x := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith [sq_sqrt (by linarith : 0 ≤ x)]
  rw [scale, scale, ← mul_assoc]
  exact mul_le_mul hr (growth_mono (by linarith) (by linarith))
    (growth_pos (by linarith)).le (by positivity)

theorem scale_double {x : ℝ} (hx : 1 ≤ x) : scale (2*x) ≤ (2 * 2^810) * scale x := by
  have hr : √(2*x) ≤ 2 * √x := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith [sq_sqrt (by linarith : 0 ≤ x)]
  exact (mul_le_mul hr (growth_double hx) (growth_pos (by linarith)).le (by positivity)).trans_eq
    (by unfold scale; rw [mul_mul_mul_comm])

theorem band_to_psi {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : ℝ, 2 ≤ x → ∀ t ∈ Icc x (2*x), |bandError x t| ≤ C * scale x / x)
    {x y : ℝ} (hx : 2 ≤ x) (hy : y ∈ Icc x (2*x)) :
    |(ψ y-y) - (ψ x-x)| ≤ 3*C*scale x := by
  have xp : 0 < x := by linarith
  have hp := scale_pos (by linarith : 1 ≤ x)
  have h0 : 0 ≤ C * scale x / x := by positivity
  have hm : volume.real (Ioc x y) ≤ x := by
    rw [volume_real_Ioc,max_eq_left (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  have hi : |∫ t in Ioc x y, bandError x t| ≤ C * scale x / x * x := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_setIntegral_le_of_norm_le_const (C := C*scale x/x)
      (by rw [volume_Ioc]; finiteness) ?_) (mul_le_mul_of_nonneg_left hm h0)
    intro t ht
    rw [Real.norm_eq_abs]
    exact h x hx t ⟨ht.1.le,ht.2.trans hy.2⟩
  rw [abel_error xp hy.1]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (xp.trans_le hy.1)]
  apply (add_le_add (mul_le_mul hy.2 (h x hx y hy) (abs_nonneg _) (by positivity)) hi).trans
  field_simp
  linarith

end ElementaryRH
