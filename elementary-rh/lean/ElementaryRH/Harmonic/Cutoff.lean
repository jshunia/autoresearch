import ElementaryRH.Harmonic.Partition

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Convolution

namespace ElementaryRH

def ramp (z r x : ℝ) : ℝ := max (min z x - max 0 (x-r)) 0 / r

theorem ramp_as_pair (z r : ℝ) :
    (fun x => (ramp z r x:ℂ)) =
      fun x => (1/r:ℂ) * (tiltedBox 0 z 0 ⋆[ContinuousLinearMap.mul ℂ ℂ] tiltedBox 0 r 0) x := by
  funext x
  rw [ramp,box_pair,sub_zero,zero_mul,exp_zero,Complex.ofReal_one,mul_one,Complex.ofReal_div]
  ring

variable {z r x : ℝ}

theorem ramp_bounds (z x : ℝ) (hr : 0 < r) : 0 ≤ ramp z r x ∧ ramp z r x ≤ 1 := by
  unfold ramp
  exact ⟨div_nonneg (le_max_right ..) hr.le,(div_le_one hr).mpr
    (max_le (by linarith [min_le_right z x,le_max_right 0 (x-r)]) hr.le)⟩

theorem ramp_off (h : x ∉ Icc 0 (z+r)) : ramp z r x = 0 := by
  have e : min z x - max 0 (x-r) ≤ 0 := by
    by_cases hx : 0 ≤ x
    · have l := mt (fun h' => mem_Icc.mpr ⟨hx,h'⟩) h
      linarith [min_le_left z x,le_max_right 0 (x-r)]
    · linarith [min_le_right z x,le_max_left 0 (x-r)]
  rw [ramp,max_eq_right e,zero_div]

theorem ramp_on (hr : 0 < r) (h : x ∈ Icc r z) : ramp z r x = 1 := by
  rw [ramp,min_eq_right h.2,max_eq_right (sub_nonneg.mpr h.1),sub_sub_cancel,
    max_eq_left hr.le,div_self hr.ne']

theorem ramp_mult (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    Multiplier (fun x => (ramp z r x:ℂ)) (2*(2+log (1/r))) := by
  have h0 : Continuous (fun x => (ramp z r x:ℂ)) := by
    unfold ramp
    fun_prop
  have h1 : Integrable (fun x => (ramp z r x:ℂ)) := by
    rw [ramp_as_pair]
    exact (Integrable.integrable_convolution _ (tiltedBox_int ..) (tiltedBox_int ..)).const_mul _
  have bd (s ξ : ℝ) (hs : 0 ≤ s) : ‖𝓕 (tiltedBox 0 s 0) ξ‖ ≤ s := by
    simpa using box_low hs 0 ξ 0 (by simp)
  have bh (s ξ : ℝ) (hs : 0 ≤ s) (hp : 0 < |ξ|) :
      ‖𝓕 (tiltedBox 0 s 0) ξ‖ ≤ 1/|ξ| := by
    simpa using box_high hs 0 ξ 0 (abs_pos.mp hp) (by simp)
  have eq (ξ : ℝ) : ‖𝓕 (fun x => (ramp z r x:ℂ)) ξ‖ =
      1/r * (‖𝓕 (tiltedBox 0 z 0) ξ‖ * ‖𝓕 (tiltedBox 0 r 0) ξ‖) := by
    rw [ramp_as_pair,ft_mul_const, ft_convolution (tiltedBox_int ..) (tiltedBox_int ..),
      norm_mul,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hu : 1 ≤ 1/r := (one_le_div hr).mpr hr'
  rw [← one_mul (2*(2+log (1/r)))]
  apply multiplier_estimate h0 h1 hu zero_le_one
  · intro ξ
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ((bd z ξ hz).trans hz') (bd r ξ hr.le)
      (norm_nonneg _) zero_le_one) (by positivity : (0:ℝ) ≤ 1/r)).trans_eq (by field_simp)
  · intro ξ hξ _
    rw [eq]
    have hp := zero_lt_one.trans hξ
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (bh z ξ hz hp) (bd r ξ hr.le)
      (norm_nonneg _) (by positivity)) (by positivity : (0:ℝ) ≤ 1/r)).trans_eq (by field_simp)
  · intro ξ hξ
    rw [eq]
    have hp := zero_lt_one.trans (hu.trans_lt hξ)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (bh z ξ hz hp) (bh r ξ hr.le hp)
      (norm_nonneg _) (by positivity)) (by positivity : (0:ℝ) ≤ 1/r)).trans_eq ?_
    field_simp

theorem ramp_diff (z x : ℝ) (hr : 0 < r) :
    |(Ioc 0 z).indicator (1:ℝ → ℝ) x - ramp z r x| ≤
      (Icc 0 r).indicator (1:ℝ → ℝ) x + (Icc z (z+r)).indicator 1 x := by
  obtain ⟨l,u⟩ := ramp_bounds z x hr
  simp only [indicator,mem_Ioc,mem_Icc,Pi.one_apply]
  have off : ¬ (0 ≤ x ∧ x ≤ z+r) → ramp z r x = 0 := fun h => ramp_off h
  have on' : r ≤ x ∧ x ≤ z → ramp z r x = 1 := fun h => ramp_on hr h
  rw [abs_le]
  split_ifs <;> grind

theorem ramp_approx {f : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ x ∈ Icc 0 (z+r), ‖f x‖ ≤ A)
    (hi : IntegrableOn f (Ioc 0 z)) (hi' : Integrable (fun x => (ramp z r x:ℂ) * f x))
    (hr : 0 < r) :
    ‖(∫ x in Ioc 0 z, f x) - ∫ x, (ramp z r x:ℂ) * f x‖ ≤ 2*r*A := by
  let T (x : ℝ) := (Icc 0 r).indicator (1:ℝ → ℝ) x + (Icc z (z+r)).indicator 1 x
  have hT (a b : ℝ) : Integrable ((Icc a b).indicator (1:ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top))
  have ht : Integrable T := (hT 0 r).add (hT z (z+r))
  have tn (x : ℝ) : 0 ≤ T x := add_nonneg
    (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have ti : ∫ x, T x = 2*r := by
    rw [show T = _ from rfl,integral_add (hT 0 r) (hT z (z+r)),
      integral_indicator_one measurableSet_Icc,integral_indicator_one measurableSet_Icc,
      volume_real_Icc,volume_real_Icc,sub_zero,add_sub_cancel_left,max_eq_left hr.le,two_mul]
  rw [← integral_indicator measurableSet_Ioc,
    ← integral_sub ((integrable_indicator_iff measurableSet_Ioc).mpr hi) hi']
  refine (norm_integral_le_of_norm_le (ht.mul_const A) (Eventually.of_forall fun x => ?_)).trans_eq
    (by rw [integral_mul_const,ti])
  change ‖(Ioc 0 z).indicator f x - (ramp z r x:ℂ)*f x‖ ≤ T x*A
  by_cases hx : x ∈ Icc 0 (z+r)
  · have e : (Ioc 0 z).indicator f x - (ramp z r x:ℂ)*f x =
        (↑((Ioc 0 z).indicator (1:ℝ → ℝ) x - ramp z r x) : ℂ)*f x := by
      by_cases h : x ∈ Ioc 0 z
      · simp [h,sub_mul]
      · simp [h]
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ramp_diff z x hr) (hf x hx) (norm_nonneg _) (tn x)
  · have e : x ∉ Ioc 0 z := fun t => hx ⟨t.1.le,t.2.trans (le_add_of_nonneg_right hr.le)⟩
    rw [ramp_off hx,indicator_of_notMem e,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
    exact mul_nonneg (tn x) ha

end ElementaryRH
