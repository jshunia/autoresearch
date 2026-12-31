import ElementaryRH.Harmonic.Envelope

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Convolution

namespace ElementaryRH

def tiltedBox (a b d : ℝ) : ℝ → ℂ := (Icc a b).indicator fun x => ↑(exp (d*x))

theorem tiltedBox_int (a b d : ℝ) : Integrable (tiltedBox a b d) := by
  rw [tiltedBox,integrable_indicator_iff measurableSet_Icc]
  exact (show Continuous (fun x => (exp (d*x):ℂ)) by fun_prop).continuousOn.integrableOn_Icc

theorem box_pair (a b c e d x : ℝ) :
    (tiltedBox a b d ⋆[ContinuousLinearMap.mul ℂ ℂ] tiltedBox c e d) x =
    (↑(max (min b (x-c) - max a (x-e)) 0) : ℂ) * ↑(exp (d*x)) := by
  rw [convolution_def]
  have eq (t : ℝ) : (ContinuousLinearMap.mul ℂ ℂ) (tiltedBox a b d t)
      (tiltedBox c e d (x-t)) =
      (Icc (max a (x-e)) (min b (x-c))).indicator (fun _ => (exp (d*x):ℂ)) t := by
    have both : t ∈ Icc (max a (x-e)) (min b (x-c)) ↔ t ∈ Icc a b ∧ x-t ∈ Icc c e := by
      simp only [mem_Icc,max_le_iff,le_min_iff]
      grind
    rw [ContinuousLinearMap.mul_apply',tiltedBox,tiltedBox]
    by_cases h : t ∈ Icc (max a (x-e)) (min b (x-c))
    · obtain ⟨i,j⟩ := both.mp h
      rw [indicator_of_mem i,indicator_of_mem j,indicator_of_mem h,← Complex.ofReal_mul,
        ← exp_add,show d*t+d*(x-t)=d*x by ring]
    · rw [indicator_of_notMem h]
      rcases not_and_or.mp (mt both.mpr h) with ha|hb
      · rw [indicator_of_notMem ha,zero_mul]
      · rw [indicator_of_notMem hb,mul_zero]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Complex.real_smul,volume_real_Icc]

def boxSlope (d ξ : ℝ) : ℂ := (d:ℂ) + ↑(-2*π*ξ) * Complex.I

theorem box_ft (a b d ξ : ℝ) :
    𝓕 (tiltedBox a b d) ξ = ∫ x in Icc a b, Complex.exp (boxSlope d ξ * x) := by
  rw [ft_eq,← integral_indicator measurableSet_Icc]
  congr 1
  funext x
  rw [tiltedBox]
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx,indicator_of_mem hx,phase,Complex.ofReal_exp,← Complex.exp_add]
    unfold boxSlope
    push_cast
    congr 1
    ring
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

theorem exp_slope_norm (d ξ x : ℝ) : ‖Complex.exp (boxSlope d ξ * x)‖ = exp (d*x) := by
  simp [boxSlope, Complex.norm_exp]

theorem box_low {a b : ℝ} (h : a ≤ b) (d ξ E : ℝ) (bd : ∀ x ∈ Icc a b, d*x ≤ E) :
    ‖𝓕 (tiltedBox a b d) ξ‖ ≤ exp E * (b-a) := by
  rw [box_ft]
  have hh : ∀ x ∈ Icc a b, ‖Complex.exp (boxSlope d ξ * x)‖ ≤ exp E :=
    fun x hx => (exp_slope_norm _ _ _).trans_le (exp_le_exp.mpr (bd x hx))
  refine (norm_setIntegral_le_of_norm_le_const (by rw [volume_Icc]; finiteness) hh).trans_eq ?_
  rw [volume_real_Icc,max_eq_left (sub_nonneg.mpr h)]

theorem box_high {a b : ℝ} (h : a ≤ b) (d ξ E : ℝ) (hξ : ξ ≠ 0)
    (bd : ∀ x ∈ Icc a b, d*x ≤ E) :
    ‖𝓕 (tiltedBox a b d) ξ‖ ≤ exp E / |ξ| := by
  have hp := abs_pos.mpr hξ
  have h0 : 2*|ξ| ≤ ‖boxSlope d ξ‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [show (boxSlope d ξ).im = -2*π*ξ by simp [boxSlope],abs_mul,abs_mul,
      abs_of_pos pi_pos,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [two_le_pi]
  have hn : 0 < ‖boxSlope d ξ‖ := by linarith
  rw [box_ft,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    integral_exp_mul_complex (norm_pos_iff.mp hn),norm_div]
  have up := exp_le_exp.mpr (bd b (right_mem_Icc.mpr h))
  have lo := exp_le_exp.mpr (bd a (left_mem_Icc.mpr h))
  apply (div_le_div_iff₀ hn hp).mpr
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp.le).trans
  rw [exp_slope_norm,exp_slope_norm]
  nlinarith [mul_le_mul_of_nonneg_right up hp.le,mul_le_mul_of_nonneg_right lo hp.le,
    mul_le_mul_of_nonneg_left h0 (exp_pos E).le]

end ElementaryRH
