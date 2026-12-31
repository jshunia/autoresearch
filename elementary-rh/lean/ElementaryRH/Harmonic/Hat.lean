import ElementaryRH.Harmonic.Boxes

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Convolution

namespace ElementaryRH

def hat (x : ℝ) := max (1-|x|) 0
def tiltedHat (d x : ℝ) : ℂ := ↑(hat x) * ↑(exp (d*x))

theorem hat_cont : Continuous hat := by unfold hat; fun_prop

theorem hat_le (x : ℝ) : 0 ≤ hat x ∧ hat x ≤ 1 :=
  ⟨le_max_right _ _,max_le (by linarith [abs_nonneg x]) zero_le_one⟩

theorem hat_off {x : ℝ} (h : 1 ≤ |x|) : hat x = 0 := max_eq_right (by linarith)

theorem hat_support : HasCompactSupport hat := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-1) (b:=(1:ℝ)))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (hat_off h.le))

theorem hat_int : Integrable hat := hat_cont.integrable_of_hasCompactSupport hat_support

theorem hat_pair (d : ℝ) :
    tiltedHat d = tiltedBox (-1/2) (1/2) d ⋆[ContinuousLinearMap.mul ℂ ℂ]
      tiltedBox (-1/2) (1/2) d := by
  funext x
  rw [box_pair,tiltedHat]
  have h : min (1/2) (x-(-1/2)) - max (-1/2) (x-1/2) = 1-|x| := by
    rcases le_total 0 x with hx|hx
    · rw [min_eq_left (by linarith), max_eq_right (by linarith),abs_of_nonneg hx]; ring
    · rw [min_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos hx]; ring
  rw [h,hat]

theorem tiltedHat_int (d : ℝ) : Integrable (tiltedHat d) := by
  rw [hat_pair]
  exact Integrable.integrable_convolution _ (tiltedBox_int ..) (tiltedBox_int ..)

@[simp] theorem tiltedHat_zero (x : ℝ) : tiltedHat 0 x = (hat x:ℂ) := by simp [tiltedHat]

theorem hat_mass : (∫ x, hat x) = 1 := by
  have h : (∫ x, tiltedBox (-1/2) (1/2) 0 x) = 1 := by
    unfold tiltedBox
    rw [integral_indicator measurableSet_Icc]
    simp only [zero_mul,exp_zero,Complex.ofReal_one]
    rw [setIntegral_const, Complex.real_smul,volume_real_Icc]
    norm_num
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [← tiltedHat_zero,hat_pair]
  rw [integral_convolution _ (tiltedBox_int ..) (tiltedBox_int ..),h,ContinuousLinearMap.mul_apply']
  simp

theorem tiltedHat_mult (d : ℝ) : Multiplier (tiltedHat d) (4 * exp |d|) := by
  have e : exp (|d|/2) * exp (|d|/2) = exp |d| := by rw [← exp_add,add_halves]
  have h (x : ℝ) (hx : x ∈ Icc (-1/2) (1/2)) : d*x ≤ |d|/2 := by
    have hx' : |x| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg d])
  have hl (ξ : ℝ) : ‖𝓕 (tiltedBox (-1/2) (1/2) d) ξ‖ ≤ exp (|d|/2) := by
    refine (box_low (by norm_num) d ξ _ h).trans_eq ?_
    ring
  have he (ξ : ℝ) :
      ‖𝓕 (tiltedHat d) ξ‖ = ‖𝓕 (tiltedBox (-1/2) (1/2) d) ξ‖^2 := by
    rw [hat_pair,ft_convolution (tiltedBox_int ..) (tiltedBox_int ..),norm_mul,sq]
  have hc : Continuous (tiltedHat d) := by
    have := hat_cont
    unfold tiltedHat
    fun_prop
  apply Multiplier.mono (D:=4*exp |d|) _ (show exp |d| * (2*(2+log 1)) ≤ 4*exp |d| by
    rw [log_one]; linarith)
  apply multiplier_estimate hc (tiltedHat_int _) le_rfl (exp_pos _).le
  · intro ξ
    rw [he,sq]
    exact (mul_self_le_mul_self (norm_nonneg _) (hl ξ)).trans_eq e
  · intro ξ h1 h2
    exact (not_lt_of_ge h2 h1).elim
  · intro ξ h1
    have hξ := abs_pos.mp (zero_lt_one.trans h1)
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (box_high (by norm_num) d ξ _ hξ h) 2).trans_eq
    rw [div_pow, sq (exp _), e,div_eq_mul_one_div]

theorem hat_mult : Multiplier (fun x => (hat x:ℂ)) 4 := by
  simpa [show tiltedHat 0 = fun x => (hat x:ℂ) from funext tiltedHat_zero] using tiltedHat_mult 0

theorem hat_pair_sum {x : ℝ} (h : x ∈ Icc 0 1) : hat x + hat (x-1) = 1 := by
  have h0 := h.1
  have h1 := h.2
  unfold hat
  rw [abs_of_nonneg h0,abs_of_nonpos (by linarith : x-1 ≤ 0),
    max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

end ElementaryRH
