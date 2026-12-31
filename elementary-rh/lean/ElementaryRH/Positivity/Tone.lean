import ElementaryRH.ZeroMode.Constant

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

def shade (K a u : ℝ) := hat (u/K) * exp (a*u)
def tone (K a ξ : ℝ) (w : ℂ) (u : ℝ) := shade K a u * (w * phase (u/K) ξ).re
def glow (K a ξ : ℝ) (w : ℂ) (u : ℝ) := shade K a u + (1/2)*tone K a ξ w u

variable {f : ℝ → ℝ} {B K a D C R M q y ξ : ℝ} {w : ℂ}

theorem shade_cont (K a : ℝ) : Continuous (shade K a) := by
  have := hat_cont
  unfold shade
  fun_prop

theorem tone_cont (K a ξ : ℝ) (w : ℂ) : Continuous (tone K a ξ w) := by
  have := shade_cont K a
  unfold tone phase
  fun_prop

theorem shade_off (hk : 0 < K) {u : ℝ} (h : K ≤ |u|) : shade K a u = 0 := by
  have t : 1 ≤ |u/K| := by rw [abs_div,abs_of_pos hk]; exact (one_le_div hk).mpr h
  rw [shade,hat_off t,zero_mul]

theorem tone_off (hk : 0 < K) {u : ℝ} (h : K ≤ |u|) : tone K a ξ w u = 0 := by
  rw [tone,shade_off hk h,zero_mul]

theorem shade_nn (K a u : ℝ) : 0 ≤ shade K a u := mul_nonneg (hat_le _).1 (exp_pos _).le

theorem shade_limits (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (u : ℝ) :
    hat (u/K) * exp (-K) ≤ shade K a u ∧ shade K a u ≤ hat (u/K) * exp K := by
  rcases le_total K |u| with h|h
  · have t : 1 ≤ |u/K| := by rw [abs_div,abs_of_pos hk]; exact (one_le_div hk).mpr h
    simp [shade,hat_off t]
  have b : |a*u| ≤ K := by
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp b).1) (hat_le _).1,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp b).2) (hat_le _).1⟩

theorem tone_le (hw : ‖w‖ = 1) (K a ξ u : ℝ) : |tone K a ξ w u| ≤ shade K a u := by
  rw [tone,abs_mul,abs_of_nonneg (shade_nn ..)]
  exact mul_le_of_le_one_right (shade_nn ..) ((Complex.abs_re_le_norm _).trans
    (by rw [norm_mul,hw,norm_phase,one_mul]))

theorem shade_le (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (u : ℝ) : shade K a u ≤ exp K :=
  (shade_limits hk hl hu u).2.trans (mul_le_of_le_one_left (exp_pos _).le (hat_le _).2)

theorem shade_int (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) : Integrable (shade K a) := by
  refine ((hat_int.comp_div hk.ne').mul_const (exp K)).mono'
    (shade_cont ..).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (shade_nn ..)]
  exact (shade_limits hk hl hu u).2

theorem tone_int (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (hw : ‖w‖ = 1) (ξ : ℝ) :
    Integrable (tone K a ξ w) :=
  (shade_int hk hl hu).mono' (tone_cont ..).aestronglyMeasurable
    (Eventually.of_forall fun u => (Real.norm_eq_abs _).trans_le (tone_le hw K a ξ u))

theorem Signal.test_int (hf : Signal f B) {g : ℝ → ℝ} (hg : Integrable g) (y : ℝ) :
    Integrable (fun u => g u * f (y+u)) := by
  exact hg.mul_bdd (c:=B) (hf.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hf.bound _))

theorem Signal.tone_eq (hf : Signal f B) (hk : 0 < K) (a y ξ : ℝ) (w : ℂ) :
    (∫ u, tone K a ξ w u * f (y+u)) = K * (w * Z f K a y ξ).re := by
  let g (x : ℝ) := w * (phase x ξ * packet f K a y x)
  have i : Integrable g := (phase_int (hf.packet_int ..) _).const_mul w
  have eq (u : ℝ) : tone K a ξ w u * f (y+u) = (g (u/K)).re := by
    unfold g
    rw [tone,shade,packet,wave,mul_div_cancel₀ u hk.ne',mul_assoc a K,
      mul_div_cancel₀ u hk.ne',← mul_assoc w]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
    ring
  simp_rw [eq]
  rw [Measure.integral_comp_div (fun x => (g x).re) K,abs_of_pos hk,smul_eq_mul]
  congr 1
  have h : (∫ x, (g x).re) = (∫ x, g x).re := integral_re i
  rw [h,Z,ft_eq,← integral_const_mul]

theorem Signal.shade_eq (hf : Signal f B) (hk : 0 < K) (a y : ℝ) :
    (∫ u, shade K a u * f (y+u)) = K * (Z f K a y 0).re := by
  simpa [tone] using hf.tone_eq hk a y 0 1

end ElementaryRH
