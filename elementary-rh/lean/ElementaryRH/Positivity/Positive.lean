import ElementaryRH.Positivity.Axes

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

variable {f : ℝ → ℝ} {B K a D C R M q y ξ : ℝ} {w : ℂ}

def glowMass (K a ξ : ℝ) (w : ℂ) := ∫ u, glow K a ξ w u
def glowHeight (K : ℝ) := 2*exp K / (K*(exp (-K)/2))
def glowDensity (K a ξ : ℝ) (w : ℂ) (u : ℝ) := glow K a ξ w u / glowMass K a ξ w

theorem glowHeight_pos (hk : 0 < K) : 0 < glowHeight K := by unfold glowHeight; positivity

theorem glow_int (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (hw : ‖w‖ = 1) (ξ : ℝ) :
    Integrable (glow K a ξ w) :=
  (shade_int hk hl hu).add ((tone_int hk hl hu hw ξ).const_mul _)

theorem glow_bounds (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (hw : ‖w‖ = 1) (ξ u : ℝ) :
    hat (u/K) * (exp (-K)/2) ≤ glow K a ξ w u ∧ glow K a ξ w u ≤ hat (u/K) * (2*exp K) := by
  obtain ⟨d,e⟩ := shade_limits hk hl hu u
  obtain ⟨i,j⟩ := abs_le.mp (tone_le hw K a ξ u)
  unfold glow
  constructor <;> linarith [shade_nn K a u]

theorem glow_mass (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (hw : ‖w‖ = 1) (ξ : ℝ) :
    K * (exp (-K)/2) ≤ glowMass K a ξ w ∧ glowMass K a ξ w ≤ K * (2*exp K) := by
  have h := glow_int hk hl hu hw ξ
  have i := hat_int.comp_div hk.ne'
  have l := integral_mono (i.mul_const (exp (-K)/2)) h fun u => (glow_bounds hk hl hu hw ξ u).1
  have b := integral_mono h (i.mul_const (2*exp K)) fun u => (glow_bounds hk hl hu hw ξ u).2
  rw [integral_mul_const,Measure.integral_comp_div,hat_mass,abs_of_pos hk,smul_eq_mul,mul_one] at l b
  exact ⟨l,b⟩

theorem glow_mass_pos (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (hw : ‖w‖ = 1) (ξ : ℝ) :
    0 < glowMass K a ξ w := lt_of_lt_of_le (by positivity) (glow_mass hk hl hu hw ξ).1

theorem glow_density (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (hw : ‖w‖ = 1) (ξ : ℝ) :
    Density (2*K) (glowHeight K) (glowDensity K a ξ w) := by
  have h := glow_mass_pos hk hl hu hw ξ
  have p := glowHeight_pos hk
  refine ⟨by positivity,p.le,(glow_int hk hl hu hw ξ).div_const _,?_,?_,?_⟩
  · unfold glowDensity
    rw [integral_div,← glowMass,div_self h.ne']
  · intro u
    obtain ⟨l,b⟩ := glow_bounds hk hl hu hw ξ u
    refine ⟨div_nonneg ((mul_nonneg (hat_le _).1 (by positivity)).trans l) h.le,?_⟩
    exact div_le_div₀ (by positivity) (b.trans (mul_le_of_le_one_left (by positivity) (hat_le _).2))
      (by positivity) (glow_mass hk hl hu hw ξ).1
  · intro u hu
    have hu' : K ≤ |u| := by linarith
    simp [glowDensity,glow,tone,shade_off hk hu']

theorem Signal.glow_average (hf : Signal f B) (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1)
    (hw : ‖w‖ = 1) (y ξ : ℝ) :
    (∫ u, glowDensity K a ξ w u * f (y+u)) =
      K*((Z f K a y 0).re + (1/2)*(w * Z f K a y ξ).re) / glowMass K a ξ w := by
  unfold glowDensity
  simp_rw [div_mul_eq_mul_div,integral_div,glow,add_mul,mul_assoc (1/2:ℝ)]
  rw [integral_add (hf.test_int (shade_int hk hl hu) y)
    ((hf.test_int (tone_int hk hl hu hw ξ) y).const_mul _),integral_const_mul,
    hf.shade_eq hk,hf.tone_eq hk]
  ring

end ElementaryRH
