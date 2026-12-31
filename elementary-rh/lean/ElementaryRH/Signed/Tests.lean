import ElementaryRH.Signed.Grid

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {g : ℝ → ℝ} {K r C y R M a ξ : ℝ}

def shiftPrice := (2:ℝ)^809 * exp (radius/2)
theorem shiftPrice_pos : 0 < shiftPrice := by unfold shiftPrice; positivity

theorem equation28 (pnt : PrimeNumberTheorem) (hk : Fits K radius) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, ∀ r, 0 < r → r ≤ 1 →
      ∀ g, Supported K g →
        volume {h ∈ Icc (-radius) radius |
          C * baseRate y * (1+r⁻¹*decay y) < ∫ u, g u * Utent r (y+h+u)} ≤
          ENNReal.ofReal (2*exceptionCap) := by
  obtain ⟨C,hc,grid⟩ := grid_mixture pnt _ radius_pos.le
  obtain ⟨A,ha,b⟩ := equation15 pnt hk
  let J := (C*(1+lipCost K)+A*shiftPrice) / gain K
  have hp := gain_pos hk.pos
  have hL := lipCost_pos hk.pos
  have hS := shiftPrice_pos
  refine ⟨J,by unfold J; positivity,?_⟩
  filter_upwards [grid (3*K+c),eventually_ge_atTop radius] with y test hy
  have pp := baseRate_pos (radius_pos.le.trans hy)
  have pd := decay_pos y
  intro r hr hu g hg
  refine le_trans (measure_mono ?_) (test _ _ (altered_grid hk hg hr hu))
  intro h hh
  obtain ⟨ih,hx⟩ := hh
  have hd := abs_le.mpr ih
  have f := equation27 hk (b (y+h) (by linarith [ih.1]) 0 (by norm_num))
  have upper : baseRate (y+h) ≤ shiftPrice * baseRate y := rate_shift hy hd
  have neg := (neg_le_abs _).trans (f.trans (mul_le_mul_of_nonneg_left upper ha.le))
  have goal := mul_lt_mul_of_pos_left hx hp
  have j : gain K * (J * baseRate y * (1+r⁻¹*decay y)) =
      (C*(1+lipCost K)+A*shiftPrice) * baseRate y * (1+r⁻¹*decay y) := by
    unfold J
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  rw [j] at goal
  refine ⟨ih,?_⟩
  rw [altered_eq hk hg hr hu]
  linarith only [goal,neg,mul_nonneg (mul_pos hc hL).le pp.le,
    (mul_pos (mul_pos (mul_pos hc pp) (inv_pos.mpr hr)) pd).le,
    (mul_pos (mul_pos (mul_pos (mul_pos ha hS) pp) (inv_pos.mpr hr)) pd).le]

def SignedTests (K y C : ℝ) : Prop := ∀ r, 0 < r → r ≤ 1 →
  ∀ a, 0 ≤ a → a ≤ 1 → ∀ ξ, ∃ h, |h| ≤ radius ∧
    ‖Z (Utent r) K a (y+h) ξ‖ ≤ C*baseRate y*(1+r⁻¹*decay y)

theorem signed_tests (pnt : PrimeNumberTheorem) (hk : Fits K radius) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, SignedTests K y C := by
  obtain ⟨C,hc,h⟩ := equation28 pnt hk
  have p := hk.pos
  refine ⟨2*C/K,by positivity,?_⟩
  filter_upwards [h] with y test
  intro r hr hu a hl ha ξ
  let bad (w : ℂ) := {t ∈ Icc (-radius) radius | C*baseRate y*(1+r⁻¹*decay y) <
    ∫ u, tone K a ξ w u * Utent r (y+t+u)}
  obtain ⟨t,ht,good⟩ := same_shift bad (fun w hw => test r hr hu _ (tone_supported p hl ha ξ hw))
  have b (i : Fin 4) : (axes i * Z (Utent r) K a (y+t) ξ).re ≤
      C*baseRate y*(1+r⁻¹*decay y) / K := by
    have h₁ : (∫ u, tone K a ξ (axes i) u * Utent r (y+t+u)) ≤ C*baseRate y*(1+r⁻¹*decay y) :=
      le_of_not_gt fun el => good i ⟨abs_le.mp ht,el⟩
    rw [(signal_U hr hu).tone_eq p] at h₁
    rw [le_div_iff₀ p,mul_comm]
    exact h₁
  exact ⟨t,ht,(axes_bound b).trans_eq (by ring)⟩

end ElementaryRH
