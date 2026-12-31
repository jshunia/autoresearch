import ElementaryRH.Signed.Tests
import ElementaryRH.Estimates.Consequences

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {g : ℝ → ℝ} {K r C y R M a ξ : ℝ}

theorem Fits.signed_recover (hk : Fits K radius) (hr : 0 < r) (hu : r ≤ 1)
    (hs : Scaled (Utent r) K R r⁻¹ M) (hm : 0 ≤ M)
    (hy : 0 ≤ y) (hc : 0 ≤ C) (h : SignedTests K y C) (ξ : ℝ) :
    ‖Z (Utent r) K (slope K R r⁻¹ y) y ξ‖ ≤
      (2*exp radius*C+M/2)*gauge K R r⁻¹ y := by
  obtain ⟨hl,ha⟩ := slope_bounds K R r⁻¹ y
  obtain ⟨t,ht,b⟩ := h r hr hu _ hl ha ξ
  have h₁ := (abs_le.mp (hk.translate hs (signal_U hr hu) hm ht y ξ)).1
  have g : baseRate y*(1+r⁻¹*decay y) ≤ 2*gauge K R r⁻¹ y := gauge_lower hk.one R _ hy
  rw [mul_assoc] at b
  have u := mul_le_mul (shift_exp hl ha ht)
    (b.trans (mul_le_mul_of_nonneg_left g hc)) (norm_nonneg _) (exp_pos _).le
  linarith only [h₁,u,mul_nonneg hm (gauge_pos hk.pos R r⁻¹ y).le]

theorem U_scaled (pnt : PrimeNumberTheorem) (hk : Fits K radius) :
    ∃ M : ℝ, 0 < M ∧ ∀ r, 0 < r → r ≤ 1 → ∀ R, Scaled (Utent r) K R r⁻¹ M := by
  obtain ⟨C,hc,h⟩ := signed_tests pnt hk
  obtain ⟨Y,hy⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and h)
  have t := (hy Y le_rfl).1
  have p := tentCost_pos
  refine ⟨2*(exp K * tentCost * (2*exp Y) + 2*exp radius*C), by positivity, fun r hr hu => ?_⟩
  apply (signal_U hr hu).absorb hk.one (inv_pos.mpr hr).le le_rfl p.le t (by positivity)
  exact fun _ _ hm hs y hY => hk.signed_recover hr hu hs hm (hy y hY).1 hc.le (hy y hY).2

theorem equation29 (pnt : PrimeNumberTheorem) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → ∀ r ∈ Icc (decay y) 1, ∀ z ∈ Icc 0 c,
      |∫ u in Ioc 0 z, Utent r (y+u)| ≤ C * rate y := by
  obtain ⟨K,hk⟩ := fits radius
  obtain ⟨M,hm,h⟩ := U_scaled pnt hk
  have t := hk.pos
  have p := mul_pos (spread_pos hk.pos) hm
  have b := tentCost_pos
  refine ⟨K*(4*exp (4*K)*tentCost + 20*(spread K*M)),by positivity,fun y hy r hr z hz => ?_⟩
  have r₀ := (decay_pos y).trans_le hr.1
  have hu : r⁻¹ * exp (-y/2) ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_one r₀]
    exact hr.1
  have sig := signal_U r₀ hr.2
  have n := (h r r₀ hr.2 y).remove sig hk.one hm.le hy hu (by norm_num : |(0:ℝ)| ≤ 2)
  have s := sig.sharp_uniform hk.one hy (a:=0) (by norm_num) hz.1 (hz.2.trans c_le)
    le_rfl b.le hu p.le n
  simpa only [zero_mul,exp_zero,one_mul,rate] using s

end ElementaryRH
