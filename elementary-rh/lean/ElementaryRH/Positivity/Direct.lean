import ElementaryRH.Positivity.Recover

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

variable {f : ℝ → ℝ} {B K a D C R M q y ξ : ℝ} {w : ℂ}

theorem equation15 (pnt : PrimeNumberTheorem) (hk : Fits K radius) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → ∀ a : ℝ, |a| ≤ 2 → NearBound F K a y (C*baseRate y) := by
  obtain ⟨M,hm,h⟩ := F_scaled pnt hk
  refine ⟨spread K * M,mul_pos (spread_pos hk.pos) hm,fun y hy a ha => ?_⟩
  exact (h y).remove signal_F hk.one hm.le hy (by simp) ha

theorem equation16 (pnt : PrimeNumberTheorem) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y →
      |∫ u in Set.Ioc 0 c, exp (2*u)*F (y+u)| ≤ C * ((1+y)^810 * exp (-y/2)) := by
  obtain ⟨K,hk⟩ := fits radius
  obtain ⟨C,hc,h⟩ := equation15 pnt hk
  have := hk.pos
  refine ⟨K * (4 * exp (4*K) * 12 + 20*C),by positivity,fun y hy => ?_⟩
  exact signal_F.sharp_uniform (q:=0) (B₀:=12) hk.one hy (by norm_num) c_pos.le c_le
    (by norm_num) (by norm_num) (by simp) hc.le (h y hy 2 (by norm_num))

end ElementaryRH
