import ElementaryRH.RealMoments.Series

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments

open Set
theorem unit_ode {F A : ℝ → ℂ} (ha : ContinuousOn A (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (F t * A t) t) (h0 : F 0 ≠ 0) : F 1 ≠ 0 := by
  let B (t : ℝ) := A (min 1 (max t 0))
  have hb : Continuous B := ha.comp_continuous (by fun_prop)
    (fun t => ⟨le_min zero_le_one (le_max_right ..), min_le_left ..⟩)
  let Y (t : ℝ) := F t * Complex.exp (-(∫ u in (0:ℝ)..t, B u))
  have d (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt Y (0:ℂ) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have db := intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
    have e : B t = A t := by unfold B; rw [max_eq_left ht.1,min_eq_right ht.2]
    convert (h t ht).mul db.neg.cexp using 1
    rw [e]
    ring
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => 0) d
    (intervalIntegrable_const)
  intro hf
  simp [Y,hf,h0] at q

theorem segment_right {s : ℂ} (hs : 1/2 < s.re) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1/2 < (1+(t:ℂ)*(s-1)).re := by
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,zero_mul,sub_zero]
  rcases ht.1.eq_or_lt with e|h
  · rw [← e]; norm_num
  nlinarith [mul_lt_mul_of_pos_left hs h,ht.2]

theorem ode_right {F A : ℂ → ℂ}
    (hc : ∀ s : ℂ, 1/2 < s.re → ContinuousAt A s)
    (hd : ∀ (k : ℂ) (t : ℝ), 1/2 < (1 + (t:ℂ)*k).re →
      HasDerivAt (fun u : ℝ => F (1 + (u:ℂ)*k))
        (F (1 + (t:ℂ)*k) * (A (1 + (t:ℂ)*k)*k)) t)
    (hf : F 1 ≠ 0) (s : ℂ) (hs : 1/2 < s.re) : F s ≠ 0 := by
  let l (t : ℝ) := 1+(t:ℂ)*(s-1)
  have e := unit_ode (F:=fun t => F (l t)) (A:=fun t => A (l t)*(s-1))
    (fun t ht => ((hc _ (segment_right hs ht)).comp (f:=l) (by unfold l; fun_prop)).continuousWithinAt.mul
      continuousWithinAt_const)
    (fun t ht => hd (s-1) t (segment_right hs ht)) (by simpa [l] using hf)
  simpa [l] using e

end ElementaryRH.Moments
