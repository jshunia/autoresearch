import PlanarFPP.Passage
import AhlbergHoffman.Infra.Convex.Basic

open Filter Set
open scoped Topology
open OAI.CompanionFPP

namespace PlanarFPP

/-- Pull strict convexity from Euclidean coordinates to the pair of real
coordinates in the OpenAI model. -/
theorem strictConvex_of_euclidean (μ : TimeNorm)
    (h : StrictConvex ℝ {x | (euclideanNorm μ).1 x ≤ 1}) :
    StrictConvex ℝ {x | μ.seminorm x ≤ 1} := by
  have hs := (coordinates.symm.strictConvex_preimage (s := {x | (euclideanNorm μ).1 x ≤ 1})).2 h
  convert hs using 1
  ext x
  change μ.seminorm x ≤ 1 ↔ μ.seminorm (coordinates (coordinates.symm x)) ≤ 1
  rw [coordinates.apply_symm_apply]

private theorem continuous_timeNorm (μ : TimeNorm) : Continuous μ.seminorm := by
  have hc := (AhlbergHoffman.Convex.continuous_seminorm (euclideanNorm μ).1).comp
    coordinates.symm.continuous
  convert hc using 1
  funext x
  change μ.seminorm x = μ.seminorm (coordinates (coordinates.symm x))
  rw [coordinates.apply_symm_apply]

/-- Interior points of the norm unit ball have norm strictly below one. -/
private theorem lt_one_of_interior (μ : TimeNorm) {z : Plane}
    (hz : z ∈ interior {v | μ.seminorm v ≤ 1}) : μ.seminorm z < 1 := by
  have hc : Tendsto (fun s : ℝ => s • z) (𝓝 1) (𝓝 z) := by
    have hc : Continuous (fun s : ℝ => s • z) := by fun_prop
    simpa only [ContinuousAt, one_smul] using (hc.continuousAt (x := (1 : ℝ)))
  have he := (hc.eventually (mem_interior_iff_mem_nhds.mp hz)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  have hgt : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hsz⟩ := (hgt.and he).exists
  change 1 < s at hs
  change μ.seminorm (s • z) ≤ 1 at hsz
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < s)] at hsz
  by_contra! h
  nlinarith

/-- Mathlib's strict convexity implies the exact strict chord inequality in
OpenAI's formulation, including for arbitrary distinct boundary points. -/
theorem strictlyConvexLimitShape_of_strictConvex (μ : TimeNorm)
    (h : StrictConvex ℝ {v | μ.seminorm v ≤ 1}) : StrictlyConvexLimitShape μ := by
  have hclosed : IsClosed {v | μ.seminorm v ≤ 1} :=
    isClosed_le (continuous_timeNorm μ) continuous_const
  intro x y hx hy hxy t ht ht'
  apply lt_one_of_interior
  exact h (hclosed.frontier_subset hx) (hclosed.frontier_subset hy) hxy
    (sub_pos.mpr ht') ht (sub_add_cancel 1 t)

theorem eq_of_segment_subset_frontier (μ : TimeNorm)
    (h : StrictConvex ℝ {v | μ.seminorm v ≤ 1}) {x y : Plane}
    (hseg : segment ℝ x y ⊆ frontier {v | μ.seminorm v ≤ 1}) : x = y := by
  have hc : IsClosed {v | μ.seminorm v ≤ 1} :=
    isClosed_le (continuous_timeNorm μ) continuous_const
  exact h.eq_of_openSegment_subset_frontier
    (hc.frontier_subset (hseg (left_mem_segment ℝ x y)))
    (hc.frontier_subset (hseg (right_mem_segment ℝ x y)))
    ((openSegment_subset_segment ℝ x y).trans hseg)

end PlanarFPP
