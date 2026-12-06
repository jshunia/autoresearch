import OAI.Analysis.VlasovMaxwell.Continuation.IncrementBootstrap
import OAI.Analysis.VlasovMaxwell.Regularity.CurvatureBounds

/-! Backward high-momentum characteristics reach the focusing plateaus. -/
noncomputable section
open MeasureTheory Set Metric OAI.RVM

namespace ProofGraph.RVMTails

/-- A characteristic ending at (1,0,p) starts within K in momentum of p, and
within 4K/q(p) in space of the free focusing surface -velocity(V(0)). -/
theorem backward_focusing_estimate {X V : ℝ → Vec} {F : ℝ → Vec} {p : Vec} {K : ℝ}
    (hK : 0 ≤ K) (hp : K ≤ q p / 2) (hx : X 1 = 0) (hv : V 1 = p)
    (hX : ∀ u ∈ Icc 0 1, HasDerivWithinAt X (velocity (V u)) (Icc 0 1) u)
    (hV : ∀ u ∈ Icc 0 1, HasDerivWithinAt V (F u) (Icc 0 1) u)
    (hF : ∀ u ∈ Icc 0 1, ‖F u‖ ≤ K) :
    ‖V 0 - p‖ ≤ K ∧ ‖X 0 + velocity (V 0)‖ ≤ 4 * K / q p := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have drift u (hu : u ∈ Icc 0 1) : ‖V u - p‖ ≤ K := by
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hV hF h1 hu
    rw [hv, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu.2)] at h
    nlinarith [mul_nonneg hK hu.1]
  have speed u (hu : u ∈ Icc 0 1) : ‖velocity (V u) - velocity p‖ ≤ (2 / q p) * K :=
    (velocity_local_lipschitz p _ ((drift u hu).trans hp)).trans
      (mul_le_mul_of_nonneg_left (drift u hu) (by positivity [q_pos p]))
  let Y := fun u : ℝ => X u - u • velocity p
  have dY u (hu : u ∈ Icc 0 1) : HasDerivWithinAt Y (velocity (V u) - velocity p) (Icc 0 1) u := by
    convert (hX u hu).sub ((hasDerivWithinAt_id u (Icc 0 1)).smul_const (velocity p)) using 1 <;> first | rfl | simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' dY (fun u hu => speed u ⟨hu.1,hu.2.le⟩)
  have hpos : ‖X 0 + velocity p‖ ≤ (2 / q p) * K := by
    have he : Y 1 - Y 0 = -(X 0 + velocity p) := by simp only [Y, hx, one_smul, zero_smul]; abel
    rwa [he, norm_neg] at h
  refine ⟨drift 0 h0, ?_⟩
  calc
    ‖X 0 + velocity (V 0)‖ = ‖(X 0 + velocity p) + (velocity (V 0) - velocity p)‖ := by congr 1; abel
    _ ≤ ‖X 0 + velocity p‖ + ‖velocity (V 0) - velocity p‖ := norm_add_le _ _
    _ ≤ 4 * K / q p := by linarith [speed 0 h0, show (2 / q p) * K + (2 / q p) * K = 4 * K / q p by ring]

/-- Terminal values at large momentum are initial values near the focusing surface.
The constant K is uniform in the terminal momentum and is obtained on a compact cylinder. -/
theorem focusing_transport (s : Solution)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace)
    (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace) (heq : EquationsBefore s 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Vec, K ≤ q p / 2 → ∃ y v : Vec,
      ‖v-p‖ ≤ K ∧ ‖y + velocity v‖ ≤ 4*K/q p ∧ s.f (1,0,p) = s.f (0,y,v) := by
  let D := Icc (0:ℝ) 1 ×ˢ closedBall (0:Vec) 1
  have hD : D ⊆ fieldHalfSpace := fun _ hz => hz.1.1
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:Vec) 1)).bddAbove_image
    ((hE.continuousOn.norm.add hB.continuousOn.norm).mono hD)
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro p hp
  obtain ⟨X,V,hx,hv,hX,hV,hLip⟩ := exists_characteristic_on_slab (E := s.E) (B := s.B)
    zero_le_one (right_mem_Icc.mpr zero_le_one) hE hB 0 p
  have force u (hu : u ∈ Icc 0 1) :
      ‖s.E (u,X u) + cross (velocity (V u)) (s.B (u,X u))‖ ≤ max 0 M := by
    have hd := hLip.dist_le_mul u hu 1 (right_mem_Icc.mpr zero_le_one)
    have hz : X u ∈ closedBall (0 : Vec) 1 := by
      simp only [hx, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)] at hd
      exact hd.trans (by linarith [hu.1])
    have hmag := (norm_cross_le (velocity (V u)) (s.B (u,X u))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one _).le)
    exact (norm_add_le _ _).trans ((add_le_add le_rfl hmag).trans
      ((hM ⟨(u,X u), ⟨hu,hz⟩,rfl⟩).trans (le_max_right _ _)))
  obtain ⟨hp₀,hx₀⟩ := backward_focusing_estimate (le_max_left _ _) hp hx hv hX hV force
  refine ⟨X 0,V 0,hp₀,hx₀,?_⟩
  have h := transport_on_characteristic_before hf heq zero_le_one le_rfl
    (fun u hu => (hX u hu).continuousWithinAt) (fun u hu => (hV u hu).continuousWithinAt)
    (fun u hu => (hX u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (fun u hu => (hV u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  simpa [hx,hv] using h

end ProofGraph.RVMTails
