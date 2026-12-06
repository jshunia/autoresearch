import PlanarFPP.Displacement
import PlanarFPP.Geometry
import AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
import AhlbergHoffman.Strict.Statements.Interfaces.AssumptionA1OfNoAtomsMoment
import AhlbergHoffman.Strict.Statements.Main.StrictConvexShapeNormOfNoAtoms

/-! # Strict convexity for absolutely continuous edge laws

Theorem 1.1 of *Strict convexity of planar first-passage shapes for absolutely
continuous laws*, in OpenAI's square-lattice model. The geometric input is the
checked strict-convexity theorem of Armstrong and Bou-Rabee. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open OAI.CompanionFPP

namespace PlanarFPP

private theorem shape_of_iid_on_grid {G : SimpleGraph Vertex} (hG : G = AhlbergHoffman.grid)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    {a : ℝ} (ha : 0 < a) (hexp : Integrable (fun t : ℝ≥0 => Real.exp (a * t)) ν)
    (P : Measure (G.edgeSet → ℝ≥0)) [IsProbabilityMeasure P]
    (hind : iIndepFun (fun (e : G.edgeSet) (ω : G.edgeSet → ℝ≥0) => ω e) P)
    (hlaw : ∀ e : G.edgeSet, HasLaw (fun ω : G.edgeSet → ℝ≥0 => ω e) ν P) :
    (∃ μ : TimeNorm, HasShapeNorm P μ) ∧
      ∀ μ : TimeNorm, HasShapeNorm P μ →
        StrictConvex ℝ {v | μ.seminorm v ≤ 1} ∧ StrictlyConvexLimitShape μ := by
  subst G
  have hAtom := nullSingleton_of_absolutelyContinuous hac
  have h₂ := finite_second_moment ha hexp
  have hiid : AhlbergHoffman.IsIIDWeights P ν := ⟨hind, hlaw⟩
  have hA1 := AhlbergHoffman.Strict.assumptionA1_of_noAtoms_moment P ν hAtom hiid
    2 (by norm_num) h₂
  constructor
  · obtain ⟨ρ, hρ⟩ := AhlbergHoffman.exists_isShapeNorm P hA1
    exact ⟨productNorm ρ, (hasShapeNorm_grid_iff P _).2 (by simpa using hρ)⟩
  · intro μ hμ
    have hsc := AhlbergHoffman.Strict.strictConvex_shapeNorm_of_noAtoms P ν hAtom hiid
      2 (by norm_num) h₂ (euclideanNorm μ) ((hasShapeNorm_grid_iff P μ).1 hμ)
    have h := strictConvex_of_euclidean μ hsc
    exact ⟨h, strictlyConvexLimitShape_of_strictConvex μ h⟩

/-- For any joint law of independent square-lattice edge weights with common
marginal ν, the shape norm exists and its unit ball is strictly convex. -/
theorem strictConvex_limitShape_of_iid
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    (hmoment : ∃ a : ℝ, 0 < a ∧ Integrable (fun t : ℝ≥0 => Real.exp (a * t)) ν)
    (P : Measure (Edge → ℝ≥0)) [IsProbabilityMeasure P]
    (hind : iIndepFun (fun (e : Edge) (ω : Edge → ℝ≥0) => ω e) P)
    (hlaw : ∀ e : Edge, HasLaw (fun ω : Edge → ℝ≥0 => ω e) ν P) :
    (∃ μ : TimeNorm, HasShapeNorm P μ) ∧
      ∀ μ : TimeNorm, HasShapeNorm P μ →
        StrictConvex ℝ {v | μ.seminorm v ≤ 1} ∧ StrictlyConvexLimitShape μ := by
  obtain ⟨a, ha, hexp⟩ := hmoment
  exact shape_of_iid_on_grid lattice_eq_grid ν hac ha hexp P hind hlaw

/-- Theorem 1.1 for the iid product measure. The only law assumptions are
Lebesgue absolute continuity and one finite positive exponential moment.
The limit is identified by almost-sure, sublinear error in actual passage times. -/
theorem strictConvex_limitShape
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    (hmoment : ∃ a : ℝ, 0 < a ∧ Integrable (fun t : ℝ≥0 => Real.exp (a * t)) ν) :
    let P := Measure.infinitePi (fun _ : Edge => ν)
    (∃ μ : TimeNorm, HasShapeNorm P μ) ∧
      ∀ μ : TimeNorm, HasShapeNorm P μ →
        StrictConvex ℝ {v | μ.seminorm v ≤ 1} ∧ StrictlyConvexLimitShape μ := by
  apply strictConvex_limitShape_of_iid ν hac hmoment
  · exact iIndepFun_infinitePi (P := fun _ : Edge => ν) (X := fun _ => id) (fun _ => measurable_id)
  · intro e
    exact (measurePreserving_eval_infinitePi (fun _ : Edge => ν) e).hasLaw

/-- In the wording of the paper, every segment contained in the boundary
has equal endpoints. -/
theorem no_flat_boundary_segment
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    (hmoment : ∃ a : ℝ, 0 < a ∧ Integrable (fun t : ℝ≥0 => Real.exp (a * t)) ν)
    {μ : TimeNorm} (hμ : HasShapeNorm (Measure.infinitePi (fun _ : Edge => ν)) μ)
    {x y : Plane} (hseg : segment ℝ x y ⊆ frontier {v | μ.seminorm v ≤ 1}) : x = y :=
  eq_of_segment_subset_frontier μ ((strictConvex_limitShape ν hac hmoment).2 μ hμ).1 hseg

end PlanarFPP
