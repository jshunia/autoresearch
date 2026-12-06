import OAI.Probability.LatticePassage.Model
import AhlbergHoffman.Statements.IsShapeNorm
import Mathlib.Analysis.Convex.ContinuousLinearEquiv

/-! Identify the two descriptions of the square lattice, including the cost of
every walk. This makes the almost-sure shape theorem a statement about OpenAI's
passage time and its norm on ℝ × ℝ. -/

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
open OAI.CompanionFPP

namespace PlanarFPP

/-- The unoriented nearest-neighbor graphs in the two libraries coincide. -/
theorem lattice_eq_grid : lattice = AhlbergHoffman.grid := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [lattice, AhlbergHoffman.grid, SimpleGraph.fromRel_adj, Prod.mk.injEq,
    Prod.mk_add_mk, add_zero]
  simp only [ne_eq, Prod.mk.injEq, abs_eq_max_neg, max_def]
  split <;> split <;> omega

theorem pathCost_eq_walkCost (ω : AhlbergHoffman.Config) {u v : Vertex}
    (p : AhlbergHoffman.grid.Walk u v) :
    pathCost (fun e => (ω e : ℝ)) p = (AhlbergHoffman.walkCost ω p : ℝ) := by
  induction p with
  | nil => simp [AhlbergHoffman.walkCost]
  | @cons u v w h p ih =>
    simpa [AhlbergHoffman.walkCost, SimpleGraph.Walk.darts, edgeCost] using
      congrArg (fun r : ℝ => (ω ⟨s(u, v), h⟩ : ℝ) + r) ih

theorem passageTime_eq (ω : AhlbergHoffman.Config) (u v : Vertex) :
    passageTime (fun e => (ω e : ℝ)) u v = (AhlbergHoffman.passageTime ω u v : ℝ) := by
  unfold passageTime AhlbergHoffman.passageTime
  rw [NNReal.coe_iInf]
  change (⨅ p : AhlbergHoffman.grid.Walk u v, _) = _
  simp_rw [pathCost_eq_walkCost]

/-- Euclidean coordinates, in the order used for OpenAI's lattice embedding. -/
noncomputable def coordinates : AhlbergHoffman.Plane ≃L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem coordinates_toPlane (z : Vertex) :
    coordinates (AhlbergHoffman.toPlane z) = embed z := by
  rfl

noncomputable def euclideanNorm (μ : TimeNorm) : AhlbergHoffman.PlaneNorm :=
  ⟨μ.seminorm.comp coordinates.toLinearEquiv.toLinearMap, fun x hx =>
    coordinates.injective (by simpa using μ.definite _ hx)⟩

noncomputable def productNorm (μ : AhlbergHoffman.PlaneNorm) : TimeNorm where
  seminorm := μ.1.comp coordinates.symm.toLinearEquiv.toLinearMap
  definite x hx := coordinates.symm.injective (by simpa using μ.2 _ hx)

@[simp] theorem euclideanNorm_productNorm (μ : AhlbergHoffman.PlaneNorm) :
    euclideanNorm (productNorm μ) = μ := by
  apply Subtype.ext
  ext x
  change μ.1 (coordinates.symm (coordinates x)) = μ.1 x
  rw [coordinates.symm_apply_apply]

/-- The almost-sure limit shape: the passage time to each distant lattice point
differs from its time-constant norm by sublinear error in the Euclidean distance. -/
def HasShapeNorm {G : SimpleGraph Vertex} (P : Measure (G.edgeSet → ℝ≥0)) (μ : TimeNorm) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun z : Vertex =>
    |passageTime (fun e => (ω e : ℝ)) 0 z - μ.seminorm (embed z)| /
      ‖AhlbergHoffman.toPlane z‖) cofinite (𝓝 0)

theorem hasShapeNorm_grid_iff (P : Measure AhlbergHoffman.Config) (μ : TimeNorm) :
    HasShapeNorm P μ ↔ AhlbergHoffman.IsShapeNorm P (euclideanNorm μ) := by
  simp only [HasShapeNorm, AhlbergHoffman.IsShapeNorm, passageTime_eq, euclideanNorm,
    Seminorm.comp_apply, ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    coordinates_toPlane]

end PlanarFPP
