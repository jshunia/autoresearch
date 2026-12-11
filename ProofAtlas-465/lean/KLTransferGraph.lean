import Mathlib

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 450000
local macro (name := proveKLTransferGraph) "auto_prove" : tactic =>
  `(tactic| first
    | (rfl; done)
    | (assumption; done)
    | (trivial; done)
    | (contradiction; done)
    | (ac_rfl; done)
    | (decide; done)
    | (norm_num; done)
    | (omega; done)
    | (ring; done)
    | (ring_nf; done)
    | (abel; done)
    | (group; done)
    | (noncomm_ring; done)
    | (linarith; done)
    | (nlinarith; done)
    | (positivity; done)
    | (gcongr; done)
    | (bound; done)
    | (finiteness; done)
    | (tauto; done)
    | ((try push_cast); (try field_simp); ring; done)
    | ((try push_cast); norm_num; done)
    | (simp; done)
    | (simp_all; done)
    | (aesop; done)
    | (grind; done)
    | (simp_all; grind; done)
    | ((try simp_all); omega; done)
    | (decide +kernel; done))

theorem imageGraph {K T C : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup C] [Module K C] (b : C →ₗ[K] T) (c : T →ₗ[K] C) (D : C ≃ₗ[K] C) (h : ∀ t : T, b (D.symm (c t)) = 0) (x : T) (y : C) :
    (b y, c x + D y) = (b (D.symm (c x + D y)), c x + D y) := by
  auto_prove

theorem hitGraph {K T C : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup C] [Module K C] (b : C →ₗ[K] T) (c : T →ₗ[K] C) (D : C ≃ₗ[K] C) (y : C) :
    (b (D.symm y), c 0 + D (D.symm y)) = (b (D.symm y), y) := by
  auto_prove

theorem shearNormalForm {K T C : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup C] [Module K C] (b : C →ₗ[K] T) (c : T →ₗ[K] C) (D : C ≃ₗ[K] C) (h : ∀ t : T, b (D.symm (c t)) = 0) (x : T) (y : C) :
    let z := y - D.symm (c x)
    (b z - b (D.symm (c x + D z)), c x + D z) = (0, D y) := by
  auto_prove

end ProofGraph.KLTransfer
