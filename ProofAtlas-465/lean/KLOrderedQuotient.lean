import Mathlib
import KLDefectFibres

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 450000
local macro (name := proveKLOrderedQuotient) "auto_prove" : tactic =>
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
    | (apply_rules [ProofGraph.KLTransfer.dividePrefix, ProofGraph.KLTransfer.oneNewLabel, Finset.sum_range_succ, finrank_bot, Pi.smul_apply, smul_eq_mul]; done)
    | (grind [ProofGraph.KLTransfer.dividePrefix, ProofGraph.KLTransfer.oneNewLabel, Finset.sum_range_succ, finrank_bot, Pi.smul_apply, smul_eq_mul]; done)
    | ((try simp_all [ProofGraph.KLTransfer.dividePrefix, ProofGraph.KLTransfer.oneNewLabel, Finset.sum_range_succ, finrank_bot, Pi.smul_apply, smul_eq_mul]); grind; done)
    | (simp_all [ProofGraph.KLTransfer.dividePrefix, ProofGraph.KLTransfer.oneNewLabel, Finset.sum_range_succ, finrank_bot, Pi.smul_apply, smul_eq_mul]; done)
    | ((try simp_all [ProofGraph.KLTransfer.dividePrefix, ProofGraph.KLTransfer.oneNewLabel, Finset.sum_range_succ, finrank_bot, Pi.smul_apply, smul_eq_mul]); omega; done)
    | (decide +kernel; done))

theorem orderedRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (p : ℕ → Submodule K V) (v : ℕ → V) [∀ i : ℕ, Decidable (v i ∈ p i)] (h0 : p 0 = ⊥) (hs : ∀ i, p (i+1) = p i ⊔ Submodule.span K {v i}) (n : ℕ) :
    Module.finrank K (p n) = ∑ i ∈ Finset.range n, (if v i ∈ p i then 0 else 1) := by
  induction n <;> auto_prove

end ProofGraph.KLTransfer
