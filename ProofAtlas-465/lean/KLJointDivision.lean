import Mathlib
import KLDefectFibres

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 450000
local macro (name := proveKLJointDivision) "auto_prove" : tactic =>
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
    | (apply_rules [ProofGraph.KLTransfer.dividePrefix, IsRelPrime.dvd_of_dvd_mul_left, mul_sub]; done)
    | (grind [ProofGraph.KLTransfer.dividePrefix, IsRelPrime.dvd_of_dvd_mul_left, mul_sub]; done)
    | ((try simp_all [ProofGraph.KLTransfer.dividePrefix, IsRelPrime.dvd_of_dvd_mul_left, mul_sub]); grind; done)
    | (simp_all [ProofGraph.KLTransfer.dividePrefix, IsRelPrime.dvd_of_dvd_mul_left, mul_sub]; done)
    | ((try simp_all [ProofGraph.KLTransfer.dividePrefix, IsRelPrime.dvd_of_dvd_mul_left, mul_sub]); omega; done)
    | (decide +kernel; done))

theorem divideGluedModule {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R] (a b : R) (hab : IsRelPrime b a) {L J : Type*} (P : L → (J → R) → Prop) (u u' : L) (v w : J → R) (hv : P u' (fun j => a * v j)) (hw : P u w) (hscaled : P u' (fun j => a * w j)) (hker : ∀ i y z, P i y → (P i z ↔ ∀ j, b ∣ z j - y j)) :
    P u v := by
  auto_prove

theorem cancelDistinctRoot {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R] (a b : R) (hab : IsRelPrime b a) {J : Type*} (v w : J → R) (hscaled : ∀ j, b ∣ a * v j - a * w j) :
    ∀ j, b ∣ v j - w j := by
  auto_prove

end ProofGraph.KLTransfer
