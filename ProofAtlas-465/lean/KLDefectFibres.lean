import Mathlib

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 450000
local macro (name := proveKLDefectFibres) "auto_prove" : tactic =>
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
    | (apply_rules [IsRelPrime.dvd_of_dvd_mul_left, mul_sub, Submodule.apply_mem_span_image_of_mem_span, Submodule.finrank_sup_span_singleton, Submodule.span_singleton_le_iff_mem, sup_eq_left]; done)
    | (grind [IsRelPrime.dvd_of_dvd_mul_left, mul_sub, Submodule.apply_mem_span_image_of_mem_span, Submodule.finrank_sup_span_singleton, Submodule.span_singleton_le_iff_mem, sup_eq_left]; done)
    | ((try simp_all [IsRelPrime.dvd_of_dvd_mul_left, mul_sub, Submodule.apply_mem_span_image_of_mem_span, Submodule.finrank_sup_span_singleton, Submodule.span_singleton_le_iff_mem, sup_eq_left]); grind; done)
    | (simp_all [IsRelPrime.dvd_of_dvd_mul_left, mul_sub, Submodule.apply_mem_span_image_of_mem_span, Submodule.finrank_sup_span_singleton, Submodule.span_singleton_le_iff_mem, sup_eq_left]; done)
    | ((try simp_all [IsRelPrime.dvd_of_dvd_mul_left, mul_sub, Submodule.apply_mem_span_image_of_mem_span, Submodule.finrank_sup_span_singleton, Submodule.span_singleton_le_iff_mem, sup_eq_left]); omega; done)
    | (decide +kernel; done))

theorem divideGluedPair {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R] (a b : R) (hab : IsRelPrime b a) {L : Type*} (P : L → R → Prop) (u u' : L) (v w : R) (hv : P u' (a * v)) (hw : P u w) (hscaled : P u' (a * w)) (hker : ∀ i y z, P i y → (P i z ↔ b ∣ z - y)) :
    P u v := by
  auto_prove

theorem dividePrefix {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R] (a b : R) (hab : IsRelPrime b a) (v w : R) (h : b ∣ a * v - a * w) :
    b ∣ v - w := by
  auto_prove

theorem sharedReflection {R : Type*} [CommRing R] (a px py qx qy : R) (hx : px = 0) (hy : py - a * qy = 0) :
    (px + a * qx, py) = (a * qx, a * qy) := by
  auto_prove

theorem nestedLabels {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (v : V) (S : Set V) (h : f v ∉ Submodule.span K (f '' S)) :
    v ∉ Submodule.span K S := by
  auto_prove

theorem oneNewLabel {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (p : Submodule K V) (v : V) [Decidable (v ∈ p)] :
    Module.finrank K (p ⊔ Submodule.span K {v} : Submodule K V) = Module.finrank K p + (if v ∈ p then 0 else 1) := by
  auto_prove

end ProofGraph.KLTransfer
