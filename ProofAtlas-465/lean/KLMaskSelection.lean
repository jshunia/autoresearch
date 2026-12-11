import Mathlib

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 450000
local macro (name := proveKLMaskSelection) "auto_prove" : tactic =>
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
    | (apply_rules [smul_eq_zero, map_zero, LinearEquiv.symm_apply_apply, map_add, map_sub]; done)
    | (grind [smul_eq_zero, LinearEquiv.symm_apply_apply]; done)
    | ((try simp_all [smul_eq_zero, map_zero, LinearEquiv.symm_apply_apply, map_add, map_sub]); grind; done)
    | (simp_all [smul_eq_zero, map_zero, LinearEquiv.symm_apply_apply, map_add, map_sub]; done)
    | ((try simp_all [smul_eq_zero, map_zero, LinearEquiv.symm_apply_apply, map_add, map_sub]); omega; done)
    | (decide +kernel; done))

theorem transferImage {K T C : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup C] [Module K C] (b : C →ₗ[K] T) (c : T →ₗ[K] C) (D : C ≃ₗ[K] C) (r : K) (h : ∀ t : T, b (D.symm (c t)) = r • t) (w : T) (hw : w ≠ 0) (hc : c w = 0) (x : T) (y : C) :
    (∃ t : T, ∃ a : C, a = D.symm (y - c t) ∧ b a = x) ↔ b (D.symm y) = x := by
  auto_prove

theorem flipMonomial {R : Type*} [CommRing R] (p z root k a : R) (hz : a = root - 2 * z) (hk : k = p * a) :
    p * (root - z) = p * z + k := by
  auto_prove

theorem oppositeRoot {R : Type*} [CommRing R] (a b : R) (h : b = -a) (bit : Bool) :
    (if !bit then b else 0) + (if bit then 0 else a) = 0 := by
  auto_prove

theorem defectExponent (up down stayUp stayDown len m d : ℕ) (hl : len + down = up) (hm : m = up + down + stayUp + stayDown) (hd : d = down + stayDown) :
    (m : ℤ) - len - 2 * d = (stayUp : ℤ) - stayDown := by
  auto_prove

end ProofGraph.KLTransfer
