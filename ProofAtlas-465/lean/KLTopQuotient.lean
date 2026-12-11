import Mathlib

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 850000
local macro (name := proveKLTopQuotient) "auto_prove" : tactic =>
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

/-- The generic map in complementary coordinates, over the function field K. -/
def blockTransfer {K T C : Type*} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup C] [Module K C]
    (b : C →ₗ[K] T) (c : T →ₗ[K] C) (A : C ≃ₗ[K] C) :
    (T × C) →ₗ[K] (T × C) :=
  (b.comp (LinearMap.snd K T C)).prod
    ((c.comp (LinearMap.fst K T C)) + (A.toLinearMap.comp (LinearMap.snd K T C)))

/-- The generic transfer quotient is the top space. The nonzero vector models
the unique row at the top endpoint. We only need scalarity for nonnegative
powers of the complementary block. Its inverse need not lift to bimodules. -/
noncomputable def topQuotientEquiv {K T C : Type*} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (b : C →ₗ[K] T) (c : T →ₗ[K] C) (A : C ≃ₗ[K] C)
    (hrow : ∃ w : T, w ≠ 0 ∧ c w = 0)
    (hscalar : ∀ i : ℕ, ∃ r : K, ∀ t : T, b ((A.toLinearMap ^ i) (c t)) = r • t) :
    ((T × C) ⧸ LinearMap.range (blockTransfer b c A)) ≃ₗ[K] T := by
  -- On the largest forward-invariant subspace in the kernel of b, the
  -- restriction of A is injective, hence onto by finite dimensionality.
  let P : Submodule K C := ⨅ n : ℕ, LinearMap.ker (b.comp (A.toLinearMap ^ n))
  have hP (y : C) : y ∈ P ↔ ∀ n : ℕ, b ((A.toLinearMap ^ n) y) = 0 := by
    simp only [P, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have hinv : ∀ y ∈ P, A.toLinearMap y ∈ P := by
    intro y hy
    apply (hP _).mpr
    intro i
    simpa only [pow_succ, Module.End.mul_apply] using (hP y).mp hy (i + 1)
  have hker : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr A.injective
  have hstable : P.comap A.toLinearMap = P := by
    rw [LinearMap.comap_eq_sup_ker_of_disjoint hinv (by rw [hker]; exact disjoint_bot_right),
      hker, sup_bot_eq]
  have hc (t : T) : c t ∈ P := by
    apply (hP _).mpr
    intro i
    obtain ⟨w, hw, hcw⟩ := hrow
    obtain ⟨r, hr⟩ := hscalar i
    have hzero : r • w = 0 := by rw [← hr w, hcw, map_zero, map_zero]
    rw [hr t, (smul_eq_zero.mp hzero).resolve_right hw, zero_smul]
  have hschur (t : T) : b (A.symm (c t)) = 0 := by
    have hmem : A.symm (c t) ∈ P := by
      rw [← hstable]
      change A (A.symm (c t)) ∈ P
      rw [A.apply_symm_apply]
      exact hc t
    simpa only [pow_zero, Module.End.one_apply] using (hP _).mp hmem 0
  -- The shear is onto, and its kernel is exactly the whole transfer image.
  let f : (T × C) →ₗ[K] T :=
    (LinearMap.fst K T C) - b.comp (A.symm.toLinearMap.comp (LinearMap.snd K T C))
  have hf : Function.Surjective f := by
    intro x
    refine ⟨(x, 0), ?_⟩
    change x - b (A.symm 0) = x
    simp
  have heq : LinearMap.range (blockTransfer b c A) = LinearMap.ker f := by
    ext ⟨x,y⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨u,z⟩, he⟩
      rw [← he]
      change b z - b (A.symm (c u + A z)) = 0
      rw [map_add, map_add, hschur u, A.symm_apply_apply, zero_add, sub_self]
    · intro hx
      change x - b (A.symm y) = 0 at hx
      refine ⟨(0, A.symm y), ?_⟩
      change (b (A.symm y), c 0 + A (A.symm y)) = (x,y)
      rw [map_zero, zero_add, A.apply_symm_apply, sub_eq_zero.mp hx]
  exact (Submodule.quotEquivOfEq _ _ heq).trans (f.quotKerEquivOfSurjective hf)

attribute [local aesop unsafe apply] LinearEquiv.finrank_eq topQuotientEquiv

/- Dimension of the entire quotient used for the defect count. -/
theorem topQuotientFinrank {K T C : Type*} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (b : C →ₗ[K] T) (c : T →ₗ[K] C) (A : C ≃ₗ[K] C)
    (hrow : ∃ w : T, w ≠ 0 ∧ c w = 0)
    (hscalar : ∀ i : ℕ, ∃ r : K, ∀ t : T, b ((A.toLinearMap ^ i) (c t)) = r • t) :
    Module.finrank K ((T × C) ⧸ LinearMap.range (blockTransfer b c A)) = Module.finrank K T := by
  auto_prove

end ProofGraph.KLTransfer
