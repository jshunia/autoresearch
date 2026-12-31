import ElementaryRH.ThetaGrid.Projection
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

variable {p : ℂ[X]} {z : ℂ}

theorem lower_point (hp : 0 < p.degree) (hz : p.eval z ≠ 0) :
    ∃ v : ℂ, ‖p.eval v‖ < ‖p.eval z‖ := by
  let g := p - C (p.eval z)
  have h : g ≠ 0 := by
    intro e
    exact hp.not_ge ((congrArg degree (sub_eq_zero.mp e)).le.trans degree_C_le)
  let k := g.rootMultiplicity z
  have hk : 0 < k := (rootMultiplicity_pos h).mpr (by simp [IsRoot,g])
  obtain ⟨q,hq,hn⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h z
  have qz : q.eval z ≠ 0 := mt dvd_iff_isRoot.mpr hn
  let w := (-p.eval z / q.eval z) ^ ((k:ℂ)⁻¹)
  have hw : w^k * q.eval z = -p.eval z :=
    (congrArg (· * q.eval z) (Complex.cpow_nat_inv_pow _ hk.ne')).trans (div_mul_cancel₀ _ qz)
  let E (t : ℝ) := p.eval z + w^k * q.eval (z + t*w)
  have he : Continuous E := by unfold E; fun_prop
  have h₀ : ‖E 0‖ < ‖p.eval z‖ := by simpa [E,hw] using hz
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖E t‖ < ‖p.eval z‖ :=
    (he.norm.continuousWithinAt).eventually (gt_mem_nhds h₀)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,hl,hu⟩ := (small.and (lo.and up)).exists
  have l : 0 < t^k := by positivity
  have u := pow_le_one₀ hl.le hu.le (n:=k)
  refine ⟨z+t*w,?_⟩
  have d := congrArg (eval (z+t*w)) hq
  change eval _ (p-C (p.eval z)) = eval _ ((X-C z)^k*q) at d
  rw [eval_sub,eval_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,mul_pow] at d
  have e : p.eval (z+t*w) = ((1-t^k:ℝ):ℂ)*p.eval z + ((t^k:ℝ):ℂ)*E t := by
    unfold E
    push_cast
    linear_combination d
  rw [e]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ 1-t^k),
    Real.norm_of_nonneg l.le]
  linarith [mul_lt_mul_of_pos_left ht l]

theorem has_root (hp : 0 < p.degree) : ∃ z : ℂ, p.IsRoot z := by
  obtain ⟨z,h⟩ := p.exists_forall_norm_le
  refine ⟨z,?_⟩
  by_contra e
  obtain ⟨v,hv⟩ := lower_point hp e
  exact hv.not_ge (h v)

structure Factors {n : ℕ} (p : ℂ[X]) (a : Fin n → ℂ) : Prop where
  nonzero : ∀ i, a i ≠ 0
  expand : ∀ z, p.eval z = p.eval 0 * ∏ i, (1-z/a i)

theorem factors (p : ℂ[X]) (hp : p.eval 0 ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → ℂ), Factors p a := by
  rcases le_or_gt p.degree 0 with h|h
  · refine ⟨0,Fin.elim0,fun i => i.elim0,fun z => ?_⟩
    rw [eq_C_of_degree_le_zero h]
    simp
  obtain ⟨z,hz⟩ := has_root h
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
  have e := hp
  rw [hq,eval_mul,eval_sub,eval_X,eval_C,zero_sub] at e
  have a₀ : z ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul e)
  have b₀ := right_ne_zero_of_mul e
  have small : q.natDegree < p.natDegree := by
    have q₀ : q ≠ 0 := by rintro rfl; simp at b₀
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) q₀,natDegree_X_sub_C]
    omega
  obtain ⟨n,a,hf⟩ := factors q b₀
  refine ⟨n+1,Fin.cons z a,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact a₀
    · exact hf.nonzero _
  intro x
  rw [hq,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,hf.expand x,
    Fin.prod_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero]
  field_simp
  ring
termination_by p.natDegree

end ElementaryRH.Spectral
