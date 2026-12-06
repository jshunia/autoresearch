import OAI.Analysis.VlasovMaxwell.Flow.ExtendedLorentz
import RVMTailEnvelope

/-! Electric impulse controls the magnitude of momentum along a Lorentz characteristic.
The estimate also holds at a particle crossing zero momentum. -/
noncomputable section
open MeasureTheory Set OAI.RVM
open scoped RealInnerProductSpace

namespace ProofGraph.RVMTails

private theorem inner_magnetic_force (v B : Vec) : ⟪v, cross (velocity v) B⟫ = 0 := by
  have h : q v • velocity v = v := by
    rw [velocity, smul_smul, mul_inv_cancel₀ (q_pos v).ne', one_smul]
  rw [← dot_eq_inner, ← h, dot_smul_left, h, dot_cross_self_left, mul_zero]

/-- The magnetic field contributes no increase in the scalar momentum magnitude. -/
theorem momentum_norm_sub_le_electric_impulse {V E B : ℝ → Vec} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn V (Icc 0 t)) (hE : ContinuousOn E (Icc 0 t))
    (hV : ∀ s ∈ Ioo 0 t, HasDerivAt V (E s + cross (velocity (V s)) (B s)) s) :
    ‖V t‖ - ‖V 0‖ ≤ ∫ s in (0 : ℝ)..t, ‖E s‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let F := fun s => Real.sqrt (ε ^ 2 + ‖V s‖ ^ 2)
  let G := fun s => ⟪V s, E s⟫ / F s
  have hF (s : ℝ) : 0 < F s := Real.sqrt_pos.2 (by positivity)
  have hnorm (s : ℝ) : ‖V s‖ ≤ F s :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by nlinarith [sq_nonneg ε])
  have hFc : ContinuousOn F (Icc 0 t) := (continuousOn_const.add (hc.norm.pow 2)).sqrt
  have hGc : ContinuousOn G (Icc 0 t) := (hc.inner hE).div hFc (fun s _ => (hF s).ne')
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F (G s) s := by
    have h := (((hV s hs).norm_sq).const_add (ε^2)).sqrt
      (ne_of_gt (by positivity : 0 < ε ^ 2 + ‖V s‖ ^ 2))
    convert h using 1
    simp only [G, F, inner_add_right, inner_magnetic_force, add_zero]
    ring
  have hle (s : ℝ) : G s ≤ ‖E s‖ := by
    apply (div_le_iff₀ (hF s)).2
    calc ⟪V s, E s⟫ ≤ ‖V s‖ * ‖E s‖ := real_inner_le_norm _ _
         _ ≤ ‖E s‖ * F s := by nlinarith [mul_le_mul_of_nonneg_right (hnorm s) (norm_nonneg (E s))]
  have hi : IntervalIntegrable G volume 0 t := hGc.intervalIntegrable_of_Icc ht
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hFc hd hi
  have hbound := intervalIntegral.integral_mono_on ht hi (hE.norm.intervalIntegrable_of_Icc ht)
    (fun s _ => hle s)
  have hzero : F 0 ≤ ‖V 0‖ + ε := Real.sqrt_le_iff.2
    ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg (V 0)) hε.le]⟩
  linarith [hnorm t]

/-- Density estimate when each occupied terminal momentum is traced along a Lorentz
path with a common upper bound on its electric impulse. The transport identity and
the existence of the backward paths are explicit hypotheses. -/
theorem charge_bound_of_lorentz_paths (s : Solution) (d : Datum) {t J : ℝ} (ht : 0 ≤ t)
    (x : Vec) (X V : Vec → ℝ → Vec) {a : ℝ → ℝ} (ha : Antitone a)
    (hpos : ∀ r, 0 ≤ a r) (hint : IntegrableOn (fun r : ℝ => r^2 * a r) (Ioi 0))
    (hm : AEStronglyMeasurable (fun p : Vec => s.f (t,x,p)) volume)
    (hdata : ∀ p, 0 ≤ d.f₀ (X p 0, V p 0) ∧ d.f₀ (X p 0, V p 0) ≤ a ‖V p 0‖)
    (htransport : ∀ p, s.f (t,x,p) = d.f₀ (X p 0, V p 0))
    (hend : ∀ p, V p t = p)
    (hc : ∀ p, ContinuousOn (V p) (Icc 0 t))
    (hE : ∀ p, ContinuousOn (fun u => s.E (u, X p u)) (Icc 0 t))
    (hV : ∀ p u, u ∈ Ioo 0 t → HasDerivAt (V p)
      (s.E (u, X p u) + cross (velocity (V p u)) (s.B (u, X p u))) u)
    (hJ : ∀ p, (∫ u in (0 : ℝ)..t, ‖s.E (u, X p u)‖) ≤ J) :
    Integrable (fun p : Vec => s.f (t,x,p)) ∧
      rho (fun z => s.f (t,z)) x ≤
        4 * Real.pi * ∫ r in Ioi (0 : ℝ), r^2 * a (max 0 (r - J)) := by
  apply charge_bound_of_backward_transport s d t x (fun p => X p 0) (fun p => V p 0) J
    ha hpos hint hm (fun p => (hdata p).1) (fun p => (hdata p).2) htransport
  intro p
  have h := (momentum_norm_sub_le_electric_impulse ht (hc p) (hE p) (hV p)).trans (hJ p)
  rw [hend] at h
  linarith

end ProofGraph.RVMTails
