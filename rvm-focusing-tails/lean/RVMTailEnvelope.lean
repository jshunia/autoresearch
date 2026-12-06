import OAI.Analysis.VlasovMaxwell.Model

/-! The integrable-envelope side of the focusing threshold for the OpenAI RVM model.
A radial envelope is extended constantly to negative radii when needed. -/
noncomputable section

open MeasureTheory Set Metric OAI.RVM
open scoped ENNReal

namespace ProofGraph.RVMTails

/-- The radial integrability test in three momentum dimensions. -/
theorem integrable_radial_iff (a : ℝ → ℝ) :
    Integrable (fun p : Vec => a ‖p‖) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 * a r) (Ioi 0) := by
  simpa [smul_eq_mul] using
    (integrable_fun_norm_addHaar (volume : Measure Vec) (f := a))

/-- A finite inward shift of the radius preserves integrability for decreasing envelopes.
Inside the ball of radius 2J use a(0), and outside use the original envelope at p/2. -/
theorem shifted_envelope_integrable {a : ℝ → ℝ} (ha : Antitone a)
    (hpos : ∀ r, 0 ≤ a r) (hint : Integrable (fun p : Vec => a ‖p‖)) (J : ℝ) :
    Integrable (fun p : Vec => a (max 0 (‖p‖ - J))) := by
  let D := closedBall (0 : Vec) (2 * J)
  let major := fun p : Vec => D.indicator (fun _ => a 0) p + a ‖(1 / 2 : ℝ) • p‖
  have hi : Integrable major := by
    apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top.ne))
    · exact hint.comp_smul (R := (1 / 2 : ℝ)) (by norm_num)
  apply hi.mono' ((ha.measurable.comp (by fun_prop)).aestronglyMeasurable)
  filter_upwards with p
  change ‖a (max 0 (‖p‖ - J))‖ ≤ major p
  rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
  by_cases hp : p ∈ D
  · simpa [major, hp] using
      (ha (le_max_left 0 (‖p‖ - J))).trans (le_add_of_nonneg_right (hpos ‖(1/2 : ℝ) • p‖))
  · have hn : 2 * J < ‖p‖ := by simpa [D, mem_closedBall, dist_zero_right] using hp
    have hhalf : ‖(1/2 : ℝ) • p‖ ≤ max 0 (‖p‖ - J) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
      exact (by linarith : 1 / 2 * ‖p‖ ≤ ‖p‖ - J).trans (le_max_right _ _)
    simpa [major, hp] using ha hhalf

/-- Charge at a tip of a family of backward characteristics. The inputs X and P
give their initial positions and momenta; J bounds the increase in momentum norm.
The conclusion includes integrability, since Lean totalizes the Bochner integral. -/
theorem charge_bound_of_backward_transport (s : Solution) (d : Datum)
    (t : ℝ) (x : Vec) (X P : Vec → Vec) (J : ℝ) {a : ℝ → ℝ}
    (ha : Antitone a) (hpos : ∀ r, 0 ≤ a r)
    (hint : IntegrableOn (fun r : ℝ => r ^ 2 * a r) (Ioi 0))
    (hm : AEStronglyMeasurable (fun p : Vec => s.f (t, x, p)) volume)
    (hn : ∀ p, 0 ≤ d.f₀ (X p, P p))
    (henv : ∀ p, d.f₀ (X p, P p) ≤ a ‖P p‖)
    (htransport : ∀ p, s.f (t, x, p) = d.f₀ (X p, P p))
    (himpulse : ∀ p, ‖p‖ - J ≤ ‖P p‖) :
    Integrable (fun p : Vec => s.f (t, x, p)) ∧
      rho (fun z => s.f (t, z)) x ≤
        4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * a (max 0 (r - J)) := by
  have hmajor := shifted_envelope_integrable ha hpos ((integrable_radial_iff a).2 hint) J
  have bound (p : Vec) : s.f (t, x, p) ≤ a (max 0 (‖p‖ - J)) := by
    rw [htransport]
    exact (henv p).trans (ha (max_le (norm_nonneg _) (himpulse p)))
  have hi : Integrable (fun p : Vec => s.f (t, x, p)) := by
    refine hmajor.mono' hm (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (htransport p ▸ hn p)]
    exact bound p
  refine ⟨hi, (integral_mono hi hmajor bound).trans_eq ?_⟩
  rw [integral_fun_norm_addHaar (volume : Measure Vec)
    (fun r => a (max 0 (r - J)))]
  simp [Measure.real,
    smul_eq_mul, nsmul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

end ProofGraph.RVMTails
