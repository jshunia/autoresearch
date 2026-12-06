import ProofAtlasKinetic
import RVMDatumEnergy

/-! Connect the focusing obstruction to the frozen ProofAtlas equations in Gaussian units. -/
noncomputable section
open Set MeasureTheory OAI.RVM
open scoped ContDiff

namespace ProofGraph.RVMTails

def gaussianFactor : ℝ := 4 * Real.pi

/-- OpenAI absorbs the Gaussian source factor in the particle density. Both
systems have the same momentum and electromagnetic field variables. -/
def normalizedFlow (s : Kinetic.RVMFlow) : Solution where
  f := fun z => gaussianFactor * s.f z.1 z.2
  E := Function.uncurry s.E
  B := Function.uncurry s.B

theorem partial_const_mul (c : ℝ) (g : Vec → ℝ) (i : Fin 3) (x : Vec) :
    spatialPartial (fun y => c * g y) x i = c * Kinetic.dx g i x := by
  change fderiv ℝ (c • g) x (basis i) = _
  rw [fderiv_const_smul_field]; rfl

theorem normalizedFlow_equations {d : Kinetic.Datum} {s : Kinetic.RVMFlow}
    (hs : Kinetic.FiniteEnergyClassical (Ici 0) d s) :
    EquationsBefore (normalizedFlow s) 1 := by
  intro t ht _
  obtain ⟨_,⟨_,_,gauss⟩,pde⟩ := hs.2.2.2.2.2.2 t ht
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x v
    have h := (pde x).2.2 v
    change derivWithin (fun u => gaussianFactor * s.f u (x,v)) _ t + _ + _ = _
    rw [derivWithin_const_mul_field]
    simp only [normalizedFlow,partial_const_mul,Function.uncurry_apply_pair]
    change gaussianFactor * Kinetic.dt _ t +
      (∑ i, Kinetic.velocity v i * (gaussianFactor * Kinetic.dx _ i x)) +
      (∑ i, (s.E t x + Kinetic.cross (Kinetic.velocity v) (s.B t x)) i *
        (gaussianFactor * Kinetic.dx _ i v)) = 0
    simp_rw [mul_left_comm _ gaussianFactor, ← Finset.mul_sum]
    linear_combination gaussianFactor * h
  · intro x
    have h := (pde x).1
    have hc : current (fun z => (normalizedFlow s).f (t,z)) x = Kinetic.current (s.f t) x := by
      unfold current Kinetic.current
      change (∫ v : Vec, (gaussianFactor * s.f t (x,v)) • velocity v) = _
      simp_rw [mul_smul]; rw [integral_smul,← mul_smul]; rfl
    rw [hc]
    change Kinetic.dt (fun τ => s.E τ x) t - Kinetic.curl (s.B t) x = _
    rw [h]; abel
  · intro x
    change Kinetic.dt (fun τ => s.B τ x) t + Kinetic.curl (s.E t) x = 0
    rw [(pde x).2.1,neg_add_cancel]
  · intro x
    change Kinetic.div (s.E t) x = ∫ v : Vec, gaussianFactor * s.f t (x,v)
    rw [integral_const_mul]; exact (gauss x).1
  · exact fun x => (gauss x).2

/-- For the actual corrected distribution the global exclusion is unconditional
in the initial electromagnetic fields. -/
theorem no_global_for_focusingDatum (d : Kinetic.Datum) (hd : d.f = focusingDatum) :
    ¬ ∃ s, Kinetic.FiniteEnergyClassical (Ici 0) d s := by
  rintro ⟨s,hs⟩
  have hparticle : ContDiffOn ℝ 1 (normalizedFlow s).f particleHalfSpace :=
    contDiffOn_const.mul (hs.1.mono (fun z hz => ⟨hz, trivial⟩))
  have hE : ContDiffOn ℝ 1 (normalizedFlow s).E fieldHalfSpace := hs.2.1.mono fun z hz => ⟨hz,trivial⟩
  have hB : ContDiffOn ℝ 1 (normalizedFlow s).B fieldHalfSpace := hs.2.2.1.mono fun z hz => ⟨hz,trivial⟩
  have hfocus := manuscript_plateaus_force_nonintegrable (normalizedFlow s) hparticle hE hB
    (normalizedFlow_equations hs) (fun k y v hl hu hy => ?_)
  · have hI := ((hs.2.2.2.2.2.2 1 (by norm_num : (0:ℝ) ≤ 1)).2.1.2.1 0).const_mul gaussianFactor
    exact hfocus hI
  · change 1/packetScale k^3 ≤ gaussianFactor * s.f 0 (y,v)
    rw [hs.2.2.2.1,hd]
    exact (focusingDatum_plateau k y v hl hu hy).trans
      (le_mul_of_one_le_left (focusingDatum_nonneg _) (by unfold gaussianFactor; linarith [Real.pi_gt_three]))

end ProofGraph.RVMTails
