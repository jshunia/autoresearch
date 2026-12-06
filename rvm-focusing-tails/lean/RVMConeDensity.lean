import RVMElectricImpulse
import OAI.Analysis.VlasovMaxwell.Regularity.CurvatureBounds

/-! Charge on a backward light cone for the RVM equations without any support hypothesis. -/
noncomputable section
open MeasureTheory Set Metric OAI.RVM

namespace ProofGraph.RVMTails

/-- Any nonnegative radial envelope on the base of the cone with finite third-dimensional
mass bounds the charge at the tip. An integrable function of time bounds the electric
field on each cone slice. Backward characteristics and transport are consequences of the
regularity and equations; the particle distribution may have unbounded support. -/
theorem cone_charge_bound (s : Solution) {t : ℝ} (ht : 0 ≤ t) (x : Vec)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace)
    (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace) (heq : EquationsBefore s t)
    {a : ℝ → ℝ} (ha : Antitone a) (hpos : ∀ r, 0 ≤ a r)
    (hint : IntegrableOn (fun r : ℝ => r^2 * a r) (Ioi 0))
    (hbase : ∀ y ∈ closedBall x t, ∀ v, 0 ≤ s.f (0,y,v) ∧ s.f (0,y,v) ≤ a ‖v‖)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hcone : ∀ u ∈ Icc 0 t, ∀ y ∈ closedBall x (t-u), ‖s.E (u,y)‖ ≤ g u) :
    Integrable (fun p : Vec => s.f (t,x,p)) ∧
      rho (fun z => s.f (t,z)) x ≤ 4 * Real.pi *
        ∫ r in Ioi (0 : ℝ), r^2 * a (max 0 (r - ∫ u in (0 : ℝ)..t, g u)) := by
  choose X V hXt hVt hXd hVd hLip using fun p : Vec =>
    exists_characteristic_on_slab (E := s.E) (B := s.B) ht (right_mem_Icc.mpr ht) hE hB x p
  have hcX p : ContinuousOn (X p) (Icc 0 t) :=
    fun u hu => (hXd p u hu).continuousWithinAt
  have hcV p : ContinuousOn (V p) (Icc 0 t) :=
    fun u hu => (hVd p u hu).continuousWithinAt
  have interior {u : ℝ} (hu : u ∈ Ioo 0 t) : Icc 0 t ∈ nhds u := Icc_mem_nhds hu.1 hu.2
  have cone p u (hu : u ∈ Icc 0 t) : X p u ∈ closedBall x (t-u) := by
    have h := (hLip p).dist_le_mul u hu t (right_mem_Icc.mpr ht)
    simpa [mem_closedBall, hXt, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)] using h
  let d : Datum := ⟨fun z => s.f (0,z), fun y => s.E (0,y), fun y => s.B (0,y)⟩
  have hm : Continuous (fun p : Vec => s.f (t,x,p)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun _ => ht)
  have hEc p : ContinuousOn (fun u => s.E (u, X p u)) (Icc 0 t) :=
    hE.continuousOn.comp (continuousOn_id.prodMk (hcX p)) (fun _ hu => hu.1)
  apply charge_bound_of_lorentz_paths s d ht x X V ha hpos hint hm.aestronglyMeasurable
  · intro p
    exact hbase _ (by simpa using cone p 0 (left_mem_Icc.mpr ht)) _
  · intro p
    have h := transport_on_characteristic_before hf heq ht le_rfl (hcX p) (hcV p)
      (fun u hu => (hXd p u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (interior hu))
      (fun u hu => (hVd p u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (interior hu))
    simpa [d, hXt, hVt] using h
  · exact hVt
  · exact hcV
  · exact hEc
  · exact fun p u hu => (hVd p u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (interior hu)
  · intro p
    exact intervalIntegral.integral_mono_on ht ((hEc p).norm.intervalIntegrable_of_Icc ht) hg
      (fun u hu => hcone u hu _ (cone p u hu))

end ProofGraph.RVMTails
