import OAI.Analysis.VlasovMaxwell.Main
import RVMConeDensity

/-! Cone-density estimates for compact approximations with no common momentum cutoff. -/
noncomputable section
open MeasureTheory Set Metric OAI.RVM

namespace ProofGraph.RVMTails

/-- Compact approximations have global smooth solutions. A common initial envelope and
a common electric majorant on the cone bound their tip densities independently of the
individual support radii. The electric majorant remains an input to this estimate. -/
theorem compact_approximations_cone_bound (d : ℕ → Datum) (hd : ∀ n, Admissible (d n))
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) {a : ℝ → ℝ} (ha : Antitone a)
    (hpos : ∀ r, 0 ≤ a r) (hint : IntegrableOn (fun r : ℝ => r^2 * a r) (Ioi 0))
    (hbase : ∀ n y, y ∈ closedBall x t → ∀ v, (d n).f₀ (y,v) ≤ a ‖v‖) :
    ∃ s : ℕ → Solution, (∀ n, Classical (d n) (s n) ∧ SmoothOnFiniteHorizons (s n)) ∧
      ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
        (∀ n u, u ∈ Icc 0 t → ∀ y ∈ closedBall x (t-u), ‖(s n).E (u,y)‖ ≤ g u) →
        ∀ n, Integrable (fun p : Vec => (s n).f (t,x,p)) ∧
          rho (fun z => (s n).f (t,z)) x ≤ 4 * Real.pi *
            ∫ r in Ioi (0 : ℝ), r^2 * a (max 0 (r - ∫ u in (0 : ℝ)..t, g u)) := by
  choose s hs hsmooth _ using fun n => global_classical_solution (d n) (hd n)
  refine ⟨s,fun n => ⟨hs n, hsmooth n⟩,?_⟩
  intro g hg hcone n
  obtain ⟨hf,hE,hB,hn,_,_,_,heq,hinit,_⟩ := hs n
  apply cone_charge_bound _ ht x hf hE hB (fun u hu _ => heq u hu) ha hpos hint _ hg (hcone n)
  intro y hy v
  exact ⟨hn 0 le_rfl _, (hinit _).trans_le (hbase n y hy v)⟩

end ProofGraph.RVMTails
