import RVMNativeObstruction
import RVMGaussDatum
import OAI.Analysis.VlasovMaxwell.Main

/-! The Gaussian-unit datum and its Gauss-compatible compact truncations. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff Topology

namespace ProofGraph.RVMTails

def initialDatum : Kinetic.Datum where
  f := focusingDatum
  E := (gaussianFactor * chargeFactor) • unitChargeField
  B := 0

theorem initialDatum_finiteEnergy : Kinetic.FiniteEnergy initialDatum :=
  ⟨focusingDatum_finite_kinetic_energy,unitChargeField_memLp.const_smul _,MemLp.zero⟩

theorem initialDatum_constraints : Kinetic.Constraints initialDatum := by
  refine ⟨focusingDatum_nonneg,fun x => (focusingDatum_charge x).1,fun x => ⟨?_,?_⟩⟩
  · change divergence (fun y => (gaussianFactor*chargeFactor) • unitChargeField y) x =
      gaussianFactor * rho focusingDatum x
    rw [divergence_real_const_smul (unitChargeField_contDiff.differentiable (by simp) x),
      unitChargeField_gauss,(focusingDatum_charge x).2,mul_assoc]
  · exact divergence_const_rvm 0 x

/-- The datum and the global obstruction are explicit. To refute the frozen
local-to-global statement it suffices to establish short-time solvability for this datum. -/
theorem not_rvmGlobal_of_local_focusing
    (hlocal : ∃ T s, 0 < T ∧ Kinetic.FiniteEnergyClassical (Ico 0 T) initialDatum s) :
    ¬ Kinetic.RVMGlobal := fun h => no_global_for_focusingDatum initialDatum rfl
      (h initialDatum initialDatum_finiteEnergy initialDatum_constraints hlocal)

theorem initialDatum_no_global :
    ¬ ∃ s, Kinetic.FiniteEnergyClassical (Ici 0) initialDatum s :=
  no_global_for_focusingDatum initialDatum rfl

def packetTruncation (N : ℕ) (z : Phase) : ℝ := ∑ k ∈ Finset.range N, correctedPacket k z
def truncatedChargeFactor (N : ℕ) : ℝ := 864 * ∑ k ∈ Finset.range N, packetWidth k^2

theorem packetTruncation_charge (N : ℕ) (x : Vec) :
    rho (packetTruncation N) x = truncatedChargeFactor N * chargeWindow x := by
  unfold rho packetTruncation truncatedChargeFactor
  rw [integral_finsetSum _ (fun k _ => correctedSlice_integrable k x)]
  simp_rw [show ∀ k, (∫ v, correctedPacket k (x,v)) = _ from fun k => correctedPacket_charge k x]
  rw [← Finset.sum_mul, Finset.mul_sum]

theorem packetTruncation_stabilizes (R : ℝ) :
    ∃ N, ∀ n ≥ N, ∀ z : Phase, ‖z.2‖ ≤ R → packetTruncation n z = focusingDatum z := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (backgroundScale_tendsto.eventually_ge_atTop R)
  exact ⟨N,fun n hn z hz => (tsum_eq_sum fun k (hk : k ∉ Finset.range n) =>
    correctedPacket_inner_zero k z (hz.trans (hN _ (hn.trans (by simpa using hk))))).symm⟩

theorem packetTruncation_kinetic_le (N : ℕ) :
    (∫ z : Phase, q z.2 * packetTruncation N z) ≤ ∫ z : Phase, q z.2 * focusingDatum z := by
  have hi : Integrable (fun z : Phase => ∑ k ∈ Finset.range N, q z.2 * correctedPacket k z) :=
    integrable_finsetSum _ (fun k _ => corrected_energy_integrable k)
  simp_rw [← Finset.mul_sum] at hi
  apply integral_mono hi focusingDatum_finite_kinetic_energy
  exact fun z => mul_le_mul_of_nonneg_left ((correctedPacket_summable z).sum_le_tsum _
    (fun k _ => correctedPacket_nonneg k z)) (q_pos z.2).le

theorem truncatedChargeFactor_tendsto : Tendsto truncatedChargeFactor atTop (𝓝 chargeFactor) :=
  tendsto_const_nhds.mul width_sq_summable.hasSum.tendsto_sum_nat

theorem scaledField_boundedSmooth (c : ℝ) : BoundedSmooth (c • unitChargeField) := by
  refine ⟨unitChargeField_contDiff.const_smul c,fun n => ?_⟩
  obtain ⟨C,hC⟩ := unitChargeField_boundedSmooth.2 n
  refine ⟨‖c‖ * C,fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (unitChargeField_contDiff.of_le (by simp)).contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

def normalizedTruncation (N : ℕ) : Datum where
  f₀ := fun z => gaussianFactor * packetTruncation N z
  E₀ := (gaussianFactor * truncatedChargeFactor N) • unitChargeField
  B₀ := 0

theorem normalizedTruncation_admissible (N : ℕ) : Admissible (normalizedTruncation N) := by
  have h₀ : BoundedSmooth (0 : Vec → Vec) := by simpa using scaledField_boundedSmooth 0
  have hc : HasCompactSupport (packetTruncation N) := by
    rw [show packetTruncation N = ∑ k ∈ Finset.range N, correctedPacket k by
      funext z; simp [packetTruncation,Finset.sum_apply]]
    exact HasCompactSupport.finset_sum (s := Finset.range N) (f := correctedPacket) (fun k _ => correctedPacket_compact k)
  refine ⟨contDiff_const.mul (ContDiff.sum fun k _ => correctedPacket_contDiff k),
    hc.mul_left,
    (fun z => mul_nonneg (by unfold gaussianFactor; positivity) (Finset.sum_nonneg fun k _ => correctedPacket_nonneg k z)),
    scaledField_boundedSmooth _,h₀, unitChargeField_memLp.const_smul _,
    MemLp.zero,fun x => ?_,divergence_const_rvm 0⟩
  change divergence (fun y => (gaussianFactor*truncatedChargeFactor N) • unitChargeField y) x =
    ∫ v : Vec, gaussianFactor * packetTruncation N (x,v)
  rw [divergence_real_const_smul (unitChargeField_contDiff.differentiable (by simp) x),unitChargeField_gauss,
    integral_const_mul]
  change _ = gaussianFactor * rho (packetTruncation N) x
  rw [packetTruncation_charge,mul_assoc]

/-- Every finite truncation actually has a smooth global solution in OpenAI's
normalization, including the corrected field at that truncation. -/
theorem compact_focusing_solutions :
    ∃ s : ℕ → Solution, ∀ N, Classical (normalizedTruncation N) (s N) ∧ SmoothOnFiniteHorizons (s N) := by
  choose s h using fun N => global_classical_solution (normalizedTruncation N) (normalizedTruncation_admissible N)
  exact ⟨s,fun N => ⟨(h N).1,(h N).2.1⟩⟩

end ProofGraph.RVMTails
