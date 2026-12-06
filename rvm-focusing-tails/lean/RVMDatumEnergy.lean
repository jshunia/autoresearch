import RVMCorrectedPackets

/-! The corrected infinite sum has finite kinetic energy and an exactly prescribed smooth charge. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff Topology ENNReal

namespace ProofGraph.RVMTails

/-- Tonelli for summable masses of nonnegative packets. In particular the real
Bochner integral used for the charge is an integral of an integrable function. -/
theorem integrable_packet_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} (hm : ∀ k, Integrable (F k) μ)
    (hn : ∀ k x, 0 ≤ F k x) (hs : ∀ x, Summable (fun k => F k x))
    (hMass : Summable (fun k => ∫ x, F k x ∂μ)) :
    Integrable (fun x => ∑' k, F k x) μ ∧
    (∫ x, ∑' k, F k x ∂μ) = ∑' k, ∫ x, F k x ∂μ := by
  have hnn k := ae_of_all μ (hn k)
  have hsum x := ENNReal.ofReal_tsum_of_nonneg (fun k => hn k x) (hs x)
  refine ⟨⟨AEStronglyMeasurable.tsum (fun k => (hm k).1), ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun x => tsum_nonneg (fun k => hn k x))]
    simp only [hsum]
    rw [lintegral_tsum (fun k => ((hm k).1.aemeasurable.ennreal_ofReal))]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hm _) (hnn _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hn k)) hMass]
    exact ENNReal.ofReal_lt_top
  · apply (integral_tsum_of_summable_integral_norm hm _).symm
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _ _)] using hMass

theorem width_sq_summable : Summable (fun k => packetWidth k ^ 2) := by
  have hs := (summable_geometric_of_lt_one (r:=(1/16:ℝ)^2) (by norm_num) (by norm_num))
  simpa only [packetWidth, ← pow_mul, Nat.mul_comm 2] using (summable_nat_add_iff 1).2 hs

def chargeFactor : ℝ := 864 * ∑' k, packetWidth k ^ 2

theorem focusingDatum_charge (x : Vec) :
    Integrable (fun v => focusingDatum (x,v)) ∧ rho focusingDatum x = chargeFactor * chargeWindow x := by
  have he k : (∫ v, correctedPacket k (x,v)) = (864 * packetWidth k^2) * chargeWindow x :=
    correctedPacket_charge k x
  have hs : Summable (fun k => ∫ v, correctedPacket k (x,v)) := by
    simp only [he]
    exact (width_sq_summable.mul_left 864).mul_right _
  obtain ⟨hi,hv⟩ := integrable_packet_sum (fun k => correctedSlice_integrable k x)
    (fun k v => correctedPacket_nonneg k (x,v)) (fun v => correctedPacket_summable (x,v)) hs
  refine ⟨hi,?_⟩
  simpa only [rho,focusingDatum,he,tsum_mul_right,tsum_mul_left,chargeFactor] using hv

theorem missingCharge_compact (k : ℕ) : HasCompactSupport (missingCharge k) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Vec) 2)
  exact fun x hx => missingCharge_zero (chargeWindow_zero (.inr ((not_le.mp (by simpa using hx : ¬ ‖x‖≤2)).le)))

theorem background_energy_bound (k : ℕ) :
    (∫ z : Phase, q z.2 * (missingCharge k z.1 * backgroundProfile k z.2)) ≤
      (3 * 864 * (∫ x, chargeWindow x)) * (backgroundScale k * packetWidth k ^ 2) := by
  let R := backgroundScale k
  have hp : 1 ≤ R := backgroundScale_one_le k
  have hρ := (missingCharge_contDiff k).continuous.integrable_of_hasCompactSupport
    (μ := volume) (missingCharge_compact k)
  have hg := (backgroundProfile_contDiff k).continuous.integrable_of_hasCompactSupport
    (μ := volume) (backgroundProfile_compact k)
  have hqg : Integrable (fun v => q v * backgroundProfile k v) :=
    ((contDiff_q (k:=1)).continuous.mul (backgroundProfile_contDiff k).continuous).integrable_of_hasCompactSupport
      (backgroundProfile_compact k).mul_left
  have hg_bound : (∫ v, q v * backgroundProfile k v) ≤ 3*R := by
    calc
      _ ≤ ∫ v, (3*R) * backgroundProfile k v := by
        apply integral_mono hqg (hg.const_mul _)
        intro v
        by_cases hv : backgroundProfile k v = 0
        · simp [hv]
        · apply mul_le_mul_of_nonneg_right _ (backgroundProfile_nonneg k v)
          linarith [(backgroundProfile_support hv).2, q_le_one_add_norm v]
      _ = _ := by rw [integral_const_mul, backgroundProfile_mass, mul_one]
  have hρ_bound : (∫ x, missingCharge k x) ≤ (864*packetWidth k^2) * ∫ x, chargeWindow x := by
    rw [← integral_const_mul]
    exact integral_mono hρ ((chargeWindow_contDiff.continuous.integrable_of_hasCompactSupport
      chargeWindow_compact).const_mul _) (fun x => (missingCharge_bounds k x).2)
  change (∫ z : Phase, _ ∂volume.prod volume) ≤ _
  simp_rw [show ∀ z : Phase, q z.2 * (missingCharge k z.1 * backgroundProfile k z.2) =
      missingCharge k z.1 * (q z.2 * backgroundProfile k z.2) by intro z; ring]
  rw [integral_prod_mul (missingCharge k) (fun v => q v * backgroundProfile k v)]
  apply le_trans (mul_le_mul hρ_bound hg_bound
    (integral_nonneg fun v => mul_nonneg (q_pos v).le (backgroundProfile_nonneg k v))
    (mul_nonneg (by positivity) (integral_nonneg fun x => (chargeWindow_bounds x).1)))
  apply le_of_eq; dsimp [R]; ring

theorem correctedPacket_compact (k : ℕ) : HasCompactSupport (correctedPacket k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:Vec) 2).prod (isCompact_closedBall (0:Vec) (2*packetScale k)))
  intro z hz
  have hR : backgroundScale k ≤ packetScale k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  constructor
  · by_contra h
    exact hz (correctedPacket_spatial_zero (.inr (by simpa using (show 2 < ‖z.1‖ by simpa using h).le)))
  · by_contra h
    have hv : 2*packetScale k < ‖z.2‖ := by simpa using h
    have h₁ : primaryPacket k z = 0 := not_ne_iff.mp (fun hn => (primaryPacket_support hn).2.1.not_gt hv)
    have h₂ : backgroundProfile k z.2 = 0 := by
      by_contra hn
      linarith [(backgroundProfile_support hn).2]
    exact hz (by simp [correctedPacket,h₁,h₂])

theorem corrected_energy_integrable (k : ℕ) : Integrable (fun z : Phase => q z.2 * correctedPacket k z) := by
  exact (((contDiff_q (k:=1)).continuous.comp continuous_snd).mul (correctedPacket_contDiff k).continuous
    ).integrable_of_hasCompactSupport (correctedPacket_compact k).mul_left

theorem focusingDatum_finite_kinetic_energy : Integrable (fun z : Phase => q z.2 * focusingDatum z) := by
  let A := 3 * 64 * (Real.pi*4/3)^2
  let B := 3 * 864 * ∫ x, chargeWindow x
  have hgeom {a : ℝ} (ha : 0 ≤ a) (h : a < 1) : Summable (fun k : ℕ => a^(k+1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one ha h)
  have hp k : packetScale k * packetWidth k^3 = (1/4 : ℝ)^(k+1) := by
    rw [packetScale,packetWidth,pow_right_comm _ (k+1) 3,← mul_pow]; norm_num
  have hR k : backgroundScale k * packetWidth k^2 = (1/2 : ℝ)^(k+1) := by
    rw [backgroundScale,packetWidth,pow_right_comm _ (k+1) 2,← mul_pow]; norm_num
  have hb (k) : (∫ z : Phase, q z.2 * correctedPacket k z) ≤ A*(1/4)^(k+1) + B*(1/2)^(k+1) := by
    have hi₁ : Integrable (fun z : Phase => q z.2 * primaryPacket k z) :=
      (((contDiff_q (k:=1)).continuous.comp continuous_snd).mul (primaryPacket_contDiff k).continuous
        ).integrable_of_hasCompactSupport (primaryPacket_compact k).mul_left
    have hi₂ := (corrected_energy_integrable k).sub hi₁
    change Integrable (fun z : Phase => q z.2 * correctedPacket k z - q z.2 * primaryPacket k z) at hi₂
    simp only [correctedPacket,mul_add,add_sub_cancel_left] at hi₂
    simp only [correctedPacket,mul_add, integral_add hi₁ hi₂]
    simpa only [← hp,← hR,A,B] using (add_le_add (primary_energy_bound k) (background_energy_bound k))
  have hsum := ((hgeom (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left A).add
    ((hgeom (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left B)
  have hn k (z : Phase) := mul_nonneg (q_pos z.2).le (correctedPacket_nonneg k z)
  have hm := hsum.of_nonneg_of_le (fun k => integral_nonneg (hn k)) hb
  obtain ⟨hi,_⟩ := integrable_packet_sum corrected_energy_integrable hn
    (fun z => (correctedPacket_summable z).mul_left _) hm
  simpa only [focusingDatum,tsum_mul_left] using hi

end ProofGraph.RVMTails
