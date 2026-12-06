import RVMLocalMomentTails

/-! Passing the charge and current through a pointwise limit of the compact
solutions. The common support assumption of the compact local theory fails
for this sequence even on its initial slice. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff Topology

namespace ProofGraph.RVMTails

theorem truncations_have_no_common_momentum_bound (P : ℝ) :
    ∃ N x v, P < ‖v‖ ∧ 0 < (normalizedTruncation N).f₀ (x,v) ∧ 0 < focusingDatum (x,v) := by
  obtain ⟨k,hk⟩ := (packetScale_tendsto.eventually_ge_atTop (max 1 P)).exists
  let v := (3*packetScale k/2) • basis 0
  have hP : 0 < packetScale k := zero_lt_one.trans_le (packetScale_one_le k)
  have hn : ‖v‖ = 3*packetScale k/2 := norm_radius_axis (by positivity)
  let x := -(velocity v)
  have ha : primaryPacket k (x,v) = 1 / packetScale k^3 :=
    primaryPacket_plateau k x v (by rw [hn]; linarith) (by rw [hn]; linarith)
      (by simpa [x] using (packetWidth_pos k).le)
  have hc : 0 < correctedPacket k (x,v) := by
    rw [correctedPacket,ha]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (missingCharge_bounds k x).1 (backgroundProfile_nonneg k v))
  have hf := (correctedPacket_summable (x,v)).le_tsum k (fun i _ => correctedPacket_nonneg i _)
  have ht : 0 < packetTruncation (k+1) (x,v) := hc.trans_le
    (Finset.single_le_sum (fun i (_ : i ∈ Finset.range (k+1)) => correctedPacket_nonneg i (x,v)) (by simp))
  exact ⟨k+1,x,v,by rw [hn]; linarith [le_max_right (1:ℝ) P],mul_pos (by unfold gaussianFactor; positivity) ht,hc.trans_le hf⟩

theorem focusingDatum_not_compact : ¬ HasCompactSupport focusingDatum := by
  intro h
  obtain ⟨R,hR⟩ := (h.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨_,x,v,hv,_,hf⟩ := truncations_have_no_common_momentum_bound R
  exact hv.not_ge (hR v ⟨(x,v),subset_tsupport _ (by exact hf.ne'),rfl⟩)

/-- Finite beam mass, including after transport, supplies an integrable
dominating function at each spacetime receiver. -/
theorem local_majorant_series (t : ℝ) (x : Vec) :
    (∀ p, Summable (fun k => localPacketMajorant k t x p)) ∧
    Integrable (fun p => ∑' k, localPacketMajorant k t x p) := by
  have hgeo := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one
    (r:=(1/1024:ℝ)^3) (by norm_num) (by norm_num))
  have hp : Summable (fun k => 1 / packetScale k^3) := by
    simpa only [packetScale,one_div,inv_pow, pow_right_comm (1024:ℝ) 3] using hgeo
  have hpoint (p : Vec) : Summable (fun k => localPacketMajorant k t x p) := by
    apply (hp.add (width_sq_summable.mul_left 864)).of_nonneg_of_le
      (fun k => localPacketMajorant_nonneg k t x p)
    intro k
    apply add_le_add
    · exact Set.indicator_le_self' (fun _ _ => by positivity [packetScale_one_le k]) p
    · have hr : 1 ≤ backgroundScale k^3 := one_le_pow₀ (backgroundScale_one_le k)
      apply le_trans _ (div_le_self (by positivity : 0≤864*packetWidth k^2) hr)
      by_cases hz : p ∈ closedBall (0:Vec) (3*backgroundScale k)
      · simp [Set.indicator_of_mem,hz]
      · simp [Set.indicator_of_notMem,hz]; positivity [backgroundScale_one_le k]
  refine ⟨hpoint, (integrable_packet_sum (fun k => localPacketMajorant_integrable k t x)
    (fun k p => localPacketMajorant_nonneg k t x p) hpoint ?_).1⟩
  exact (width_sq_summable.mul_left capMassConstant).of_nonneg_of_le
    (fun k => integral_nonneg (localPacketMajorant_nonneg k t x)) (fun k => localPacketMajorant_mass k t x)

/-- Compact solutions with a common short-time force bound converge in both
Maxwell sources at a receiver whenever their particle profiles converge there.
The subsequence and its limit may be chosen by a separate compactness proof. -/
theorem compact_moments_of_pointwise {N : ℕ → ℕ} {s : ℕ → Solution}
    (hs : ∀ n, Classical (normalizedTruncation (N n)) (s n))
    {t M : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hM : 0 ≤ M) (hMt : M*t ≤ 1)
    (hforce : ∀ n u, u ∈ Icc 0 t → ∀ y : Vec, ‖(s n).E (u,y)‖ + ‖(s n).B (u,y)‖ ≤ M)
    (x : Vec) {f : Vec → ℝ} (hf : ∀ p, Tendsto (fun n => (s n).f (t,x,p)) atTop (𝓝 (f p))) :
    Integrable f ∧ Tendsto (fun n => ∫ p : Vec, (s n).f (t,x,p)) atTop (𝓝 (∫ p, f p)) ∧
      Tendsto (fun n => ∫ p : Vec, (s n).f (t,x,p) • velocity p) atTop (𝓝 (∫ p, f p • velocity p)) := by
  let g := fun p : Vec => gaussianFactor * ∑' k, localPacketMajorant k t x p
  obtain ⟨hseries,hi⟩ := local_majorant_series t x
  have hg : Integrable g := hi.const_mul gaussianFactor
  have hb n p : ‖(s n).f (t,x,p)‖ ≤ g p := by
    rw [Real.norm_of_nonneg ((hs n).2.2.2.1 t ht (x,p))]
    apply (compact_density_majorant (hs n) ht ht' hM hMt (hforce n) x p).trans
    exact mul_le_mul_of_nonneg_left ((hseries p).sum_le_tsum _ (fun k _ => localPacketMajorant_nonneg k t x p))
      (by unfold gaussianFactor; positivity)
  have hc n : Continuous (fun p : Vec => (s n).f (t,x,p)) := (classical_velocity_slice (hs n) ht x).1.continuous
  have hm : AEStronglyMeasurable f volume := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hc n).aestronglyMeasurable) (ae_of_all _ hf)
  refine ⟨hg.mono' hm (ae_of_all _ (fun p => le_of_tendsto (hf p).norm (Eventually.of_forall fun n => hb n p))),?_,?_⟩
  · exact tendsto_integral_of_dominated_convergence g (fun n => (hc n).aestronglyMeasurable) hg
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ hf)
  · apply tendsto_integral_of_dominated_convergence g
      (fun n => ((hc n).smul (contDiff_velocity (k:=1)).continuous).aestronglyMeasurable) hg
    · intro n
      apply ae_of_all
      intro p
      change ‖(s n).f (t,x,p) • velocity p‖ ≤ _
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_velocity_lt_one p).le).trans (hb n p)
    · exact ae_of_all _ fun p => (hf p).smul_const (velocity p)

end ProofGraph.RVMTails
