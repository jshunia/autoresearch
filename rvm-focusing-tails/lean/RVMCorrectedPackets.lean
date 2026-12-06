import RVMPrimaryPackets

/-! A positive background makes the spatial charge smooth while preserving the focal plateaus. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff Topology ENNReal

namespace ProofGraph.RVMTails

def spatialInner : RadialWindow := ⟨1/2,3/4,by norm_num,by norm_num⟩
def spatialOuter : RadialWindow := ⟨5/4,2,by norm_num,by norm_num⟩
def chargeWindow (x : Vec) : ℝ := spatialOuter x * (1 - spatialInner x)

theorem chargeWindow_bounds (x : Vec) : 0 ≤ chargeWindow x ∧ chargeWindow x ≤ 1 :=
  ⟨mul_nonneg spatialOuter.nonneg (sub_nonneg.mpr spatialInner.le_one),
    (mul_le_of_le_one_right spatialOuter.nonneg (sub_le_self _ spatialInner.nonneg)).trans spatialOuter.le_one⟩

theorem chargeWindow_contDiff : ContDiff ℝ ∞ chargeWindow :=
  spatialOuter.contDiff.mul (contDiff_const.sub spatialInner.contDiff)

theorem chargeWindow_one {x : Vec} (hl : 3/4 ≤ ‖x‖) (hu : ‖x‖ ≤ 5/4) : chargeWindow x = 1 := by
  simp [chargeWindow, spatialInner.zero_of_le_dist (by simpa [spatialInner] using hl),
    spatialOuter.one_of_mem_closedBall (by simpa [spatialOuter] using hu)]

theorem chargeWindow_zero {x : Vec} (h : ‖x‖ ≤ 1/2 ∨ 2 ≤ ‖x‖) : chargeWindow x = 0 := by
  rcases h with h | h
  · simp [chargeWindow, spatialInner.one_of_mem_closedBall (by simpa [spatialInner] using h)]
  · simp [chargeWindow, spatialOuter.zero_of_le_dist (by simpa [spatialOuter] using h)]

theorem chargeWindow_compact : HasCompactSupport chargeWindow := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Vec) 2)
  exact fun x hx => chargeWindow_zero (.inr (by simpa using (show 2 < ‖x‖ by simpa using hx).le))

def missingCharge (k : ℕ) (x : Vec) : ℝ :=
  864 * packetWidth k ^ 2 * chargeWindow x - rho (primaryPacket k) x

theorem missingCharge_bounds (k : ℕ) (x : Vec) :
    0 ≤ missingCharge k x ∧ missingCharge k x ≤ 864 * packetWidth k ^ 2 * chargeWindow x := by
  have hp : 0 ≤ rho (primaryPacket k) x := integral_nonneg (μ := volume) (fun v => (primaryPacket_bounds k (x,v)).1)
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ hp⟩
  by_cases hx : 3/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5/4
  · simpa [chargeWindow_one hx.1 hx.2] using primaryDensity_le k x
  · have hz (v : Vec) : primaryPacket k (x,v) = 0 := by
      by_contra h
      obtain ⟨hl,hu⟩ := primaryPacket_spatial_support h
      exact hx ⟨hl.le,hu.le⟩
    simp only [rho,hz,integral_zero]
    exact mul_nonneg (by positivity) (chargeWindow_bounds x).1

theorem missingCharge_contDiff (k : ℕ) : ContDiff ℝ ∞ (missingCharge k) :=
  (contDiff_const.mul chargeWindow_contDiff).sub (primaryDensity_contDiff k)

theorem missingCharge_zero {k : ℕ} {x : Vec} (h : chargeWindow x = 0) : missingCharge k x = 0 := by
  obtain ⟨hn,hu⟩ := missingCharge_bounds k x
  exact le_antisymm (by simpa [h] using hu) hn

def backgroundScale (k : ℕ) : ℝ := 128^(k+1)
theorem backgroundScale_one_le (k : ℕ) : 1 ≤ backgroundScale k := one_le_pow₀ (by norm_num)
theorem backgroundScale_tendsto : Tendsto backgroundScale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<128)).comp (tendsto_add_atTop_nat 1)

theorem shellWindow_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (shellWindow R hR) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Vec) (2*R))
  exact fun v hv => shellWindow_zero_outer hR (by simpa using (show 2*R < ‖v‖ by simpa using hv).le)

theorem shellWindow_integral_pos {R : ℝ} (hR : 0 < R) : 0 < ∫ v, shellWindow R hR v := by
  let v := (3*R/2) • basis 0
  have hn : ‖v‖ = 3*R/2 := by simp [v,norm_smul,basis,PiLp.norm_single,abs_of_pos hR]
  exact integral_pos_of_integrable_nonneg_nonzero (shellWindow_contDiff hR).continuous
    ((shellWindow_contDiff hR).continuous.integrable_of_hasCompactSupport (shellWindow_compact hR))
    (fun w => (shellWindow_bounds hR w).1) (x := v)
    (by rw [shellWindow_one hR (by rw [hn]; linarith) (by rw [hn]; linarith)]; norm_num)

/-- A normalized radial shell at the slower momentum scale R. -/
def backgroundProfile (k : ℕ) (v : Vec) : ℝ :=
  let R := backgroundScale k
  let w := shellWindow R (zero_lt_one.trans_le (backgroundScale_one_le k))
  w v / ∫ p, w p

theorem backgroundProfile_contDiff (k : ℕ) : ContDiff ℝ ∞ (backgroundProfile k) :=
  (shellWindow_contDiff _).div_const _

theorem backgroundProfile_nonneg (k : ℕ) (v : Vec) : 0 ≤ backgroundProfile k v :=
  div_nonneg (shellWindow_bounds _ v).1 (shellWindow_integral_pos _).le

theorem backgroundProfile_mass (k : ℕ) : (∫ v, backgroundProfile k v) = 1 := by
  simp [backgroundProfile, integral_div, (shellWindow_integral_pos _).ne']

theorem backgroundProfile_support {k : ℕ} {v : Vec} (h : backgroundProfile k v ≠ 0) :
    backgroundScale k < ‖v‖ ∧ ‖v‖ < 2*backgroundScale k := by
  exact ⟨lt_of_not_ge fun hn => h (by simp [backgroundProfile,shellWindow_zero_inner _ hn]),
    lt_of_not_ge fun hn => h (by simp [backgroundProfile,shellWindow_zero_outer _ hn])⟩

theorem backgroundProfile_compact (k : ℕ) : HasCompactSupport (backgroundProfile k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*backgroundScale k))
    fun _ hv => by simpa using (backgroundProfile_support hv).2.le

def correctedPacket (k : ℕ) (z : Phase) : ℝ :=
  primaryPacket k z + missingCharge k z.1 * backgroundProfile k z.2

theorem correctedPacket_nonneg (k : ℕ) (z : Phase) : 0 ≤ correctedPacket k z :=
  add_nonneg (primaryPacket_bounds k z).1 (mul_nonneg (missingCharge_bounds k z.1).1
    (backgroundProfile_nonneg k z.2))

theorem correctedPacket_contDiff (k : ℕ) : ContDiff ℝ ∞ (correctedPacket k) :=
  (primaryPacket_contDiff k).add (((missingCharge_contDiff k).comp contDiff_fst).mul
    ((backgroundProfile_contDiff k).comp contDiff_snd))

theorem correctedPacket_inner_zero (k : ℕ) (z : Phase) (h : ‖z.2‖ ≤ backgroundScale k) :
    correctedPacket k z = 0 := by
  have hRP : backgroundScale k ≤ packetScale k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₁ : primaryPacket k z = 0 := by
    exact not_ne_iff.mp fun hn => (primaryPacket_support hn).1.not_ge (h.trans hRP)
  have h₂ : backgroundProfile k z.2 = 0 :=
    not_ne_iff.mp fun hn => (backgroundProfile_support hn).1.not_ge h
  simp [correctedPacket,h₁,h₂]

theorem correctedPacket_spatial_zero {k : ℕ} {x v : Vec} (h : ‖x‖ ≤ 1/2 ∨ 2 ≤ ‖x‖) :
    correctedPacket k (x,v) = 0 := by
  have h₁ : primaryPacket k (x,v) = 0 := by
    by_contra hn
    obtain ⟨hl,hu⟩ := primaryPacket_spatial_support hn
    change 3/4 < ‖x‖ at hl
    change ‖x‖ < 5/4 at hu
    rcases h with h | h <;> linarith
  simp [correctedPacket,h₁,missingCharge_zero (chargeWindow_zero h)]

theorem correctedSlice_integrable (k : ℕ) (x : Vec) : Integrable (fun v => correctedPacket k (x,v)) :=
  (primarySlice_integrable k x).add (((backgroundProfile_contDiff k).continuous.integrable_of_hasCompactSupport
    (backgroundProfile_compact k)).const_mul (missingCharge k x))

theorem correctedPacket_charge (k : ℕ) (x : Vec) :
    rho (correctedPacket k) x = 864 * packetWidth k ^ 2 * chargeWindow x := by
  rw [rho,show (fun v => correctedPacket k (x,v)) =
    (fun v => primaryPacket k (x,v) + missingCharge k x * backgroundProfile k v) from rfl,
    integral_add (primarySlice_integrable k x)
      (((backgroundProfile_contDiff k).continuous.integrable_of_hasCompactSupport
        (backgroundProfile_compact k)).const_mul (missingCharge k x)),
    integral_const_mul,backgroundProfile_mass,mul_one]
  change _ + (_ - _) = _
  simp [rho]

def focusingDatum (z : Phase) : ℝ := ∑' k, correctedPacket k z

theorem focusingDatum_contDiff : ContDiff ℝ ∞ focusingDatum :=
  contDiff_of_escaping_packets correctedPacket_contDiff backgroundScale_tendsto correctedPacket_inner_zero

theorem focusingDatum_nonneg (z : Phase) : 0 ≤ focusingDatum z :=
  tsum_nonneg fun k => correctedPacket_nonneg k z

theorem correctedPacket_summable (z : Phase) : Summable (fun k => correctedPacket k z) :=
  summable_of_escaping_packets backgroundScale_tendsto correctedPacket_inner_zero z

theorem focusingDatum_plateau (k : ℕ) (x v : Vec)
    (hl : 5*packetScale k/4 ≤ ‖v‖) (hu : ‖v‖ ≤ 7*packetScale k/4)
    (hx : ‖x + velocity v‖ ≤ packetWidth k) : 1 / packetScale k^3 ≤ focusingDatum (x,v) := by
  rw [← primaryPacket_plateau k x v hl hu hx]
  exact (le_add_of_nonneg_right (mul_nonneg (missingCharge_bounds k x).1 (backgroundProfile_nonneg k v))).trans
    ((correctedPacket_summable (x,v)).le_tsum k (fun i _ => correctedPacket_nonneg i _))

theorem focusingDatum_spatial_zero {x v : Vec} (h : ‖x‖ ≤ 1/2 ∨ 2 ≤ ‖x‖) :
    focusingDatum (x,v) = 0 := by simp [focusingDatum,correctedPacket_spatial_zero h]

end ProofGraph.RVMTails
