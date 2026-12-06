import RVMFocusingObstruction
import OAI.Analysis.VlasovMaxwell.Population.RetardedSameTimeSeparation

/-! The primary focusing packets of §3, their initial charge and their kinetic energy. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff Topology ENNReal

namespace ProofGraph.RVMTails

def packetScale (k : ℕ) : ℝ := 1024^(k+1)
def packetWidth (k : ℕ) : ℝ := (1/16 : ℝ)^(k+1)

theorem packetScale_one_le (k : ℕ) : 1 ≤ packetScale k :=
  one_le_pow₀ (by norm_num)
theorem packetWidth_pos (k : ℕ) : 0 < packetWidth k := by unfold packetWidth; positivity

/-- Applying a scalar bump to the squared norm fixes the rotational symmetry
of the cutoff, including on the transition region. -/
structure RadialWindow where
  rIn : ℝ
  rOut : ℝ
  inner_pos : 0 < rIn
  inner_lt_outer : rIn < rOut

namespace RadialWindow
def scalar (b : RadialWindow) : ContDiffBump (0 : ℝ) :=
  ⟨b.rIn^2, b.rOut^2, sq_pos_of_pos b.inner_pos,
    pow_lt_pow_left₀ b.inner_lt_outer b.inner_pos.le (by decide)⟩
instance : CoeFun RadialWindow (fun _ => Vec → ℝ) := ⟨fun b x => b.scalar (‖x‖^2)⟩
variable (b : RadialWindow)
theorem nonneg {x : Vec} : 0 ≤ b x := b.scalar.nonneg
theorem le_one {x : Vec} : b x ≤ 1 := b.scalar.le_one
theorem contDiff {n : ℕ∞} : ContDiff ℝ n b := b.scalar.contDiff.comp (contDiff_norm_sq ℝ)
theorem map (U : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) : b (U x) = b x := by
  change b.scalar (‖U x‖^2) = _; rw [U.norm_map]
theorem one_of_mem_closedBall {x : Vec} (hx : x ∈ closedBall 0 b.rIn) : b x = 1 := by
  apply b.scalar.one_of_mem_closedBall
  have h : ‖x‖ ≤ b.rIn := by simpa using hx
  simpa [scalar,Real.norm_of_nonneg (sq_nonneg _)] using pow_le_pow_left₀ (norm_nonneg x) h 2
theorem zero_of_le_dist {x : Vec} (hx : b.rOut ≤ dist x 0) : b x = 0 := by
  apply b.scalar.zero_of_le_dist
  have h : b.rOut ≤ ‖x‖ := by simpa using hx
  simpa [scalar,Real.norm_of_nonneg (sq_nonneg _)] using
    pow_le_pow_left₀ (b.inner_pos.trans b.inner_lt_outer).le h 2
theorem integral_le_measure_closedBall : ∫ x : Vec, b x ≤ volume.real (closedBall (0:Vec) b.rOut) := by
  have hz (x : Vec) (hx : x ∉ closedBall (0:Vec) b.rOut) : b x = 0 :=
    b.zero_of_le_dist ((not_le.mp hx).le)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _x : Vec in closedBall 0 b.rOut, (1:ℝ) := by
      exact setIntegral_mono_on ((b.contDiff (n := 1)).continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (integrableOn_const measure_closedBall_lt_top.ne)
        measurableSet_closedBall (fun _ _ => b.le_one)
    _ = _ := by simp
end RadialWindow

/-- Shell cutoffs vanish below P and above 2P, with a unit plateau
between 5P/4 and 7P/4. -/
def innerCutoff (P : ℝ) (h : 0 < P) : RadialWindow :=
  ⟨P, 5*P/4, h, by linarith⟩
def outerCutoff (P : ℝ) (h : 0 < P) : RadialWindow :=
  ⟨7*P/4, 2*P, by linarith, by linarith⟩
def shellWindow (P : ℝ) (h : 0 < P) (v : Vec) : ℝ :=
  outerCutoff P h v * (1 - innerCutoff P h v)
def positionWindow (δ : ℝ) (h : 0 < δ) : RadialWindow :=
  ⟨δ, 2*δ, h, by linarith⟩

theorem shellWindow_bounds {P : ℝ} (h : 0 < P) (v : Vec) :
    0 ≤ shellWindow P h v ∧ shellWindow P h v ≤ 1 := by
  exact ⟨mul_nonneg (outerCutoff P h).nonneg (sub_nonneg.mpr (innerCutoff P h).le_one),
    (mul_le_of_le_one_right (outerCutoff P h).nonneg (sub_le_self _ (innerCutoff P h).nonneg)).trans
      (outerCutoff P h).le_one⟩

theorem shellWindow_contDiff {P : ℝ} (h : 0 < P) : ContDiff ℝ ∞ (shellWindow P h) :=
  (outerCutoff P h).contDiff.mul (contDiff_const.sub (innerCutoff P h).contDiff)

theorem shellWindow_zero_inner {P : ℝ} (h : 0 < P) {v : Vec} (hv : ‖v‖ ≤ P) :
    shellWindow P h v = 0 := by
  rw [shellWindow, (innerCutoff P h).one_of_mem_closedBall (by simpa [innerCutoff] using hv)]
  ring

theorem shellWindow_zero_outer {P : ℝ} (h : 0 < P) {v : Vec} (hv : 2*P ≤ ‖v‖) :
    shellWindow P h v = 0 := by
  rw [shellWindow, (outerCutoff P h).zero_of_le_dist (by simpa [outerCutoff] using hv), zero_mul]

theorem shellWindow_one {P : ℝ} (h : 0 < P) {v : Vec}
    (hl : 5*P/4 ≤ ‖v‖) (hu : ‖v‖ ≤ 7*P/4) : shellWindow P h v = 1 := by
  rw [shellWindow, (innerCutoff P h).zero_of_le_dist (by simpa [innerCutoff] using hl),
    (outerCutoff P h).one_of_mem_closedBall (by simpa [outerCutoff] using hu)]
  ring

def primaryPacket (k : ℕ) (z : Phase) : ℝ :=
  (1 / packetScale k ^ 3) *
    shellWindow (packetScale k) (zero_lt_one.trans_le (packetScale_one_le k)) z.2 *
    positionWindow (packetWidth k) (packetWidth_pos k) (z.1 + velocity z.2)

theorem primaryPacket_contDiff (k : ℕ) : ContDiff ℝ ∞ (primaryPacket k) :=
  (contDiff_const.mul ((shellWindow_contDiff _).comp contDiff_snd)).mul
    ((positionWindow _ _).contDiff.comp (contDiff_fst.add (contDiff_velocity.comp contDiff_snd)))

theorem primaryPacket_bounds (k : ℕ) (z : Phase) :
    0 ≤ primaryPacket k z ∧ primaryPacket k z ≤ 1 / packetScale k ^ 3 := by
  let P := packetScale k
  have hp : 0 < P := zero_lt_one.trans_le (packetScale_one_le k)
  obtain ⟨hs,hs'⟩ := shellWindow_bounds hp z.2
  have a := (positionWindow _ (packetWidth_pos k)).nonneg (x := z.1 + velocity z.2)
  have b := (positionWindow _ (packetWidth_pos k)).le_one (x := z.1 + velocity z.2)
  change 0 ≤ 1/P^3 * _ * _ ∧ 1/P^3 * _ * _ ≤ 1/P^3
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) b).trans
    (mul_le_of_le_one_right (by positivity) hs')⟩

theorem primaryPacket_support {k : ℕ} {z : Phase} (h : primaryPacket k z ≠ 0) :
    packetScale k < ‖z.2‖ ∧ ‖z.2‖ < 2*packetScale k ∧
    ‖z.1 + velocity z.2‖ < 2*packetWidth k := by
  refine ⟨lt_of_not_ge (fun hn => h ?_), lt_of_not_ge (fun hn => h ?_),
    lt_of_not_ge (fun hn => h ?_)⟩
  · simp [primaryPacket, shellWindow_zero_inner _ hn]
  · simp [primaryPacket, shellWindow_zero_outer _ hn]
  · rw [primaryPacket, (positionWindow _ _).zero_of_le_dist
      (by simpa [positionWindow] using hn), mul_zero]

theorem primaryPacket_plateau (k : ℕ) (y v : Vec)
    (hl : 5*packetScale k/4 ≤ ‖v‖) (hu : ‖v‖ ≤ 7*packetScale k/4)
    (hy : ‖y + velocity v‖ ≤ packetWidth k) :
    primaryPacket k (y,v) = 1 / packetScale k ^ 3 := by
  simp [primaryPacket, shellWindow_one _ hl hu, (positionWindow _ _).one_of_mem_closedBall
    (by simpa [positionWindow] using hy)]

/-- A sum of smooth packets is smooth when their inner momentum radii escape every ball. -/
theorem contDiff_of_escaping_packets {F : ℕ → Phase → ℝ} {R : ℕ → ℝ}
    (hF : ∀ k, ContDiff ℝ ∞ (F k)) (hR : Tendsto R atTop atTop)
    (hzero : ∀ k z, ‖z.2‖ ≤ R k → F k z = 0) :
    ContDiff ℝ ∞ (fun z => ∑' k, F k z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.eventually_ge_atTop (‖z.2‖ + 1))
  apply (ContDiff.contDiffAt (f := fun a => ∑ k ∈ Finset.range N, F k a)
    (ContDiff.sum fun i _ => hF i)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.norm.continuousAt (x := z)).eventually_lt
      (g := fun _ => ‖z.2‖ + 1) continuousAt_const (by linarith)] with a ha
  exact tsum_eq_sum fun k hk => hzero k a (ha.le.trans (hN k (by simpa using hk)))

theorem packetScale_tendsto : Tendsto packetScale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<1024)).comp (tendsto_add_atTop_nat 1)

theorem summable_of_escaping_packets {F : ℕ → Phase → ℝ} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hzero : ∀ k z, ‖z.2‖ ≤ R k → F k z = 0) (z : Phase) :
    Summable (fun k => F k z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.eventually_ge_atTop ‖z.2‖)
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro k hk
  exact hzero k z (hN k (by simpa using hk))

theorem q_le_one_add_norm (v : Vec) : q v ≤ 1 + ‖v‖ := by
  rw [q, Real.sqrt_le_iff]
  constructor <;> nlinarith [norm_nonneg v]

theorem primaryPacket_spatial_support {k : ℕ} {z : Phase} (h : primaryPacket k z ≠ 0) :
    3/4 < ‖z.1‖ ∧ ‖z.1‖ < 5/4 := by
  obtain ⟨hv,_,hx⟩ := primaryPacket_support h
  have hp : 1024 ≤ packetScale k := by
    unfold packetScale; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤1024) (n:=k)]
  have hw : packetWidth k ≤ 1/16 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hvel : 7/8 ≤ ‖velocity z.2‖ := by
    rw [velocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (q_pos _).le), ← div_eq_inv_mul]
    apply (le_div_iff₀ (q_pos _)).2
    linarith [q_le_one_add_norm z.2]
  have h₁ := norm_sub_le (z.1 + velocity z.2) z.1
  have h₂ := norm_sub_le (z.1 + velocity z.2) (velocity z.2)
  simp only [add_sub_cancel_left, add_sub_cancel_right] at h₁ h₂
  constructor <;> linarith [norm_velocity_lt_one z.2]

theorem primaryPacket_compact (k : ℕ) : HasCompactSupport (primaryPacket k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:Vec) 2).prod (isCompact_closedBall (0:Vec) (2*packetScale k)))
  intro z hz
  have hx := (primaryPacket_spatial_support hz).2
  have hv := (primaryPacket_support hz).2.1
  exact ⟨by simpa using (show ‖z.1‖ ≤ 2 by linarith), by simpa using hv.le⟩

theorem primarySlice_integrable (k : ℕ) (x : Vec) : Integrable (fun p => primaryPacket k (x,p)) := by
  apply ((primaryPacket_contDiff k).continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*packetScale k))
  intro v hv
  simpa using (primaryPacket_support hv).2.1.le

theorem primaryDensity_contDiff (k : ℕ) : ContDiff ℝ ∞ (rho (primaryPacket k)) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_integral_uniform_support isOpen_univ (isCompact_closedBall 0 (2*packetScale k))
    (primaryPacket_contDiff k).contDiffOn
  intro x _ v hv
  exact not_ne_iff.mp fun h => hv (by simpa using (primaryPacket_support h).2.1.le)

/-- Integrating over a velocity cap cancels the cube of the momentum scale. -/
theorem primaryDensity_le (k : ℕ) (x : Vec) :
    rho (primaryPacket k) x ≤ 864 * packetWidth k ^ 2 := by
  let P := packetScale k
  let δ := packetWidth k
  have hp : 0 < P := zero_lt_one.trans_le (packetScale_one_le k)
  have hw : 0 < δ := packetWidth_pos k
  let H := Function.support (fun v => primaryPacket k (x,v))
  have hc : H ⊆ {v : Vec | q v ≤ 3*P ∧ ‖velocity v - (-x)‖ ≤ 2*δ} := by
    intro v hv
    obtain ⟨_,h₁,h₂⟩ := primaryPacket_support hv
    refine ⟨?_,by simpa [sub_neg_eq_add,add_comm] using h₂.le⟩
    linarith [q_le_one_add_norm v, packetScale_one_le k]
  have hcap := lintegral_velocity_cap_density (show 0 ≤ 3*P by positivity)
    (show 0 ≤ 2*δ by positivity) (show 0 ≤ 1/P^3 by positivity) (-x)
    (fun v => (primaryPacket_bounds k (x,v)).2) hc
  rw [setLIntegral_eq_of_support_subset (show Function.support
    (fun v => ENNReal.ofReal (primaryPacket k (x,v))) ⊆ H from
    fun v hv hzero => hv (by simp [hzero])),
    ← ofReal_integral_eq_lintegral_ofReal (primarySlice_integrable k x)
      (ae_of_all _ fun p => (primaryPacket_bounds k (x,p)).1)] at hcap
  have heq : 8*(1/P^3)*(3*P)^3*(2*δ)^2 = 864*δ^2 := by field_simp; ring
  rw [heq] at hcap
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcap

theorem volume_real_closedBall_three {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : Vec) r) = r^3 * (Real.pi*4/3) := by
  simp [Measure.real, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]

set_option maxHeartbeats 700000 in
/-- The spatial integral of one packet is a translated bump integral. Its kinetic
energy therefore scales as P δ³, although its terminal plateau has constant mass. -/
theorem primary_energy_bound (k : ℕ) :
    (∫ z : Phase, q z.2 * primaryPacket k z) ≤
      (3 * 64 * (Real.pi*4/3)^2) * (packetScale k * packetWidth k ^ 3) := by
  let P := packetScale k
  let δ := packetWidth k
  have hp : 0 < P := zero_lt_one.trans_le (packetScale_one_le k)
  have hw : 0 < δ := packetWidth_pos k
  let b := positionWindow δ hw
  let w := shellWindow P hp
  let V := closedBall (0:Vec) (2*P)
  let A := fun v : Vec => q v * (1 / P^3) * w v
  let I := ∫ x : Vec, b x
  have hI : 0 ≤ I := integral_nonneg fun x => b.nonneg
  have hB : I ≤ (2*δ)^3 * (Real.pi*4/3) :=
    (b.integral_le_measure_closedBall).trans_eq (volume_real_closedBall_three (by positivity : 0 ≤ 2*δ))
  have hcA : HasCompactSupport A := HasCompactSupport.intro (isCompact_closedBall (0 : Vec) (2*P))
    (fun v hv => by
      have h : 2*P ≤ ‖v‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using (le_of_lt (show 2*P < ‖v‖ by simpa using hv))
      simp [A,w,shellWindow_zero_outer hp h])
  have hiA : Integrable A := (((contDiff_q (k := 1)).continuous.mul continuous_const).mul
    (shellWindow_contDiff hp).continuous).integrable_of_hasCompactSupport hcA
  have hi : Integrable (fun z : Phase => q z.2 * primaryPacket k z) :=
    (((contDiff_q (k := 1)).continuous.comp continuous_snd).mul (primaryPacket_contDiff k).continuous).integrable_of_hasCompactSupport
      (primaryPacket_compact k).mul_left
  have hbound : ∫ v, A v ≤ volume.real V * (3*P*(1/P^3)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := A) (s := V)
      (fun v hv => by
        have hn : ¬ ‖v‖ ≤ 2*P := by simpa [V] using hv
        simp [A,w,shellWindow_zero_outer hp (not_le.mp hn).le])]
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on hiA.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
      measurableSet_closedBall
    intro v hv
    have hq : q v ≤ 3*P := by
      have hn : ‖v‖ ≤ 2*P := by simpa [V] using hv
      linarith [q_le_one_add_norm v, packetScale_one_le k]
    exact (mul_le_of_le_one_right (by positivity [q_pos v]) (shellWindow_bounds hp v).2).trans
      (mul_le_mul_of_nonneg_right hq (by positivity))
  have he (v : Vec) : (∫ x : Vec, q v * primaryPacket k (x,v)) = A v * I := by
    simp only [primaryPacket, ← mul_assoc]
    rw [integral_const_mul]
    exact congrArg (A v * ·) (integral_add_right_eq_self (fun x : Vec => b x) (velocity v))
  change (∫ z : Phase, q z.2 * primaryPacket k z ∂volume.prod volume) ≤ _
  rw [integral_prod_symm _ hi]
  simp only [he, integral_mul_const]
  calc
    _ ≤ (volume.real V * (3*P*(1/P^3))) * ((2*δ)^3 * (Real.pi*4/3)) :=
      (mul_le_mul_of_nonneg_right hbound hI).trans (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = _ := by rw [show volume.real V = _ from volume_real_closedBall_three (by positivity : 0 ≤ 2*P)]
                change _ = _ * (P * δ^3); field_simp; ring

end ProofGraph.RVMTails
