import RVMFocusingDatum

/-! Uniform high-momentum tails for the actual compact approximations on short
slabs on which the integrated force is small (§4). -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff ENNReal Topology

namespace ProofGraph.RVMTails

theorem scale_times_width (k : ℕ) : 64 ≤ packetScale k * packetWidth k := by
  rw [packetScale,packetWidth,← mul_pow]
  norm_num
  rw [pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64) (n := k)]

theorem backgroundProfile_height (k : ℕ) (v : Vec) :
    backgroundProfile k v ≤ 1 / ((244 * Real.pi / 81) * backgroundScale k^3) := by
  let R := backgroundScale k
  have hr : 0 < R := zero_lt_one.trans_le (backgroundScale_one_le k)
  let w := shellWindow R hr
  have hi := (shellWindow_contDiff hr).continuous.integrable_of_hasCompactSupport (μ:=volume) (shellWindow_compact hr)
  have hm : MeasurableSet (shell R) := measurableSet_ball.diff measurableSet_ball
  have he : ∫ p in shell R, w p = volume.real (shell R) := by
    calc
      _ = ∫ _p : Vec in shell R, (1:ℝ) := by
        apply setIntegral_congr_fun hm
        intro p hp
        have hL : 4*R/3 ≤ ‖p‖ := by simpa [mem_ball] using hp.2
        have hU : ‖p‖ < 5*R/3 := by simpa [mem_ball] using hp.1
        exact shellWindow_one hr (by linarith) (by linarith)
      _ = _ := by simp
  have h := setIntegral_le_integral hi (ae_of_all _ (fun v => (shellWindow_bounds hr v).1)) (s := shell R)
  rw [he,shell_volume hr] at h
  exact div_le_div₀ (by positivity) (shellWindow_bounds hr v).2 (by positivity) h

set_option maxHeartbeats 800000 in
/-- A field bound with M t ≤ 1 gives at most one unit of momentum drift.
The shift in the free-streaming focusing surface is at most 4/q(p). -/
theorem short_characteristic_foot (s : Solution) {t M : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hM : 0 ≤ M) (hMt : M*t ≤ 1)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace)
    (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace) (heq : EquationsBefore s t)
    (hforce : ∀ u ∈ Icc 0 t, ∀ y : Vec, ‖s.E (u,y)‖ + ‖s.B (u,y)‖ ≤ M) (x p : Vec) :
    ∃ y v : Vec, ‖v-p‖ ≤ 1 ∧ s.f (t,x,p) = s.f (0,y,v) ∧
      (2 ≤ q p → ‖(y + velocity v) - (x + (1-t) • velocity p)‖ ≤ 4 / q p) := by
  obtain ⟨X,V,hx,hp,hX,hV,_⟩ := exists_characteristic_on_slab (E := s.E) (B := s.B) (T:=t) (t₀:=t) ht (right_mem_Icc.mpr ht) hE hB x p
  have hF (u : ℝ) (hu : u ∈ Icc 0 t) : ‖s.E (u,X u) + cross (velocity (V u)) (s.B (u,X u))‖ ≤ M := by
    have hb : ‖cross (velocity (V u)) (s.B (u,X u))‖ ≤ ‖s.B (u,X u)‖ :=
      (norm_cross_le (velocity (V u)) (s.B (u,X u))).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one _).le)
    exact (norm_add_le _ _).trans ((add_le_add le_rfl hb).trans (hforce u hu _))
  have h0 : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have hT : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  have drift u (hu : u ∈ Icc 0 t) : ‖V u - p‖ ≤ 1 := by
    have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hV hF hT hu
    rw [hp,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu.2)] at h
    linarith [mul_nonneg hM hu.1]
  have hval := transport_on_characteristic_before hf heq ht le_rfl
    (fun u hu => (hX u hu).continuousWithinAt) (fun u hu => (hV u hu).continuousWithinAt)
    (fun u hu => (hX u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (fun u hu => (hV u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  refine ⟨X 0,V 0,drift 0 h0,by simpa [hx,hp] using hval,fun hlarge => ?_⟩
  have hspeed u (hu : u ∈ Icc 0 t) : ‖velocity (V u) - velocity p‖ ≤ 2 / q p := by
    exact (velocity_local_lipschitz p _ ((drift _ hu).trans (by linarith))).trans
      (mul_le_of_le_one_right (by positivity [q_pos p]) (drift _ hu))
  let Y := fun u : ℝ => X u - u • velocity p
  have dY u (hu : u ∈ Icc 0 t) : HasDerivWithinAt Y (velocity (V u) - velocity p) (Icc 0 t) u := by
    convert (hX u hu).sub ((hasDerivWithinAt_id u (Icc 0 t)).smul_const (velocity p)) using 1 <;> first | rfl | simp
  have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le dY hspeed hT h0
  simp only [Y,hx,zero_smul,sub_zero,zero_sub,norm_neg,Real.norm_of_nonneg ht] at h
  have he : (X 0 + velocity (V 0)) - (x + (1-t) • velocity p) =
      (X 0 - (x - t • velocity p)) + (velocity (V 0) - velocity p) := by
    rw [sub_smul,one_smul]; abel
  rw [he]
  apply (norm_add_le _ _).trans
  have h' := mul_le_of_le_one_right (by positivity [q_pos p] : 0 ≤ 2/q p) (by linarith : t ≤ 1)
  exact (add_le_add (h.trans h') (hspeed 0 h0)).trans_eq (by ring)

def incomingCap (k : ℕ) (t : ℝ) (x : Vec) : Set Vec :=
  {p | q p ≤ 4 * packetScale k ∧ ‖velocity p - (-(1-t)⁻¹ • x)‖ ≤ 6 * packetWidth k}

theorem transported_primary_cap {k : ℕ} {t : ℝ} {x p y v : Vec} (ht : t ≤ 1/2)
    (hv : ‖v-p‖ ≤ 1)
    (hd : 2 ≤ q p → ‖(y + velocity v) - (x + (1-t) • velocity p)‖ ≤ 4 / q p)
    (h : primaryPacket k (y,v) ≠ 0) : p ∈ incomingCap k t x := by
  obtain ⟨hl,hu,hx⟩ := primaryPacket_support h
  change packetScale k < ‖v‖ at hl
  change ‖v‖ < 2*packetScale k at hu
  change ‖y + velocity v‖ < 2*packetWidth k at hx
  have hp := abs_norm_sub_norm_le v p
  rw [abs_le] at hp
  have hP : 1024 ≤ packetScale k := by
    unfold packetScale; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤1024) (n:=k)]
  have hq : packetScale k / 2 ≤ q p := by linarith [norm_lt_q p]
  have hw := packetWidth_pos k
  have herr : 4 / q p ≤ packetWidth k := (div_le_iff₀ (q_pos _)).2 (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hw.le,scale_times_width k])
  have hnorm := norm_sub_le (y + velocity v) ((y + velocity v) - (x + (1-t) • velocity p))
  rw [sub_sub_cancel] at hnorm
  have h₁ : ‖x + (1-t) • velocity p‖ ≤ 3*packetWidth k := by
    linarith [hd (by linarith)]
  refine ⟨by linarith [q_le_one_add_norm p],?_⟩
  have ht₀ : 0 < 1-t := by linarith
  have he : velocity p - (-(1-t)⁻¹ • x) = (1-t)⁻¹ • (x + (1-t) • velocity p) := by
    rw [smul_add,smul_smul,inv_mul_cancel₀ ht₀.ne',one_smul,neg_smul,sub_neg_eq_add,add_comm]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le),← div_eq_inv_mul,div_le_iff₀ ht₀]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hw.le]

def localPacketMajorant (k : ℕ) (t : ℝ) (x p : Vec) : ℝ :=
  (incomingCap k t x).indicator (fun _ => 1/packetScale k^3) p +
    (closedBall (0:Vec) (3*backgroundScale k)).indicator
      (fun _ => 864*packetWidth k^2 / backgroundScale k^3) p

theorem incomingCap_measurable (k : ℕ) (t : ℝ) (x : Vec) : MeasurableSet (incomingCap k t x) :=
  ((isClosed_le (contDiff_q (k:=1)).continuous continuous_const).inter
    (isClosed_le (((contDiff_velocity (k:=1)).continuous.sub continuous_const).norm) continuous_const)).measurableSet

theorem incomingCap_volume (k : ℕ) (t : ℝ) (x : Vec) :
    volume (incomingCap k t x) ≤ ENNReal.ofReal (8*(4*packetScale k)^3*(6*packetWidth k)^2) :=
  volume_velocity_cap (by linarith [packetScale_one_le k]) (by positivity [packetWidth_pos k]) _

theorem localPacketMajorant_nonneg (k : ℕ) (t : ℝ) (x p : Vec) : 0 ≤ localPacketMajorant k t x p := by
  have hp := packetScale_one_le k
  have hr := backgroundScale_one_le k
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
    (Set.indicator_nonneg (fun _ _ => by positivity) _)

theorem transported_packet_le {k : ℕ} {t : ℝ} {x p y v : Vec} (ht : t ≤ 1/2)
    (hv : ‖v-p‖ ≤ 1)
    (hd : 2 ≤ q p → ‖(y + velocity v) - (x + (1-t) • velocity p)‖ ≤ 4/q p) :
    correctedPacket k (y,v) ≤ localPacketMajorant k t x p := by
  apply add_le_add
  · by_cases h : primaryPacket k (y,v) = 0
    · rw [h]; exact Set.indicator_nonneg (fun _ _ => by positivity [packetScale_one_le k]) p
    · rw [Set.indicator_of_mem (transported_primary_cap ht hv hd h)]
      exact (primaryPacket_bounds k _).2
  · let V := closedBall (0:Vec) (3*backgroundScale k)
    have hr := backgroundScale_one_le k
    have hheight : backgroundProfile k v ≤ 1/backgroundScale k^3 := by
      apply (backgroundProfile_height k v).trans
      apply one_div_le_one_div_of_le (by positivity)
      exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
    by_cases h : p ∈ V
    · rw [Set.indicator_of_mem h]
      have hm : missingCharge k y ≤ 864*packetWidth k^2 :=
        (missingCharge_bounds k y).2.trans (mul_le_of_le_one_right (by positivity) (chargeWindow_bounds y).2)
      apply (mul_le_mul hm hheight (backgroundProfile_nonneg _ _) (by positivity)).trans_eq
      ring
    · rw [Set.indicator_of_notMem h]
      have h0 : backgroundProfile k v = 0 := by
        by_contra hn
        have hnorm := abs_norm_sub_norm_le v p
        rw [abs_le] at hnorm
        exact h (by simp only [V,mem_closedBall,dist_zero_right]; linarith [(backgroundProfile_support hn).2])
      simp [h0]

theorem localPacketMajorant_integrable (k : ℕ) (t : ℝ) (x : Vec) :
    Integrable (localPacketMajorant k t x) :=
  ((integrable_indicator_iff (incomingCap_measurable k t x)).2
    (integrableOn_const ((incomingCap_volume k t x).trans_lt ENNReal.ofReal_lt_top).ne)).add
    ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne))

def capMassConstant : ℝ := 8*4^3*6^2 + 27*(Real.pi*4/3)*864

theorem localPacketMajorant_mass (k : ℕ) (t : ℝ) (x : Vec) :
    (∫ p, localPacketMajorant k t x p) ≤ capMassConstant * packetWidth k^2 := by
  let P := packetScale k
  let R := backgroundScale k
  let δ := packetWidth k
  have hp : 0 < P := zero_lt_one.trans_le (packetScale_one_le k)
  have hr : 0 < R := zero_lt_one.trans_le (backgroundScale_one_le k)
  have hcap : volume.real (incomingCap k t x) ≤ 8*(4*P)^3*(6*δ)^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (incomingCap_volume k t x)
    change volume.real _ ≤ (ENNReal.ofReal (8*(4*P)^3*(6*δ)^2)).toReal at h
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hi := ((integrable_indicator_iff (incomingCap_measurable k t x)).2
    (integrableOn_const (C := 1/P^3) ((incomingCap_volume k t x).trans_lt ENNReal.ofReal_lt_top).ne))
  have hb := ((integrable_indicator_iff (s := closedBall (0:Vec) (3*R)) measurableSet_closedBall).2
    (integrableOn_const (μ := volume) (C := 864*δ^2/R^3) measure_closedBall_lt_top.ne))
  unfold localPacketMajorant
  rw [integral_add hi hb,integral_indicator (incomingCap_measurable _ _ _),integral_indicator measurableSet_closedBall,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    volume_real_closedBall_three (by positivity : 0 ≤ 3*R)]
  apply (add_le_add (mul_le_mul_of_nonneg_right hcap (by positivity : 0 ≤ 1/P^3)) (le_refl _)).trans_eq
  change _ + (3*R)^3*(Real.pi*4/3)*(864*δ^2/R^3) = capMassConstant*δ^2
  unfold capMassConstant; field_simp; ring

/-- A summable, truncation-independent bound for the transported particles.
The only field hypothesis is uniform force times elapsed time at most one. -/
theorem compact_density_majorant {N : ℕ} {s : Solution} (hs : Classical (normalizedTruncation N) s)
    {t M : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hM : 0 ≤ M) (hMt : M*t ≤ 1)
    (hforce : ∀ u ∈ Icc 0 t, ∀ y : Vec, ‖s.E (u,y)‖ + ‖s.B (u,y)‖ ≤ M) (x p : Vec) :
    s.f (t,x,p) ≤ gaussianFactor * ∑ k ∈ Finset.range N, localPacketMajorant k t x p := by
  obtain ⟨hf,hE,hB,_,_,_,_,heq,hinit,_,_⟩ := hs
  obtain ⟨y,v,hv,he,hd⟩ := short_characteristic_foot s ht ht' hM hMt hf hE hB
    (fun u hu _ => heq u hu) hforce x p
  rw [he, hinit]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => transported_packet_le ht' hv hd)
    (by unfold gaussianFactor; positivity)

theorem compact_density_bound {N : ℕ} {s : Solution} (hs : Classical (normalizedTruncation N) s)
    {t M : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hM : 0 ≤ M) (hMt : M*t ≤ 1)
    (hforce : ∀ u ∈ Icc 0 t, ∀ y : Vec, ‖s.E (u,y)‖ + ‖s.B (u,y)‖ ≤ M) (x : Vec) :
    rho (fun z => s.f (t,z)) x ≤ gaussianFactor * capMassConstant * ∑' k, packetWidth k^2 := by
  have hg : 0 ≤ gaussianFactor := by unfold gaussianFactor; positivity
  have hc : 0 ≤ capMassConstant := by unfold capMassConstant; positivity
  obtain ⟨hreg,hsupp⟩ := classical_velocity_slice hs ht x
  have mass := integral_mono (hreg.continuous.integrable_of_hasCompactSupport hsupp)
    ((integrable_finsetSum _ (fun k _ => localPacketMajorant_integrable k t x)).const_mul gaussianFactor)
    (compact_density_majorant hs ht ht' hM hMt hforce x)
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => localPacketMajorant_integrable k t x)] at mass
  rw [mul_assoc]
  apply mass.trans (mul_le_mul_of_nonneg_left _ hg)
  rw [← tsum_mul_left]
  exact (Finset.sum_le_sum fun k _ => localPacketMajorant_mass k t x).trans
    ((width_sq_summable.mul_left capMassConstant).sum_le_tsum _ (fun k _ => mul_nonneg hc (sq_nonneg _)))

theorem localPacketMajorant_cutoff {k J : ℕ} (hk : k < J) {t : ℝ} {x p : Vec}
    (hp : 4*packetScale J < ‖p‖) : localPacketMajorant k t x p = 0 := by
  have hkJ : packetScale k ≤ packetScale J := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : backgroundScale k ≤ packetScale k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcap : p ∉ incomingCap k t x := fun h => by linarith [h.1,norm_lt_q p]
  have hball : p ∉ closedBall (0:Vec) (3*backgroundScale k) := by
    simp only [mem_closedBall,dist_zero_right,not_le]
    linarith [packetScale_one_le k]
  simp [localPacketMajorant,hcap,hball]

/-- The tail tends to zero uniformly in the truncation, in the receiver, and
in time while the force hypothesis holds. This controls the actual momentum
integral, even though the compact supports have no common radius. -/
theorem compact_momentum_tail {N : ℕ} {s : Solution} (hs : Classical (normalizedTruncation N) s)
    {t M : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hM : 0 ≤ M) (hMt : M*t ≤ 1)
    (hforce : ∀ u ∈ Icc 0 t, ∀ y : Vec, ‖s.E (u,y)‖ + ‖s.B (u,y)‖ ≤ M)
    (J : ℕ) (x : Vec) :
    (∫ p in (closedBall (0:Vec) (4*packetScale J))ᶜ, s.f (t,x,p)) ≤
      (gaussianFactor*capMassConstant) * (∑' k, packetWidth (k+J)^2) := by
  classical
  let Z := (closedBall (0:Vec) (4*packetScale J))ᶜ
  have hm : MeasurableSet Z := measurableSet_closedBall.compl
  let S := (Finset.range N).filter fun k => J ≤ k
  let g := fun k => localPacketMajorant k t x
  have hg : 0 ≤ gaussianFactor := by unfold gaussianFactor; positivity
  have hC : 0 ≤ capMassConstant := by unfold capMassConstant; positivity
  obtain ⟨hf,hsupp⟩ := classical_velocity_slice hs ht x
  have hi : Integrable (fun p => ∑ k ∈ S, g k p) :=
    integrable_finsetSum _ fun k _ => localPacketMajorant_integrable k t x
  have hb : ∀ p ∈ Z, s.f (t,x,p) ≤ gaussianFactor * ∑ k ∈ S, g k p := by
    intro p hp
    apply (compact_density_majorant hs ht ht' hM hMt hforce x p).trans_eq
    congr 1
    apply Finset.sum_subset (Finset.filter_subset _ _) ?_ |>.symm
    intro k hk hmem
    exact localPacketMajorant_cutoff (by simpa [S,hk] using hmem)
      (by simpa [Z] using hp)
  have h₁ := setIntegral_mono_on (hf.continuous.integrable_of_hasCompactSupport hsupp).integrableOn
    (hi.const_mul gaussianFactor).integrableOn hm hb
  rw [integral_const_mul] at h₁
  apply h₁.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hg
  apply (setIntegral_le_integral hi (ae_of_all _ fun p => Finset.sum_nonneg fun k _ => localPacketMajorant_nonneg k t x p)).trans
  rw [integral_finsetSum _ fun k _ => localPacketMajorant_integrable k t x]
  apply (Finset.sum_le_sum fun k _ => localPacketMajorant_mass k t x).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  let S' := S.image fun k => k-J
  have he : ∑ k ∈ S, packetWidth k^2 = ∑ j ∈ S', packetWidth (j+J)^2 := by
    rw [Finset.sum_image (by
      intro a ha b hb hab
      have h₁ := (Finset.mem_filter.1 ha).2
      have h₂ := (Finset.mem_filter.1 hb).2
      dsimp at hab; omega)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.sub_add_cancel (Finset.mem_filter.1 hk).2]
  rw [he]
  exact ((summable_nat_add_iff J).2 width_sq_summable).sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem compact_tail_bound_vanishes :
    Tendsto (fun J => (gaussianFactor*capMassConstant) * (∑' k, packetWidth (k+J)^2)) atTop (𝓝 0) := by
  simpa using (tendsto_sum_nat_add (f := fun k => packetWidth k ^ 2)).const_mul (gaussianFactor*capMassConstant)

end ProofGraph.RVMTails
