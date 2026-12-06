import RVMDatumEnergy
import OAI.Analysis.VlasovMaxwell.Population.SphericalFluxNorm

/-! The radial electric field of the corrected particle distribution. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM
open scoped ContDiff Topology

namespace ProofGraph.RVMTails

def chargeIntegrand (r : ℝ) : ℝ := r^2 * chargeWindow (r • basis 0)
def enclosedCharge (r : ℝ) : ℝ := ∫ u in (0:ℝ)..r, chargeIntegrand u
def unitChargeField (x : Vec) : Vec := (enclosedCharge ‖x‖ / ‖x‖^3) • x

theorem chargeIntegrand_contDiff : ContDiff ℝ ∞ chargeIntegrand :=
  (contDiff_id.pow 2).mul (chargeWindow_contDiff.comp (contDiff_id.smul contDiff_const))

theorem enclosedCharge_hasDerivAt (r : ℝ) : HasDerivAt enclosedCharge (chargeIntegrand r) r :=
  (chargeIntegrand_contDiff.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem enclosedCharge_contDiff : ContDiff ℝ ∞ enclosedCharge := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun r => (enclosedCharge_hasDerivAt r).differentiableAt,
    (funext fun r => (enclosedCharge_hasDerivAt r).deriv) ▸ chargeIntegrand_contDiff⟩

theorem norm_radius_axis {r : ℝ} (hr : 0 ≤ r) : ‖r • basis 0‖ = r := by
  simp [norm_smul, basis, PiLp.norm_single, abs_of_nonneg hr]

theorem chargeWindow_axis (x : Vec) : chargeWindow (‖x‖ • basis 0) = chargeWindow x := by
  unfold chargeWindow
  change spatialOuter.scalar (‖‖x‖ • basis 0‖^2) * (1 - spatialInner.scalar (‖‖x‖ • basis 0‖^2)) = _
  rw [norm_radius_axis (norm_nonneg x)]

theorem enclosedCharge_zero {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1/2) : enclosedCharge r = 0 := by
  unfold enclosedCharge
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u hu
  rw [uIoc_of_le hr] at hu
  simp [chargeIntegrand, chargeWindow_zero (x := u • basis 0) (.inl (by rw [norm_radius_axis hu.1.le]; exact hu.2.trans hh))]

theorem enclosedCharge_exterior {r : ℝ} (hr : 2 ≤ r) : enclosedCharge r = enclosedCharge 2 := by
  have hz : ∫ u in (2:ℝ)..r, chargeIntegrand u = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with u hu
    rw [uIoc_of_le hr] at hu
    have hu' : 0 ≤ u := by linarith [hu.1]
    simp [chargeIntegrand,chargeWindow_zero (x := u • basis 0) (.inr (by rw [norm_radius_axis hu']; exact hu.1.le))]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (chargeIntegrand_contDiff.continuous.intervalIntegrable (μ := volume) 0 2)
    (chargeIntegrand_contDiff.continuous.intervalIntegrable (μ := volume) 2 r)
  simpa [enclosedCharge,hz] using he.symm

theorem unitChargeField_near_zero :
    unitChargeField =ᶠ[𝓝 (0:Vec)] (fun _ => 0) := by
  filter_upwards [ball_mem_nhds (0:Vec) (by norm_num : (0:ℝ)<1/2)] with x hx
  have hu : ‖x‖ < 1/2 := by simpa using hx
  simp [unitChargeField, enclosedCharge_zero (norm_nonneg x) hu.le]

theorem unitChargeField_contDiff : ContDiff ℝ ∞ unitChargeField := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x; exact contDiffAt_const.congr_of_eventuallyEq unitChargeField_near_zero
  have hn := contDiffAt_id.norm ℝ hx (n := (⊤:ℕ∞))
  exact (((enclosedCharge_contDiff.contDiffAt.comp x hn).div (hn.pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul contDiffAt_id)

theorem divergence_identity (x : Vec) : divergence (fun y : Vec => y) x = 3 := by
  unfold divergence spatialPartial
  have h (i : Fin 3) : fderiv ℝ (fun y : Vec => y i) x (basis i) = 1 := by
    rw [show (fun y : Vec => y i) = (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i : Vec → ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    simp [basis]
  simp [h]

theorem unitChargeField_gauss (x : Vec) : divergence unitChargeField x = chargeWindow x := by
  by_cases hx : x = 0
  · subst x
    have h (i : Fin 3) : (fun y => unitChargeField y i) =ᶠ[𝓝 (0:Vec)] (fun _ => 0) :=
      unitChargeField_near_zero.mono fun y hy => by simp [hy]
    simp [divergence,spatialPartial,(h _).fderiv_eq,chargeWindow_zero (x:=0) (.inl (by norm_num))]
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let a := fun u => enclosedCharge u / u^3
  have ha : HasDerivAt a
      ((chargeIntegrand r * r^3 - enclosedCharge r * (3*r^2)) / (r^3)^2) r := by
    simpa only [a,Pi.div_def,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one] using
      (enclosedCharge_hasDerivAt r).div ((hasDerivAt_id r).pow 3) (pow_ne_zero _ hr.ne')
  have hn : HasFDerivAt (fun w : Vec => ‖w‖) (fderiv ℝ (fun w : Vec => ‖w‖) x) x :=
    (differentiableAt_id.norm ℝ hx).hasFDerivAt
  have hd := ha.hasFDerivAt.comp x hn
  change divergence (fun y : Vec => (a ∘ (fun w : Vec => ‖w‖)) y • id y) x = _
  rw [divergence_smul hd.differentiableAt differentiableAt_id, dot_gradient_direction, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_eq_mul,id_eq,
    show divergence id x = 3 from divergence_identity x,ContinuousLinearMap.toSpanSingleton_apply,
    fderiv_norm_apply_rvm hx,dot_self]
  change _ + a r * 3 = chargeWindow x
  simp only [a,chargeIntegrand,show ‖x‖=r from rfl,show r^2 * chargeWindow (r • basis 0) =
    r^2 * chargeWindow x by rw [show r=‖x‖ from rfl,chargeWindow_axis]]
  field_simp; ring

/-- The exterior field is homogeneous of degree -2. The identity holds in a
neighborhood, so it can be differentiated at every order. -/
theorem exterior_rescaling {x : Vec} {s : ℝ} (hs : 0 < s) (hx : 2 < ‖x‖) (hsx : 2 < ‖s • x‖) :
    unitChargeField =ᶠ[𝓝 x] (fun y => s^2 • unitChargeField (s • y)) := by
  have hn := continuous_norm.continuousAt (x := x)
  have hsn := (continuous_norm.comp (continuous_const_smul s)).continuousAt (x := x)
  filter_upwards [hn.eventually_const_lt hx, hsn.eventually_const_lt hsx] with y hy hsy
  change 2 < ‖s • y‖ at hsy
  rw [unitChargeField,unitChargeField,enclosedCharge_exterior hy.le,enclosedCharge_exterior hsy.le,
    smul_smul,smul_smul,norm_smul,Real.norm_of_nonneg hs.le]
  congr 1
  field_simp

theorem field_derivatives_decay (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec,
    (1 + ‖x‖^2) * ‖iteratedFDeriv ℝ n unitChargeField x‖ ≤ C := by
  let F := iteratedFDeriv ℝ n unitChargeField
  have hc : Continuous F := unitChargeField_contDiff.continuous_iteratedFDeriv (by simp)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Vec) 3).bddAbove_image hc.norm.continuousOn
  have hbound (x : Vec) (hx : ‖x‖ ≤ 3) : ‖F x‖ ≤ K := hK ⟨x,by simpa using hx,rfl⟩
  have hK0 : 0 ≤ K := (norm_nonneg (F 0)).trans (hbound 0 (by simp))
  refine ⟨10*K,by positivity,?_⟩
  intro x
  change (1+‖x‖^2)*‖F x‖ ≤ _
  by_cases hx : ‖x‖ ≤ 3
  · have hr : 1 + ‖x‖^2 ≤ 10 := by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2]
    exact (mul_le_mul_of_nonneg_left (hbound x hx) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hr hK0)
  let s := 3 / ‖x‖
  have hr : 3 < ‖x‖ := lt_of_not_ge hx
  have hr₀ : 0 < ‖x‖ := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1 := (div_le_one hr₀).2 hr.le
  have he : ‖s • x‖ = 3 := by rw [norm_smul,Real.norm_of_nonneg hs.le]; dsimp [s]; field_simp
  have hsm : ContDiff ℝ n (fun y : Vec => unitChargeField (s • y)) :=
    unitChargeField_contDiff.of_le (by simp) |>.comp (contDiff_const_smul s)
  have hder := ((exterior_rescaling (x := x) hs (by linarith) (by rw [he]; norm_num)).iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds
  rw [iteratedFDeriv_const_smul_apply' hsm.contDiffAt,iteratedFDeriv_comp_const_smul s
    (unitChargeField_contDiff.of_le (by simp))] at hder
  have heq : ‖F x‖ = s^2 * (s^n * ‖F (s • x)‖) := by
    change ‖iteratedFDeriv ℝ n unitChargeField x‖ = _
    rw [hder,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hs.le n)]
  have hprod : s^n * ‖F (s • x)‖ ≤ K :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs')).trans (hbound _ he.le)
  have hscale : (1+‖x‖^2)*s^2 ≤ 10 := by
    dsimp [s]; rw [div_pow]
    field_simp; nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (by positivity : 0 ≤ ‖x‖+3)]
  rw [heq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (mul_le_mul_of_nonneg_right hscale hK0)

theorem memLp_two_of_quadratic_decay {W : Type*} [NormedAddCommGroup W] {F : Vec → W}
    (hf : Continuous F) {C : ℝ} (h : ∀ x, (1+‖x‖^2)*‖F x‖ ≤ C) :
    MemLp F 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Vec) (μ := volume)
    (r := 4) (by norm_num)
  have he (x : Vec) : (1+‖x‖^2)^(-(4:ℝ)/2) = ((1+‖x‖^2)^2)⁻¹ := by
    rw [show -(4:ℝ)/2 = -(2:ℝ) by norm_num,Real.rpow_neg (by positivity)]; norm_num
  simp only [he] at hi
  apply (hi.const_mul (C^2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖‖F x‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  rw [← mul_pow, mul_comm ‖F x‖]
  exact pow_le_pow_left₀ (by positivity) (h x) 2

theorem unitChargeField_derivatives_memLp (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n unitChargeField) 2 volume := by
  obtain ⟨C,_,h⟩ := field_derivatives_decay n
  exact memLp_two_of_quadratic_decay (unitChargeField_contDiff.continuous_iteratedFDeriv (by simp)) h

theorem unitChargeField_memLp : MemLp unitChargeField 2 volume := by
  obtain ⟨C,_,h⟩ := field_derivatives_decay 0
  exact memLp_two_of_quadratic_decay unitChargeField_contDiff.continuous
    (fun x => by simpa [norm_iteratedFDeriv_zero] using h x)

theorem unitChargeField_boundedSmooth : BoundedSmooth unitChargeField := by
  refine ⟨unitChargeField_contDiff,?_⟩
  intro n
  obtain ⟨C,_,h⟩ := field_derivatives_decay n
  exact ⟨C,fun x => (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg ‖x‖])).trans (h x)⟩

end ProofGraph.RVMTails
