import ElementaryRH.RealKernel.Poisson

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Topology

namespace ElementaryRH
variable {f g : ℝ → ℂ} {C M : ℝ}

theorem damp_pair (hg : Integrable g) {n : ℝ} (hn : 0 < n) (y : ℝ) :
    (∫ t, damping n⁻¹ t * (phase t (-y) * 𝓕 g t)) =
    ∫ x, (n * pois (n*(y-x))) • g x := by
  let H (t x : ℝ) := (phase t (-y) * phase x t) * (damping n⁻¹ t * g x)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply ((damping_int (inv_pos.mpr hn)).mul_prod hg).bdd_mul (c:=1)
    · unfold phase; fun_prop
    · exact Eventually.of_forall fun x => by simp
  calc
    _ = ∫ t, ∫ x, H t x := by
      congr 1
      funext t
      rw [ft_eq,← integral_const_mul,← integral_const_mul]
      congr 1
      funext x
      unfold H
      ring
    _ = ∫ x, ∫ t, H t x := integral_integral_swap hi
    _ = _ := by
      congr 1
      funext x
      rw [Complex.real_smul,show y-x = -(x-y) by ring,← ft_damping hn, ft_eq,
        ← integral_mul_const]
      congr 1
      funext t
      have eq : phase t (-y) * phase x t = phase t (x-y) := by
        rw [phase,phase,phase,← Complex.exp_add]
        push_cast
        congr 1
        ring
      unfold H
      rw [eq,mul_assoc]

theorem real_inversion (hg : Integrable g) (gc : Continuous g)
    (gi : Integrable (𝓕 g)) (y : ℝ) : 𝓕 (𝓕 g) (-y) = g y := by
  have t : Tendsto (fun n : ℝ => ∫ t, damping n⁻¹ t * (phase t (-y) * 𝓕 g t))
      atTop (𝓝 (𝓕 (𝓕 g) (-y))) := by
    rw [ft_eq]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖𝓕 g t‖)
    · refine Eventually.of_forall fun n => ?_
      apply AEStronglyMeasurable.mul _ (phase_int gi _).aestronglyMeasurable
      unfold damping; fun_prop
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
      exact Eventually.of_forall fun t => by
        rw [norm_mul,norm_mul,norm_phase,one_mul,damping,Complex.norm_real,Real.norm_of_nonneg
          (exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by simp [hn.le]) (abs_nonneg _)))
    · exact gi.norm
    · refine Eventually.of_forall fun t => ?_
      have hd : Tendsto (fun n : ℝ => damping n⁻¹ t) atTop (𝓝 1) := by
        simpa only [damping,Function.comp_def,neg_zero,zero_mul,exp_zero,Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
          ((tendsto_inv_atTop_zero (𝕜:=ℝ)).neg.mul_const |t|))
      simpa using hd.mul_const (phase t (-y) * 𝓕 g t)
  have s := tendsto_integral_comp_smul_smul_of_integrable' pois_nonneg pois_mass
    pois_tail hg (gc.continuousAt (x:=y))
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at s
  apply tendsto_nhds_unique t
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  exact (damp_pair hg hn y).symm

theorem ft_product_real (hf : Integrable f) (hg : Integrable g) (gc : Continuous g)
    (gi : Integrable (𝓕 g)) (ξ : ℝ) :
    𝓕 (fun x => g x * f x) ξ = ∫ t, 𝓕 g t * 𝓕 f (ξ-t) := by
  have inv (x : ℝ) : g x = ∫ t, phase t (-x) * 𝓕 g t := by
    rw [← ft_eq, real_inversion hg gc gi]
  let H (x t : ℝ) := (phase x ξ * phase t (-x)) * (f x * 𝓕 g t)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (hf.mul_prod gi).bdd_mul (c:=1)
    · unfold phase; fun_prop
    · exact Eventually.of_forall fun x => by simp
  rw [ft_eq]
  calc
    _ = ∫ x, ∫ t, H x t := by
      congr 1
      funext x
      rw [inv x, ← integral_mul_const, ← integral_const_mul]
      congr 1
      funext t
      unfold H
      ring
    _ = ∫ t, ∫ x, H x t := integral_integral_swap hi
    _ = _ := by
      congr 1
      funext t
      rw [ft_eq f,← integral_const_mul]
      congr 1
      funext x
      unfold H
      rw [phase_pair]
      ring

theorem Multiplier.apply_real (hg : Multiplier g C) (hf : Integrable f)
    (hm : 0 ≤ M) (h : ∀ ξ, ‖𝓕 f ξ‖ ≤ M) (ξ : ℝ) :
    ‖𝓕 (fun x => g x * f x) ξ‖ ≤ C * M := by
  rw [ft_product_real hf hg.int hg.cont hg.fourier]
  refine (norm_integral_le_of_norm_le (hg.fourier.norm.mul_const M) ?_).trans ?_
  · exact Eventually.of_forall fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hg.bound hm

end ElementaryRH
