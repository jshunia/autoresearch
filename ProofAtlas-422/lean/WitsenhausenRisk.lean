import WitsenhausenBayes

/-! Static reduction, exact optimality of the second controller, and Fatou's
inequality for varying first controllers. All costs take values in [0, ∞]. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

abbrev noise := gaussianReal 0 1

def loss (k : ℝ) (T d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  k * (T p.1 - p.1)^2 + (T p.1 - d (T p.1 + p.2))^2

def J (μ : Measure ℝ) (k : ℝ) (T d : ℝ → ℝ) :=
  ∫⁻ p, ENNReal.ofReal (loss k T d p) ∂(μ.prod noise)

def score (μ : Measure ℝ) (k : ℝ) (T : ℝ → ℝ) :=
  J μ k T (bayes μ T)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T d : ℝ → ℝ} {k : ℝ}

theorem loss_meas (k : ℝ) (hT : Measurable T) (hd : Measurable d) :
    Measurable (loss k T d) := by unfold loss; fun_prop

theorem loss_nonneg (hk : 0 ≤ k) (T d : ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ loss k T d p := by unfold loss; positivity

theorem posterior_quadratic (hT : Measurable T) (y a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (w (T x) y * (T x - a)^2) ∂μ) =
    ENNReal.ofReal ((∫ x, T x ^ 2 * w (T x) y ∂μ) -
      2*a*(∫ x, T x * w (T x) y ∂μ) + a^2*(∫ x, w (T x) y ∂μ)) := by
  have ha : Integrable (fun x => T x ^ 2 * w (T x) y - 2*a*(T x * w (T x) y)) μ :=
    (int_wtt (μ := μ) hT y).sub ((int_wt hT y).const_mul (2*a))
  have hb := (int_w (μ := μ) hT y).const_mul (a^2)
  have he : (fun x => w (T x) y * (T x - a)^2) =
      fun x => (T x ^ 2 * w (T x) y - 2*a*(T x * w (T x) y)) + a^2*w (T x) y := by
    funext x; ring
  have hi : Integrable (fun x => w (T x) y * (T x - a)^2) μ := by
    rw [he]; exact ha.add hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (w_pos (T x) y).le (sq_nonneg _))]
  rw [he, integral_add ha hb, integral_sub (int_wtt hT y) ((int_wt hT y).const_mul (2*a)),
    integral_const_mul, integral_const_mul]

theorem posterior_optimal (hT : Measurable T) (y a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (w (T x) y * (T x - bayes μ T y)^2) ∂μ) ≤
    ∫⁻ x, ENNReal.ofReal (w (T x) y * (T x - a)^2) ∂μ := by
  rw [posterior_quadratic hT, posterior_quadratic hT]
  apply ENNReal.ofReal_le_ofReal
  have hm := mass_pos (μ := μ) hT y
  have he : bayes μ T y * (∫ x, w (T x) y ∂μ) = ∫ x, T x * w (T x) y ∂μ :=
    div_mul_cancel₀ _ hm.ne'
  rw [← he]
  linarith only [mul_nonneg (sq_nonneg (a - bayes μ T y)) hm.le]

theorem observation_integral (hd : Measurable d) (t : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((t - d (t + z))^2) ∂noise) =
    ∫⁻ y, ENNReal.ofReal (w t y * (t - d y)^2) := by
  have hg : Measurable (fun y => ENNReal.ofReal ((t - d y)^2)) := by fun_prop
  unfold noise
  rw [← lintegral_map hg (show Measurable (fun z : ℝ => t + z) by fun_prop), gaussianReal_map_const_add,
    zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  apply lintegral_congr
  intro y
  exact (ENNReal.ofReal_mul (w_pos t y).le).symm

theorem static_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (hk : 0 ≤ k)
    (hT : Measurable T) (hd : Measurable d) :
    J μ k T d = (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (k*(T p.1 - p.1)^2) ∂μ.prod noise) +
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (w (T x) y * (T x - d y)^2) ∂μ := by
  unfold J loss
  simp_rw [ENNReal.ofReal_add (mul_nonneg hk (sq_nonneg _)) (sq_nonneg _)]
  rw [lintegral_add_left (by fun_prop)]
  congr 1
  rw [lintegral_prod _ (by fun_prop)]
  simp only [observation_integral hd]
  exact lintegral_lintegral_swap (by
    simp only [w, gaussianPDFReal]
    fun_prop)

theorem score_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hk : 0 ≤ k)
    (hT : Measurable T) (hd : Measurable d) :
    score μ k T ≤ J μ k T d := by
  unfold score
  rw [static_cost μ hk hT (bayes_continuous μ hT).measurable, static_cost μ hk hT hd]
  exact add_le_add le_rfl (lintegral_mono fun y => posterior_optimal hT y (d y))

theorem score_fatou (k : ℝ) {S : ℕ → ℝ → ℝ} (hS : ∀ n, Measurable (S n))
    (hT : Measurable T) (hst : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (T x))) :
    score μ k T ≤ liminf (fun n => score μ k (S n)) atTop := by
  unfold score J
  refine le_trans ?_ (lintegral_liminf_le (fun n =>
    (loss_meas k (hS n) (bayes_continuous μ (hS n)).measurable).ennreal_ofReal))
  apply lintegral_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hst] with p hp
  have hb := bayes_tendsto hS hT hst (hp.add_const p.2)
  exact (ENNReal.tendsto_ofReal ((((hp.sub_const p.1).pow 2).const_mul k).add
    ((hp.sub hb).pow 2))).liminf_eq.ge

end ProofGraph.Witsenhausen
