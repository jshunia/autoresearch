import WitsenhausenRisk

/-! Integrating first over the observation noise changes the two-control
problem to a scalar conditional cost. It is continuous in the output level
for each bounded continuous decoder. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

def risk (d : ℝ → ℝ) (t : ℝ) : ℝ := ∫ z, (t - d (t + z))^2 ∂noise

def row (k : ℝ) (d : ℝ → ℝ) (x t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (k * (t - x)^2 + risk d t)

variable {T d : ℝ → ℝ} {k B : ℝ}

theorem risk_nonneg (d : ℝ → ℝ) (t : ℝ) : 0 ≤ risk d t :=
  integral_nonneg fun _ => sq_nonneg _

theorem risk_bound (hb : ∀ y, |d y| ≤ B) (t z : ℝ) :
    ‖(t - d (t + z))^2‖ ≤ 2*t^2 + 2*B^2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hx : d (t+z) ^ 2 ≤ B ^ 2 := sq_le_sq.mpr ((hb _).trans (le_abs_self _))
  nlinarith only [hx, sq_nonneg (t + d (t + z))]

theorem int_risk (hd : Measurable d) (hb : ∀ y, |d y| ≤ B) (t : ℝ) :
    Integrable (fun z => (t - d (t + z))^2) noise :=
  Integrable.mono' (integrable_const (2*t^2+2*B^2))
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ (risk_bound hb t))

theorem risk_continuous (hd : Continuous d) (hb : ∀ y, |d y| ≤ B) :
    Continuous (risk d) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ht
  unfold risk
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*t^2 + 2*B^2 + 1)
    (Eventually.of_forall fun n => (int_risk hd.measurable hb (a n)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · have h : ∀ᶠ n in atTop, 2*(a n)^2 + 2*B^2 < 2*t^2 + 2*B^2 + 1 :=
      (((ht.pow 2).const_mul 2).add_const _).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h] with n hn
    exact ae_of_all _ fun z => (risk_bound hb _ z).trans hn.le
  · exact ae_of_all _ fun z => (ht.sub ((hd.tendsto _).comp (ht.add_const z))).pow 2

theorem row_continuous (k x : ℝ) (hd : Continuous d) (hb : ∀ y, |d y| ≤ B) :
    Continuous (row k d x) := by
  have hr := risk_continuous hd hb
  unfold row
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

theorem row_integral (hk : 0 ≤ k) (hd : Measurable d) (hb : ∀ y, |d y| ≤ B) (x t : ℝ) :
    (∫⁻ z, ENNReal.ofReal (k * (t - x)^2 + (t - d (t + z))^2) ∂noise) = row k d x t := by
  have hi : Integrable (fun z => k * (t - x)^2 + (t - d (t + z))^2) noise :=
    (integrable_const _).add (int_risk hd hb t)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
    add_nonneg (mul_nonneg hk (sq_nonneg _)) (sq_nonneg _)),
    integral_add (integrable_const _) (int_risk hd hb t), integral_const]
  simp [row, risk]

theorem J_eq_rows (μ : Measure ℝ) (hk : 0 ≤ k) (hT : Measurable T)
    (hd : Measurable d) (hb : ∀ y, |d y| ≤ B) :
    J μ k T d = ∫⁻ x, row k d x (T x) ∂μ := by
  unfold J
  rw [lintegral_prod _ (loss_meas k hT hd).ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x => row_integral hk hd hb x (T x)

theorem row_zero_finite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : Integrable (fun x => x^2) μ) (hk : 0 ≤ k) (d : ℝ → ℝ) :
    (∫⁻ x, row k d x 0 ∂μ) ≠ ∞ := by
  have hi : Integrable (fun x => k * (0 - x)^2 + risk d 0) μ := by
    simp only [zero_sub, neg_sq]
    exact (hX.const_mul _).add (integrable_const _)
  unfold row
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
    add_nonneg (mul_nonneg hk (sq_nonneg _)) (risk_nonneg _ _))]
  exact ENNReal.ofReal_ne_top

end ProofGraph.Witsenhausen
