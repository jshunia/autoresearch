import WitsenhausenRisk

/-! Bounded continuous second-stage policies suffice for comparison. This
stage uses only the second moment of the source and the positive effort price. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

def clip (n : ℕ) (d : ℝ → ℝ) (y : ℝ) : ℝ := max (-(n : ℝ)) (min n (d y))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T d : ℝ → ℝ} {k : ℝ}

theorem source_sq (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq

omit [IsProbabilityMeasure μ] in
theorem int_loss (hk : 0 ≤ k) (hT : Measurable T) (hd : Measurable d)
    (hj : J μ k T d ≠ ∞) : Integrable (loss k T d) (μ.prod noise) :=
  ⟨(loss_meas k hT hd).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (loss_nonneg hk T d))).mpr (lt_top_iff_ne_top.mpr hj)⟩

theorem state_sq_le (hk : 0 < k) (T d : ℝ → ℝ) (p : ℝ × ℝ) :
    T p.1 ^ 2 ≤ 2 * p.1 ^ 2 + (2/k) * loss k T d p := by
  unfold loss
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hk]
  nlinarith only [mul_nonneg hk.le (sq_nonneg (T p.1 - 2 * p.1)),
    sq_nonneg (T p.1 - d (T p.1 + p.2))]

omit [IsProbabilityMeasure μ] in
theorem int_state (hX : Integrable (fun x => x^2) μ) (hk : 0 < k)
    (hT : Measurable T) (hd : Measurable d) (hj : J μ k T d ≠ ∞) :
    Integrable (fun p : ℝ × ℝ => T p.1 ^ 2) (μ.prod noise) := by
  refine Integrable.mono' (((hX.comp_fst noise).const_mul 2).add
    ((int_loss hk.le hT hd hj).const_mul (2/k))) (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  exact ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact state_sq_le hk T d p

theorem clip_le (n : ℕ) (d : ℝ → ℝ) (y : ℝ) : |clip n d y| ≤ n := by
  rw [abs_le]; unfold clip
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

theorem clip_continuous (n : ℕ) (hd : Continuous d) : Continuous (clip n d) := by
  unfold clip; fun_prop

theorem clip_contracts (n : ℕ) (d : ℝ → ℝ) (y : ℝ) : |clip n d y| ≤ |d y| := by
  rw [abs_le]
  unfold clip
  have h : (0 : ℝ) ≤ n := by positivity
  exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (d y)]) (neg_abs_le _)),
    max_le (by linarith [abs_nonneg (d y)]) ((min_le_right _ _).trans (le_abs_self _))⟩

theorem clip_eq (d : ℝ → ℝ) (y : ℝ) : ∀ᶠ n in atTop, clip n d y = d y := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |d y|)] with n hn
  exact max_eq_right (show -(n:ℝ) ≤ min (n:ℝ) (d y) from le_min
    (by linarith [abs_nonneg (d y)]) (abs_le.mp hn).1) |>.trans (min_eq_right (abs_le.mp hn).2)

theorem clip_loss_le (hk : 0 ≤ k) (T d : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    loss k T (clip n d) p ≤ 6 * T p.1 ^ 2 + 4 * loss k T d p := by
  unfold loss
  let y := T p.1 + p.2
  have hc : (clip n d y)^2 ≤ (d y)^2 := sq_le_sq.mpr (clip_contracts n d y)
  nlinarith only [hc, sq_nonneg (T p.1 + clip n d y), sq_nonneg (2 * T p.1 - d y),
    mul_nonneg hk (sq_nonneg (T p.1 - p.1))]

omit [IsProbabilityMeasure μ] in
theorem clip_cost (hX : Integrable (fun x => x^2) μ) (hk : 0 < k)
    (hT : Measurable T) (hd : Continuous d) (hj : J μ k T d ≠ ∞) :
    Tendsto (fun n => J μ k T (clip n d)) atTop (𝓝 (J μ k T d)) := by
  unfold J
  have hb : Integrable (fun p : ℝ × ℝ => 6 * T p.1 ^ 2 + 4 * loss k T d p) (μ.prod noise) :=
    ((int_state hX hk hT hd.measurable hj).const_mul 6).add
      ((int_loss hk.le hT hd.measurable hj).const_mul 4)
  refine tendsto_lintegral_of_dominated_convergence
    (fun p => ENNReal.ofReal (6 * T p.1 ^ 2 + 4 * loss k T d p))
    (fun n => (loss_meas k hT (clip_continuous n hd).measurable).ennreal_ofReal)
    (fun n => ae_of_all _ fun p => ENNReal.ofReal_le_ofReal (clip_loss_le hk.le T d n p)) ?_ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal hb (ae_of_all _ fun p =>
      add_nonneg (by positivity) (mul_nonneg (by norm_num) (loss_nonneg hk.le T d p)))]
    exact ENNReal.ofReal_ne_top
  · refine ae_of_all _ fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [clip_eq d (T p.1 + p.2)] with n hn
    simp only [loss, hn]

theorem le_of_bounded (hX : Integrable (fun x => x^2) μ) (hk : 0 < k)
    {V : ℝ≥0∞}
    (h : ∀ f g : ℝ → ℝ, Measurable f → Continuous g → ∀ B : ℝ, (∀ y, |g y| ≤ B) →
      V ≤ J μ k f g) (hT : Measurable T) (hd : Measurable d) : V ≤ J μ k T d := by
  apply le_trans _ (score_le μ hk.le hT hd)
  by_cases hj : score μ k T = ∞
  · rw [hj]; exact le_top
  have hb := bayes_continuous μ hT
  exact ge_of_tendsto (clip_cost hX hk hT hb hj) (Eventually.of_forall fun n =>
    h T _ hT (clip_continuous n hb) n (clip_le n _))

end ProofGraph.Witsenhausen
