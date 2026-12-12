import WitsenhausenTruncation
import WitsenhausenHelly

/-! Uniform cost bounds give pointwise bounds on every monotone state
when the source assigns positive mass to every open interval. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

def energy (μ : Measure ℝ) (T : ℝ → ℝ) :=
  ∫⁻ x, ENNReal.ofReal ((T x)^2) ∂μ

variable {μ : Measure ℝ} {T d : ℝ → ℝ} {k : ℝ} {C : ℝ≥0∞}

theorem energy_source (hX : Integrable (fun x => x^2) μ) : energy μ id ≠ ∞ := by
  simp only [energy, id_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hX (ae_of_all _ fun x => sq_nonneg x)]
  exact ENNReal.ofReal_ne_top

theorem energy_bound (μ : Measure ℝ) (hk : 0 < k) (hT : Measurable T) (d : ℝ → ℝ) :
    energy μ T ≤ ENNReal.ofReal 2 * energy μ id + ENNReal.ofReal (2 / k) * J μ k T d := by
  have hf : MeasurePreserving Prod.fst (μ.prod noise) μ := measurePreserving_fst
  have hg : Measurable (fun x => ENNReal.ofReal (T x ^ 2)) := by fun_prop
  have hh : Measurable (fun x : ℝ => ENNReal.ofReal (id x ^ 2)) := by fun_prop
  unfold energy J
  rw [← hf.lintegral_comp hg, ← hf.lintegral_comp hh,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal (2 / k)) _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (by fun_prop)]
  apply lintegral_mono
  intro p
  have h := ENNReal.ofReal_le_ofReal (state_sq_le hk T d p)
  rwa [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (loss_nonneg hk.le T d p)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul (by positivity : 0 ≤ 2/k)] at h

theorem energy_local (hT : Measurable T) (hc : C ≠ ∞) (he : energy μ T ≤ C)
    {A : Set ℝ} (ha : μ A ≠ 0) {u : ℝ} (hu : ∀ y ∈ A, u^2 ≤ T y ^ 2) :
    u ≤ Real.sqrt (C / μ A).toReal := by
  apply Real.le_sqrt_of_sq_le
  rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hc ha),
    ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inr hc), ← setLIntegral_const]
  refine le_trans ?_ ((setLIntegral_le_lintegral A _).trans he)
  exact setLIntegral_mono (by fun_prop) fun y hy => ENNReal.ofReal_le_ofReal (hu y hy)

theorem energy_upper (hm : Monotone T) (hc : C ≠ ∞) (he : energy μ T ≤ C)
    {x : ℝ} (ha : μ (Ioi x) ≠ 0) : T x ≤ Real.sqrt (C / μ (Ioi x)).toReal := by
  rcases le_total (T x) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  exact energy_local hm.measurable hc he ha fun _ hy => pow_le_pow_left₀ h (hm hy.le) 2

theorem energy_lower (hm : Monotone T) (hc : C ≠ ∞) (he : energy μ T ≤ C)
    {x : ℝ} (ha : μ (Iio x) ≠ 0) : -Real.sqrt (C / μ (Iio x)).toReal ≤ T x := by
  rw [neg_le]
  rcases le_total (-T x) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  refine energy_local hm.measurable hc he ha fun y hy => ?_
  simpa using pow_le_pow_left₀ h (neg_le_neg (hm hy.le)) 2

theorem bounded_states [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hX : Integrable (fun x => x^2) μ) (hk : 0 < k) {S : ℕ → ℝ → ℝ}
    (hm : ∀ n, Monotone (S n)) (hc : C ≠ ∞) (hs : ∀ n, score μ k (S n) ≤ C) :
    ∀ x, boundedAt S x := by
  let D := ENNReal.ofReal 2 * energy μ id + ENNReal.ofReal (2 / k) * C
  have hd : D ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (energy_source hX),
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc⟩
  have he : ∀ n, energy μ (S n) ≤ D := fun n =>
    (energy_bound μ hk (hm n).measurable (bayes μ (S n))).trans
      (add_le_add le_rfl (mul_le_mul_right (hs n) _))
  exact fun x => ⟨isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
    energy_upper (hm n) hd (he n) (μ.measure_Ioi_pos x).ne'),
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
    energy_lower (hm n) hd (he n) (μ.measure_Iio_pos x).ne')⟩

end ProofGraph.Witsenhausen
