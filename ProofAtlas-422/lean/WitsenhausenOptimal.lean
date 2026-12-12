import ProofAtlasControlAndEnergies
import WitsenhausenValue
import WitsenhausenBounds

/-! Exact optimal controls for the pinned Witsenhausen predicate. The costs
and policies use only rational menus, Gaussian integrals and prescribed limits.
The main attainment theorem works for any atomless, full-support probability
on the line with finite second moment. The zero-variance case is separate. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

open ProofGraph.ControlAndEnergies

def sequence (μ : Measure ℝ) (k : ℝ) := sample (costs μ k) (policy k)
def first (μ : Measure ℝ) (k : ℝ) := lower (sequence μ k)

def answer : ControlAnswer := fun k σ =>
  if σ = 0 then (fun _ => 0, fun _ => 0, 0)
  else
    let μ := gaussianReal 0 (σ^2)
    let T := first μ k
    (fun x => T x - x, fun y => -bayes μ T y, (value μ k).toReal)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℝ}

theorem sequence_mono (μ : Measure ℝ) (hk : 0 < k) (n : ℕ) :
    Monotone (sequence μ k n) :=
  policy_mono hk (pick (costs μ k) (tests (policy k)) n)

theorem sequence_bounded [μ.IsOpenPosMeasure] (hX : Integrable (fun x => x^2) μ)
    (hk : 0 < k) : ∀ x, boundedAt (sequence μ k) x :=
  bounded_states hX hk (sequence_mono μ hk)
    (ENNReal.add_ne_top.mpr ⟨value_ne_top hX hk, ENNReal.one_ne_top⟩)
    (pick_bounded (c := costs μ k) (value_ne_top hX hk) (tests (policy k)))

theorem first_mono [μ.IsOpenPosMeasure] (hX : Integrable (fun x => x^2) μ)
    (hk : 0 < k) : Monotone (first μ k) :=
  lower_mono (sequence_mono μ hk) (sequence_bounded hX hk)

theorem first_limit [μ.IsOpenPosMeasure] [NullSingletonClass μ]
    (hX : Integrable (fun x => x^2) μ) (hk : 0 < k) :
    ∀ᵐ x ∂μ, Tendsto (fun n => sequence μ k n x) atTop (𝓝 (first μ k x)) :=
  sample_ae μ (c := costs μ k) (value_ne_top hX hk) (policy_mono hk) (sequence_bounded hX hk)

theorem attain [μ.IsOpenPosMeasure] [NullSingletonClass μ]
    (hX : Integrable (fun x => x^2) μ) (hk : 0 < k) :
    score μ k (first μ k) = value μ k := by
  have hm := (first_mono hX hk).measurable
  have ht : Tendsto (fun n => score μ k (sequence μ k n)) atTop (𝓝 (value μ k)) :=
    pick_limit (c := costs μ k) (value_ne_top hX hk) (tests (policy k))
  apply le_antisymm
  · exact (score_fatou k (fun n => (sequence_mono μ hk n).measurable) hm
      (first_limit hX hk)).trans_eq ht.liminf_eq
  · exact value_le hX hk hm (bayes_continuous μ hm).measurable

theorem control_cost (k : ℝ) (σ : ℝ≥0) (u v : ℝ → ℝ) :
    controlCost k σ u v =
    J (gaussianReal 0 (σ^2)) k (fun x => x + u x) (fun y => -v y) := by
  unfold controlCost J loss
  simp only [add_sub_cancel_left, sub_neg_eq_add]

theorem control_zero (k : ℝ) :
    controlCost k 0 (fun _ => 0) (fun _ => 0) = 0 := by
  unfold controlCost
  simp only [zero_pow (by decide : 2 ≠ 0), gaussianReal_zero_var]
  rw [lintegral_prod _ (by fun_prop)]
  simp

/-- The exact native statement, including arbitrary measurable competitors. -/
theorem optimal_answer : ProofGraph.ControlAndEnergies.optimalControl answer := by
  intro k hk σ
  by_cases hσ : σ = 0
  · subst σ
    simp only [answer, if_true]
    exact ⟨measurable_const, measurable_const, le_rfl,
      by rw [control_zero, ENNReal.ofReal_zero],
      fun _ _ _ _ => by rw [ENNReal.ofReal_zero]; exact bot_le⟩
  simp only [answer, if_neg hσ]
  let μ := gaussianReal 0 (σ^2)
  have hne := pow_ne_zero 2 hσ
  haveI : μ.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 hne).isOpenPosMeasure
  haveI : NullSingletonClass μ := nullSingletonClass_gaussianReal hne
  have hX : Integrable (fun x => x^2) μ := source_sq _
  have hm := (first_mono hX hk).measurable
  have hb := (bayes_continuous μ hm).measurable
  have hv := ENNReal.ofReal_toReal (value_ne_top hX hk)
  refine ⟨hm.sub measurable_id, hb.neg, ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [control_cost, hv]
    simp only [add_sub_cancel, neg_neg]
    exact attain hX hk
  · intro u v hu hv'
    rw [control_cost, hv]
    exact value_le hX hk (measurable_id.add hu) hv'.neg

end ProofGraph.Witsenhausen
