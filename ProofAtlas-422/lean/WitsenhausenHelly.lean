import WitsenhausenCuts

/-! Rational comparisons suffice to pick an almost surely convergent
minimizing sequence of monotone functions. No uniqueness is required. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

def tests (U : ℕ → ℝ → ℝ) (j : ℕ) : Set ℕ :=
  let p := (Encodable.decode j : Option (ℚ × ℚ)).getD (0,0)
  {i | U i p.1 ≤ p.2}

def sample (c : ℕ → ℝ≥0∞) (U : ℕ → ℝ → ℝ) (n : ℕ) := U (pick c (tests U) n)

def lower (S : ℕ → ℝ → ℝ) (x : ℝ) := liminf (fun n => S n x) atTop

def boundedAt (S : ℕ → ℝ → ℝ) (x : ℝ) : Prop :=
  atTop.IsBoundedUnder (· ≤ ·) (fun n => S n x) ∧
  atTop.IsBoundedUnder (· ≥ ·) (fun n => S n x)

variable {c : ℕ → ℝ≥0∞} {U S : ℕ → ℝ → ℝ}

theorem sample_decides (hc : (⨅ i, c i) ≠ ∞) (U : ℕ → ℝ → ℝ) (q r : ℚ) :
    (∀ᶠ n in atTop, sample c U n q ≤ r) ∨ (∀ᶠ n in atTop, ¬sample c U n q ≤ r) := by
  have ht : tests U (Encodable.encode (q,r)) = {i | U i q ≤ r} := by simp [tests]
  have hs := pick_decides hc (tests U) (Encodable.encode (q,r))
  rw [ht] at hs
  exact hs

theorem lower_mono (hm : ∀ n, Monotone (S n)) (hb : ∀ x, boundedAt S x) :
    Monotone (lower S) :=
  fun x y h => liminf_le_liminf (Eventually.of_forall fun n => hm n h)
    (hb x).2 (hb y).1.isCoboundedUnder_ge

theorem sample_no_gap (hc : (⨅ i, c i) ≠ ∞)
    (q : ℚ) (hb : boundedAt (sample c U) q) :
    limsup (fun n => sample c U n q) atTop ≤ lower (sample c U) q := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
  rcases sample_decides hc U q r with hle | hgt
  · exact hr'.not_ge (limsup_le_of_le hb.2.isCoboundedUnder_le hle)
  · exact hr.not_ge (le_liminf_of_le hb.1.isCoboundedUnder_ge
      (hgt.mono fun _ h' => (not_le.mp h').le))

theorem sample_converges (hc : (⨅ i, c i) ≠ ∞) (hm : ∀ n, Monotone (U n))
    (hb : ∀ x, boundedAt (sample c U) x) {x : ℝ}
    (hx : ContinuousAt (lower (sample c U)) x) :
    Tendsto (fun n => sample c U n x) atTop (𝓝 (lower (sample c U) x)) := by
  refine tendsto_of_le_liminf_of_limsup_le le_rfl ?_ (hb x).1 (hb x).2
  obtain ⟨q, -, hxq, hq⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  apply ge_of_tendsto' (hx.tendsto.comp hq)
  intro j
  apply le_trans _ (sample_no_gap hc (q j) (hb (q j)))
  exact limsup_le_limsup (Eventually.of_forall fun n => hm (pick c (tests U) n) (hxq j).le)
    (hb x).2.isCoboundedUnder_le (hb (q j)).1

theorem sample_ae (μ : Measure ℝ) [NullSingletonClass μ] (hc : (⨅ i, c i) ≠ ∞)
    (hm : ∀ n, Monotone (U n)) (hb : ∀ x, boundedAt (sample c U) x) :
    ∀ᵐ x ∂μ, Tendsto (fun n => sample c U n x) atTop (𝓝 (lower (sample c U) x)) := by
  have hlo := lower_mono (fun n => hm (pick c (tests U) n)) hb
  filter_upwards [hlo.countable_not_continuousAt.ae_notMem μ] with x hx
  exact sample_converges hc hm hb (not_not.mp hx)

end ProofGraph.Witsenhausen
