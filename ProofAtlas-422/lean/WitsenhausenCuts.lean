import Mathlib

/-! A canonical minimizing sequence for countably many costs.
Given countably many binary tests, each test result becomes constant.
All choices are specified by comparisons and least natural numbers. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

open scoped Classical

def viable (c : ℕ → ℝ≥0∞) (S : Set ℕ) : Prop :=
  ∀ a : ℝ≥0∞, (⨅ i, c i) < a → ∃ i ∈ S, c i < a

def narrow (c : ℕ → ℝ≥0∞) (S A : Set ℕ) : Set ℕ :=
  if viable c (S ∩ A) then S ∩ A else S \ A

def cuts (c : ℕ → ℝ≥0∞) (A : ℕ → Set ℕ) (n : ℕ) : Set ℕ :=
  Nat.rec (motive := fun _ => Set ℕ) univ (fun j S => narrow c S (A j)) n

def slack (n : ℕ) := ENNReal.ofReal (1 / ((n:ℝ) + 1))

def pick (c : ℕ → ℝ≥0∞) (A : ℕ → Set ℕ) (n : ℕ) : ℕ :=
  sInf {i | i ∈ cuts c A n ∧ c i < (⨅ j, c j) + slack n}

variable {c : ℕ → ℝ≥0∞} {S : Set ℕ}

theorem viable_univ (c : ℕ → ℝ≥0∞) : viable c univ := by
  intro a ha
  obtain ⟨i,hi⟩ := iInf_lt_iff.mp ha
  exact ⟨i,mem_univ _,hi⟩

theorem viable_narrow (hs : viable c S) (A : Set ℕ) : viable c (narrow c S A) := by
  unfold narrow
  split
  · assumption
  rename_i h
  unfold viable at h
  push Not at h
  obtain ⟨b,hb,he⟩ := h
  intro a ha
  obtain ⟨i,hi,hle⟩ := hs (min a b) (lt_min ha hb)
  exact ⟨i, ⟨hi,fun hA => (lt_min_iff.mp hle).2.not_ge (he i ⟨hi,hA⟩)⟩,
    (lt_min_iff.mp hle).1⟩

theorem viable_cuts (c : ℕ → ℝ≥0∞) (A : ℕ → Set ℕ) (n : ℕ) : viable c (cuts c A n) := by
  induction n with
  | zero => exact viable_univ c
  | succ n ih => exact viable_narrow ih (A n)

theorem cuts_anti (c : ℕ → ℝ≥0∞) (A : ℕ → Set ℕ) : Antitone (cuts c A) := by
  refine antitone_nat_of_succ_le fun n => ?_
  change narrow c (cuts c A n) (A n) ⊆ cuts c A n
  unfold narrow
  split
  · exact inter_subset_left
  · exact sdiff_subset

theorem slack_pos (n : ℕ) : 0 < slack n := ENNReal.ofReal_pos.mpr (by positivity)

theorem slack_le (n : ℕ) : slack n ≤ 1 := by
  unfold slack
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem slack_limit : Tendsto slack atTop (𝓝 0) := by
  unfold slack
  simpa only [ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem pick_spec (hc : (⨅ i, c i) ≠ ∞) (A : ℕ → Set ℕ) (n : ℕ) :
    pick c A n ∈ cuts c A n ∧ c (pick c A n) < (⨅ i, c i) + slack n := by
  apply Nat.sInf_mem (s := {i | i ∈ cuts c A n ∧ c i < (⨅ j, c j) + slack n})
  exact viable_cuts c A n _ (ENNReal.lt_add_right hc (slack_pos n).ne')

theorem pick_limit (hc : (⨅ i, c i) ≠ ∞) (A : ℕ → Set ℕ) :
    Tendsto (fun n => c (pick c A n)) atTop (𝓝 (⨅ i, c i)) := by
  have hi : Tendsto (fun n => (⨅ i, c i) + slack n) atTop (𝓝 (⨅ i, c i)) := by
    simpa only [add_zero] using slack_limit.const_add (⨅ i, c i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => iInf_le c (pick c A n)) (fun n => (pick_spec hc A n).2.le)

theorem pick_bounded (hc : (⨅ i, c i) ≠ ∞) (A : ℕ → Set ℕ) (n : ℕ) :
    c (pick c A n) ≤ (⨅ i, c i) + 1 :=
  (pick_spec hc A n).2.le.trans (add_le_add le_rfl (slack_le n))

theorem pick_decides (hc : (⨅ i, c i) ≠ ∞) (A : ℕ → Set ℕ) (j : ℕ) :
    (∀ᶠ n in atTop, pick c A n ∈ A j) ∨ (∀ᶠ n in atTop, pick c A n ∉ A j) := by
  have h : ∀ᶠ n in atTop, pick c A n ∈ narrow c (cuts c A j) (A j) := by
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    exact cuts_anti c A hn (pick_spec hc A n).1
  unfold narrow at h
  split at h
  · exact Or.inl (h.mono fun _ hn => hn.2)
  · exact Or.inr (h.mono fun _ hn => hn.2)

end ProofGraph.Witsenhausen
