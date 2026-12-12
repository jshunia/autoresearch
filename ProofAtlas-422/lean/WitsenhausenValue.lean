import WitsenhausenTruncation
import WitsenhausenConditional
import WitsenhausenMenu

/-! The cost is exactly the infimum of the scores of rational menus.
It is a lower bound even against arbitrary measurable control pairs.
We only need that the source is a probability measure with a second moment. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

def costs (μ : Measure ℝ) (k : ℝ) (n : ℕ) := score μ k (policy k n)

def value (μ : Measure ℝ) (k : ℝ) := ⨅ n, costs μ k n

def leastRow (k : ℝ) (d : ℝ → ℝ) (L : Finset ℚ) (x : ℝ) :=
  ⨅ t ∈ insert 0 L, row k d x (t : ℝ)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T d : ℝ → ℝ} {k B : ℝ}

theorem leastRow_meas (k : ℝ) (d : ℝ → ℝ) (L : Finset ℚ) :
    Measurable (leastRow k d L) := by
  unfold leastRow
  refine Measurable.iInf fun t => Measurable.iInf fun _ => ?_
  unfold row; fun_prop

theorem leastRow_le (k : ℝ) (d : ℝ → ℝ) {L : Finset ℚ} (x : ℝ)
    {t : ℚ} (ht : t ∈ insert 0 L) : leastRow k d L x ≤ row k d x t :=
  iInf_le_of_le t (iInf_le _ ht)

theorem leastRow_finite (hX : Integrable (fun x => x^2) μ) (hk : 0 ≤ k)
    (d : ℝ → ℝ) (L : Finset ℚ) : (∫⁻ x, leastRow k d L x ∂μ) ≠ ∞ := by
  apply ne_top_of_le_ne_top (row_zero_finite hX hk d)
  apply lintegral_mono
  intro x
  simpa using leastRow_le k d x (Finset.mem_insert_self 0 L)

theorem leastRow_directed (k : ℝ) (d : ℝ → ℝ) : Directed (· ≥ ·) (leastRow k d) := by
  have h : Antitone (leastRow k d) := by
    intro A B hab x
    exact le_iInf fun t => le_iInf fun ht =>
      leastRow_le k d x (Finset.insert_subset_insert 0 hab ht)
  exact fun A B => ⟨A ∪ B, h Finset.subset_union_left, h Finset.subset_union_right⟩

theorem value_le_finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (hk : 0 < k)
    (hd : Measurable d) (hb : ∀ y, |d y| ≤ B) (L : Finset ℚ) :
    value μ k ≤ ∫⁻ x, leastRow k d L x ∂μ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have he : 0 < (ε : ℝ) := hε
  have hs := Finset.insert_nonempty (0 : ℚ) L
  obtain ⟨n, hn⟩ := rational_menu k (risk d) hs he
  have hp := (policy_mono hk n).measurable
  apply le_trans (iInf_le (costs μ k) n)
  apply le_trans (score_le μ hk.le hp hd)
  rw [J_eq_rows μ hk.le hp hd hb]
  have hr : (∫⁻ x, leastRow k d L x ∂μ) + ε =
      ∫⁻ x, leastRow k d L x + ε ∂μ := by
    rw [lintegral_add_left (leastRow_meas k d L)]
    simp
  rw [hr]
  apply lintegral_mono
  intro x
  obtain ⟨t,ht,hm⟩ := (insert 0 L).exists_min_image (fun q : ℚ => row k d x q) hs
  have hmin : row k d x t ≤ leastRow k d L x := le_iInf fun q => le_iInf (hm q)
  apply le_trans _ (add_le_add_left hmin (ε : ℝ≥0∞))
  unfold row
  have ha := ENNReal.ofReal_le_ofReal (hn x t ht)
  rwa [ENNReal.ofReal_add (add_nonneg (mul_nonneg hk.le (sq_nonneg _)) (risk_nonneg _ _))
    he.le, ENNReal.ofReal_coe_nnreal] at ha

theorem value_ne_top (hX : Integrable (fun x => x^2) μ) (hk : 0 < k) :
    value μ k ≠ ∞ := by
  exact ne_top_of_le_ne_top (leastRow_finite hX hk.le (fun _ => 0) ∅)
    (value_le_finite μ hk measurable_const (B := 0) (by simp) ∅)

theorem finite_rows_le (k x t : ℝ) (hd : Continuous d) (hb : ∀ y, |d y| ≤ B) :
    (⨅ L, leastRow k d L x) ≤ row k d x t := by
  refine Rat.denseRange_cast.induction_on t ?_ ?_
  · exact isClosed_le continuous_const (row_continuous k x hd hb)
  · exact fun q => iInf_le_of_le {q} (leastRow_le k d x (by simp))

theorem value_le (hX : Integrable (fun x => x^2) μ) (hk : 0 < k)
    (hT : Measurable T) (hd : Measurable d) : value μ k ≤ J μ k T d := by
  refine le_of_bounded hX hk ?_ hT hd
  intro f g hf hg b hb
  rw [J_eq_rows μ hk.le hf hg.measurable hb]
  calc
    value μ k ≤ ⨅ L, ∫⁻ x, leastRow k g L x ∂μ :=
      le_iInf (value_le_finite μ hk hg.measurable hb)
    _ = ∫⁻ x, ⨅ L, leastRow k g L x ∂μ :=
      (lintegral_iInf_directed_of_measurable (NeZero.ne μ) (leastRow_meas k g)
        (leastRow_finite hX hk.le g) (leastRow_directed k g)).symm
    _ ≤ _ := lintegral_mono fun x => finite_rows_le k x (f x) hg hb

end ProofGraph.Witsenhausen
