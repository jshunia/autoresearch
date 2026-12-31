import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Finset MeasureTheory

namespace ElementaryRH.Choices

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def law (w : I → J → ℝ) (x : I → J) : ℝ := ∏ i, w i (x i)
def avg (w v : I → J → ℝ) (i : I) : ℝ := ∑ j, w i j * v i j
def mean (w v : I → J → ℝ) : ℝ := ∑ i, avg w v i
def score (v : I → J → ℝ) (x : I → J) : ℝ := ∑ i, v i (x i)

variable (w : I → J → ℝ) (hw : ∀ i j, 0 ≤ w i j) (h1 : ∀ i, ∑ j, w i j = 1)

omit [Fintype J] [DecidableEq I] in
include hw in
theorem law_nonneg (x : I → J) : 0 ≤ law w x := prod_nonneg fun _ _ => hw _ _

include h1 in
theorem law_sum : ∑ x, law w x = 1 := by
  unfold law
  rw [← Fintype.prod_sum w]
  simp [h1]

theorem expect_prod (g : I → J → ℝ) :
    ∑ x, law w x * (∏ i, g i (x i)) = ∏ i, ∑ j, w i j * g i j := by
  simp_rw [law,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => w i j * g i j)).symm

include h1 in
theorem expect_one (i : I) (f : J → ℝ) :
    ∑ x, law w x * f (x i) = ∑ j, w i j * f j := by
  let g (k : I) (j : J) := if k = i then f j else 1
  have e : ∀ x : I → J, (∏ k, g k (x k)) = f (x i) :=
    fun x => Fintype.prod_ite_eq' i (fun k => f (x k))
  have h := expect_prod w g
  simp_rw [e] at h
  rw [h, Fintype.prod_eq_single i]
  · simp [g]
  · intro k hk
    simp [g,hk,h1]

include h1 in
theorem expect_sum (v : I → J → ℝ) :
    ∑ x, law w x * score v x = mean w v := by
  simp_rw [score,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => expect_one w h1 i (v i)

omit [Fintype I] [DecidableEq I] in
include h1 in
theorem centered (v : I → J → ℝ) (i : I) :
    ∑ j, w i j * (v i j - avg w v i) = 0 := by
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul]
  exact sub_self _

include h1 in
theorem cov_zero (v : I → J → ℝ) (i l : I) (hne : i ≠ l) :
    ∑ x, law w x * ((v i (x i) - avg w v i) * (v l (x l) - avg w v l)) = 0 := by
  let d (i : I) (j : J) := v i j - avg w v i
  let g (k : I) (j : J) :=
    (if k = i then d i j else 1) * (if k = l then d l j else 1)
  have e (x : I → J) : (∏ k, g k (x k)) = d i (x i) * d l (x l) := by
    unfold g
    rw [prod_mul_distrib, Fintype.prod_ite_eq' i, Fintype.prod_ite_eq' l]
  have h := expect_prod w g
  simp_rw [e] at h
  refine h.trans (prod_eq_zero (mem_univ i) ?_)
  simpa [g,hne,d] using centered w h1 v i

include h1 hw in
theorem variance (v : I → J → ℝ) {a : ℝ} (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ a) :
    ∑ x, law w x * (score v x - mean w v)^2 ≤ a * mean w v := by
  let d (x : I → J) (i : I) := v i (x i) - avg w v i
  have e (x : I → J) : score v x - mean w v = ∑ i, d x i := by unfold score mean d; rw [sum_sub_distrib]
  simp_rw [e, sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ i)]
  · rw [expect_one w h1 i (fun j => (v i j - avg w v i) * (v i j - avg w v i))]
    have h : ∑ j, w i j * v i j^2 ≤ a * avg w v i := by
      unfold avg
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm,sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv i j).2
        (hv i j).1) (hw i j)
    have h2 : ∑ j, w i j * ((v i j - avg w v i) * (v i j - avg w v i)) =
        ∑ j, w i j * v i j^2 - avg w v i ^ 2 := by
      have eq (j : J) : w i j * ((v i j - avg w v i) * (v i j - avg w v i)) =
          w i j * v i j^2 - 2 * (w i j * v i j) * avg w v i + w i j * (avg w v i)^2 := by ring
      simp_rw [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h1]
      unfold avg
      ring
    rw [h2]
    linarith [sq_nonneg (avg w v i)]
  · intro l _ hl
    exact cov_zero w h1 v i l (Ne.symm hl)

include h1 hw in
theorem success (v : I → J → ℝ) {a b δ : ℝ}
    (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ a)
    (hd : 0 < δ) (hm : b + δ ≤ mean w v) (hvar : 2*a*mean w v ≤ δ^2) :
    1/2 ≤ ∑ x, law w x * (if b < score v x then 1 else 0) := by
  have point (x : I → J) :
      (1 - (if b < score v x then (1:ℝ) else 0)) * δ^2 ≤ (score v x - mean w v)^2 := by
    split
    · simpa using sq_nonneg (score v x - mean w v)
    · rename_i h
      have hz : δ ≤ mean w v - score v x := by linarith
      simp only [sub_zero,one_mul]
      rw [show (score v x - mean w v)^2 = (mean w v - score v x)^2 by ring]
      exact pow_le_pow_left₀ hd.le hz 2
  have h := (sum_le_sum fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (point x) (law_nonneg w hw x)).trans (variance w hw h1 v hv)
  simp_rw [← mul_assoc, mul_sub, mul_one, ← sum_mul, sum_sub_distrib, law_sum w h1] at h
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  linarith

open scoped Classical in
theorem average_length {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (bad : Ω → Set ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, volume (bad x) ≤ ENNReal.ofReal B)
    (S : Set ℝ) (h : ∀ y ∈ S, 1/2 ≤ ∑ x, p x * (if y ∈ bad x then 1 else 0)) :
    volume S ≤ ENNReal.ofReal (2*B) := by
  let A x := toMeasurable volume (bad x)
  let f (x : Ω) (y : ℝ) := p x * (A x).indicator (1 : ℝ → ℝ) y
  let g y := ∑ x, f x y
  have ma (x : Ω) : MeasurableSet (A x) := measurableSet_toMeasurable _ _
  have sz (x : Ω) : volume (A x) ≤ ENNReal.ofReal B := by
    rw [show A x = _ from rfl,measure_toMeasurable]
    exact hu x
  have fi (x : Ω) : Integrable (f x) := by
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff (ma x)]
    exact integrableOn_const ((sz x).trans_lt ENNReal.ofReal_lt_top).ne
  have gi : Integrable g := integrable_finsetSum _ fun x _ => fi x
  have gg : ∀ y, 0 ≤ g y := by
    intro y
    apply sum_nonneg
    intro x _
    exact mul_nonneg (hp _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have gc : (∫ y, g y) ≤ B := by
    unfold g f
    rw [integral_finsetSum _ (fun x _ => fi x)]
    calc
      _ ≤ ∑ x, p x * B := by
        refine sum_le_sum fun x _ => ?_
        unfold f
        rw [integral_const_mul,integral_indicator_one (ma x)]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hb (sz _)) (hp _)
      _ = B := by rw [← sum_mul,hs,one_mul]
  have incl : S ⊆ {y | 1/2 ≤ g y} := by
    intro y hy
    refine (h y hy).trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x))
    by_cases hm : y ∈ bad x
    · rw [ite_eq_left hm, Set.indicator_of_mem (subset_toMeasurable volume (bad x) hm),
        Pi.one_apply]
    · rw [ite_eq_right hm]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hv := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall gg) gi (1/2)).trans gc
  have ht : volume.real {y | 1/2 ≤ g y} ≤ 2*B := by linarith
  refine (measure_mono incl).trans ?_
  rw [← ENNReal.ofReal_toReal (gi.measure_ge_lt_top (by norm_num : (0:ℝ) < 1/2)).ne]
  exact ENNReal.ofReal_le_ofReal ht

end ElementaryRH.Choices
