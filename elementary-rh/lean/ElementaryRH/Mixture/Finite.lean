import ElementaryRH.Mixture.Approximation
import ElementaryRH.PrimeTests.PNTLink

noncomputable section
open Finset Real MeasureTheory Disk.Binary
open scoped Classical

namespace ElementaryRH

def exceptionCap := (2:ℝ)^152 * c
def priceSlack (J t : ℕ) := 32 * log (m J t) / m J t

theorem exceptionCap_pos : 0 < exceptionCap := mul_pos (by positivity) c_pos

theorem finite_mixture (hpnt : PrimeNumberTheorem) {J t : ℕ}
    (hJ : 100000 ≤ J) (ht : 200 ≤ t) (hj : J ≤ 2^(t/16))
    {W : ℝ → ℝ} {S L : ℝ} (g : GridWeight S L W) (hs : S+c ≤ log (b t))
    {Y D₀ : ℝ} (cover : ∀ h ∈ Set.Icc (-D₀) D₀, |log (X J t)-(Y+h)| ≤ log (b t))
    {δ : ℝ} (hd : 0 < δ) (hv : 2 * C J t * maxEntry J t ^ 2 ≤ δ^2) :
    volume {h ∈ Set.Icc (-D₀) D₀ |
      priceSlack J t + gridError J t L + δ < sample W (Y+h) - c} ≤
      ENNReal.ofReal (2*exceptionCap) := by
  let w := prob J t W
  have hw : ∀ i a, 0 ≤ w i a := fun _ _ => (g.bounded _).1
  have h1 : ∀ i, ∑ a, w i a = 1 := prob_sum g hs
  let badSet (x : Fin (C J t) → Fin (2*t)) :=
    (Y + ·) ⁻¹' exceptional (shifts J t x)
  have small (x) : volume (badSet x) ≤ ENNReal.ofReal exceptionCap := by
    rw [show badSet x = _ from rfl,measure_preimage_add]
    exact (equation6_of_pnt hpnt hJ ht hj _ (shifts_valid J t x)).le
  refine Choices.average_length (Choices.law w) (Choices.law_nonneg w hw)
    (Choices.law_sum w h1) badSet exceptionCap_pos.le small _ ?_
  rintro h ⟨hh,large⟩
  have hy := cover h hh
  have hm : c + priceSlack J t + δ ≤ average J t W (Y+h) := by
    change priceSlack J t + gridError J t L + δ < sample W (Y+h) - c at large
    linarith [(abs_le.mp (average_error g hs hy)).1]
  have hv' : 2 * maxEntry J t * average J t W (Y+h) ≤ δ^2 := by
    calc
      _ ≤ 2*maxEntry J t * (C J t * maxEntry J t) :=
        mul_le_mul_of_nonneg_left (mean_bound g hs hy)
          (mul_nonneg (by norm_num) (maxEntry_nonneg ..))
      _ = 2*C J t * maxEntry J t ^ 2 := by ring
      _ ≤ _ := hv
  refine (Choices.success w hw h1 (entry J t (Y+h)) (entry_bounds hy) hd hm hv').trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  have he : h ∈ badSet x ↔ c + priceSlack J t < Choices.score (entry J t (Y+h)) x := by
    rw [score_D hy]
    change (|log (X J t)-(Y+h)| ≤ log (b t) ∧
      c + priceSlack J t < D (shifts J t x) (Y+h)) ↔ _
    exact and_iff_right hy
  simp only [he]

end ElementaryRH
