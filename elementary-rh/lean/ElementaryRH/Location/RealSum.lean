import ElementaryRH.Symmetric.Split
import ElementaryRH.GcdRoute.Halving

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Chebyshev
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg)

variable {a b x y : ℝ} {s : ℂ}

def alive (n : ℕ) : ℝ := if n=0 then 0 else 1
def back (n : ℕ) := -log n
def psiMoment (a : ℝ) := ∑' n : ℕ, Λ n * reciprocal a n

theorem reciprocal_exp (ha : 1 < a) (n : ℕ) :
    alive n * exp (a*back n) = reciprocal a n := by
  rcases eq_zero_or_pos n with e|e
  · simp [e,alive,reciprocal_zero ha]
  have p : 0 < (n:ℝ) := by exact_mod_cast e
  simp [alive,e.ne',one_mul,back,reciprocal,rpow_def_of_pos p,
    mul_neg,exp_neg,one_div,mul_comm]

theorem number_table : Table Measure.count alive back (Set.Ioi 1) := by
  refine ⟨measurable_of_countable _,measurable_of_countable _,isOpen_Ioi,fun a ha => ?_⟩
  simp_rw [reciprocal_exp (show 1 < a from ha)]
  exact integrable_count_iff.mpr (summable_norm_iff.mpr (reciprocal_summable ha))

theorem count_integral {f : ℕ → ℝ} (h : Integrable f Measure.count) :
    (∫ n, f n ∂Measure.count) = ∑' n, f n := by
  simp [integral_countable h,Measure.real]

theorem number_moment (ha : 1 < a) : moment Measure.count alive back a = ↑(numberSum a) := by
  rw [moment_real,count_integral (number_table.int a ha)]
  simp_rw [reciprocal_exp ha,numberSum]

theorem reciprocal_dot (ha : 1 < a) (n : ℕ) :
    alive n * back n * exp (a*back n) = -(log n * reciprocal a n) := by
  rw [← reciprocal_exp ha,mul_right_comm]
  unfold back
  ring

theorem reciprocal_log_int (ha : 1 < a) :
    Summable (fun n : ℕ => log n * reciprocal a n) := by
  have h := number_table.derive.int a ha
  simp_rw [reciprocal_dot ha] at h
  have t := (summable_norm_iff.mp (integrable_count_iff.mp h)).neg
  simpa only [neg_neg] using t

theorem psiMoment_sum (ha : 1 < a) : Summable (fun n : ℕ => Λ n * reciprocal a n) := by
  have p (n : ℕ) : 0 ≤ reciprocal a n := by unfold reciprocal; positivity
  exact (reciprocal_log_int ha).of_nonneg_of_le
    (fun n => mul_nonneg vonMangoldt_nonneg (p n))
    (fun n => mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (p n))

theorem split_product (ha : 1 < a) (n : ℕ) :
    log n * reciprocal a n =
    ∑' p : ((fun z : ℕ × ℕ => z.1*z.2) ⁻¹' ({n} : Set ℕ)),
      (Λ p.val.1 * reciprocal a p.val.1) * reciprocal a p.val.2 := by
  rcases eq_zero_or_pos n with hn|hn
  · subst n
    rw [reciprocal_zero ha,mul_zero]
    symm
    refine (hasSum_zero.congr_fun ?_).tsum_eq
    rintro ⟨⟨i,j⟩,p⟩
    change i*j = 0 at p
    change Λ i * reciprocal a i * reciprocal a j = 0
    rcases mul_eq_zero.mp p with h|h <;> simp [h,reciprocal_zero ha]
  have e : (fun z : ℕ × ℕ => z.1*z.2) ⁻¹' ({n} : Set ℕ) = (n.divisorsAntidiagonal : Set _) := by
    ext p
    simp [Nat.mem_divisorsAntidiagonal,hn.ne']
  rw [e,Finset.tsum_subtype' n.divisorsAntidiagonal (fun p : ℕ × ℕ => Λ p.1 * reciprocal a p.1 * reciprocal a p.2),
    ← ArithmeticFunction.vonMangoldt_sum,Finset.sum_mul,
    ← Nat.sum_divisorsAntidiagonal (fun i _ => Λ i * reciprocal a n)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨q,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  rw [← q,reciprocal,Nat.cast_mul,mul_rpow (by positivity) (by positivity),reciprocal,reciprocal]
  simp only [one_div,mul_inv_rev]
  ring

set_option maxHeartbeats 900000 in
theorem derivative_factor (ha : 1 < a) :
    (∑' n : ℕ, log n * reciprocal a n) = psiMoment a * numberSum a := by
  have m := psiMoment_sum ha
  have n := reciprocal_summable ha
  have p := m.hasSum.mul n.hasSum
    (summable_mul_of_summable_norm (summable_norm_iff.mpr m) (summable_norm_iff.mpr n))
  have h := p.tsum_fiberwise (fun z : ℕ × ℕ => z.1*z.2)
  exact (h.congr_fun (split_product ha)).tsum_eq

theorem number_deriv (ha : 1 < a) :
    HasDerivAt (fun u : ℝ => (numberSum u:ℂ)) (-(psiMoment a:ℂ) * ↑(numberSum a)) a := by
  have h := number_table.real_deriv (show a ∈ Set.Ioi (1:ℝ) from ha)
  rw [dot,moment_real,count_integral (number_table.derive.int a ha)] at h
  simp_rw [reciprocal_dot ha,tsum_neg,derivative_factor ha,Complex.ofReal_neg,Complex.ofReal_mul,
    ← neg_mul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.mono (lt_mem_nhds ha) fun t ht => (number_moment ht).symm)

end ElementaryRH.Moments
