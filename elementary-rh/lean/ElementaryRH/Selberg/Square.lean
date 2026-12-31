import ElementaryRH.Selberg.Mertens
import Mathlib.Analysis.SumIntegralComparisons

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y : ℝ} {n m : ℕ}

def logPoly (x : ℝ) := log x ^ 2 - 2 * log x + 2
def squareSum (n : ℕ) := ∑ k ∈ Ioc 0 n, log (k:ℝ) ^ 2
def squareMean (n : ℕ) := squareSum n / n

theorem int_log_square (hx : 1 ≤ x) :
    ∫ t in (1:ℝ)..x, log t ^ 2 = x * logPoly x - 2 := by
  have h (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) x) :
      HasDerivAt (fun t => t * logPoly t) (log t ^ 2) t := by
    rw [Set.uIcc_of_le hx] at ht
    have p := (zero_lt_one.trans_le ht.1).ne'
    have d := hasDerivAt_log p
    convert (hasDerivAt_id' t).mul (((d.pow 2).sub (d.const_mul 2)).add_const 2) using 1
    · rfl
    · simp only [Pi.sub_apply,Pi.pow_apply]
      norm_num
      field_simp
      ring
  have i : ContinuousOn (fun t => log t ^ 2) (Set.Icc 1 x) :=
    (continuousOn_log.mono (fun _ ht => ne_of_gt (zero_lt_one.trans_le ht.1))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (i.intervalIntegrable_of_Icc hx)]
  simp [logPoly]

theorem square_bounds (k : ℕ) :
    squareSum k ≤ (k+1:ℝ) * logPoly (k+1) - 2 ∧
    (k+1:ℝ) * logPoly (k+1) - 2 ≤ squareSum k + log (k+1:ℝ)^2 := by
  have e : 1 ≤ k+1 := Nat.le_add_left 1 k
  have m : MonotoneOn (fun t => log t ^ 2) (Set.Icc (↑(1:ℕ):ℝ) (↑(k+1:ℕ):ℝ)) := by
    intro a ha b hb hab
    have h : 1 ≤ a := by simpa using ha.1
    exact pow_le_pow_left₀ (log_nonneg h) (log_le_log (zero_lt_one.trans_le h) hab) _
  have l := m.sum_le_integral_Ico e
  have u := m.integral_le_sum_Ico e
  rw [Nat.cast_one,Nat.cast_add_one,int_log_square (by simp)] at l u
  refine ⟨l,u.trans_eq ?_⟩
  have d := sum_Ico_sub (fun n => log (n:ℝ)^2) e
  rw [sum_sub_distrib,Nat.cast_add_one,Nat.cast_one,log_one,zero_pow (by decide),sub_zero] at d
  change _ = (∑ i ∈ Ico 1 (k+1), log (i:ℝ)^2) + log (k+1:ℝ)^2
  linarith

theorem square_error (k : ℕ) :
    |(k:ℝ)*logPoly (k+1) - squareSum k| ≤ 36 * √(k+1:ℝ) := by
  have h : 1 ≤ (k:ℝ)+1 := by simp
  have e : 1 ≤ √(k+1:ℝ) := by simp
  have b := square_bounds k
  have q := log_sq_bound h
  have l : 0 ≤ logPoly (k+1) := by unfold logPoly; nlinarith [sq_nonneg (log (k+1:ℝ)-1)]
  have p : logPoly (k+1) ≤ log (k+1:ℝ)^2 + 2 := by unfold logPoly; linarith [log_nonneg h]
  rw [abs_le]
  constructor <;> linarith

theorem squareMean_bounds (hx : 1 ≤ x) : 0 ≤ squareMean ⌊x⌋₊ ∧ squareMean ⌊x⌋₊ ≤ log x ^ 2 := by
  have p : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ from
    (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa using hx : ((1:ℕ):ℝ) ≤ x))
  rw [squareMean,squareSum]
  refine ⟨div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) p.le,(div_le_iff₀ p).mpr ?_⟩
  refine (sum_le_sum (g:=fun _ => log x ^ 2) ?_).trans_eq ?_
  · intro n hn
    have l : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1
    exact pow_le_pow_left₀ (log_nonneg l) (log_le_log (inds_pos hn)
      (inds_le (zero_le_one.trans hx) hn)) _
  · rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm]

theorem square_total (x : ℝ) : total (lnTimes ArithmeticFunction.log) x = squareSum ⌊x⌋₊ := by
  simp [total,lnTimes_at,inds,squareSum,sq]

theorem mean_error (hx : 1 ≤ x) :
    |squareSum ⌊x⌋₊ - x*squareMean ⌊x⌋₊| ≤ log x^2 := by
  have p : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ from
    (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa using hx : ((1:ℕ):ℝ) ≤ x))
  have h : squareSum ⌊x⌋₊ = (⌊x⌋₊:ℝ)*squareMean ⌊x⌋₊ :=
    (mul_div_cancel₀ _ p.ne').symm
  obtain ⟨l,u⟩ := squareMean_bounds hx
  rw [h,abs_sub_comm,← sub_mul,abs_mul,abs_of_nonneg l,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hx)))]
  exact (mul_le_of_le_one_left l (by linarith [Nat.lt_floor_add_one x])).trans u

end ElementaryRH.Selberg
