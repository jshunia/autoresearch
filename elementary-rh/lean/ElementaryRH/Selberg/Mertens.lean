import ElementaryRH.Selberg.Logs

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y : ℝ} {n m : ℕ}

theorem log_total (hx : 1 ≤ x) :
    x*log x - 5*x ≤ total ArithmeticFunction.log x ∧ total ArithmeticFunction.log x ≤ x*log x := by
  have p := zero_lt_one.trans_le hx
  have e : (∑ n ∈ inds x, log (x/n)) = (⌊x⌋₊:ℝ)*log x - total ArithmeticFunction.log x := by
    rw [total,← inds_card x,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_congr rfl fun n hn => log_div p.ne' (inds_pos hn).ne'
  have a : 0 ≤ ∑ k ∈ inds x, log (x/k) :=
    sum_nonneg fun k hk => log_nonneg (inds_div p.le hk)
  have b := quotient_log p.le
  rw [e] at a b
  have l := mul_le_mul_of_nonneg_right (Nat.floor_le p.le) (log_nonneg hx)
  have u := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le (log_nonneg hx)
  constructor <;> linarith [log_le_self p.le]

theorem mertens (hx : 1 ≤ x) : |invSum Λ x - log x| ≤ 6 := by
  have p := zero_lt_one.trans_le hx
  have h : total ArithmeticFunction.log x = ∑ n ∈ inds x, Λ n * ⌊x/n⌋₊ := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta,total_mul p.le]
    simp_rw [total_ones]
  have e : x * invSum Λ x - total ArithmeticFunction.log x =
      ∑ n ∈ inds x, Λ n * (x/n-⌊x/n⌋₊) := by
    rw [invSum,mul_sum,h,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have t : 0 ≤ x * invSum Λ x - total ArithmeticFunction.log x := by
    rw [e]
    exact sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg
      (sub_nonneg.mpr (Nat.floor_le (by positivity))))
  have u : x * invSum Λ x - total ArithmeticFunction.log x ≤ ψ x := by
    rw [e,psi]
    exact sum_le_sum fun n _ => mul_le_of_le_one_right vonMangoldt_nonneg
      (by linarith [Nat.lt_floor_add_one (x/(n:ℝ))])
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ p).mp <;> linarith [log_total hx,psi_six p.le]

theorem log_moment (hx : 1 ≤ x) :
    |total (lnTimes Λ) x - log x * ψ x| ≤ 24*x := by
  have p := zero_lt_one.trans_le hx
  have s : log x * ψ x - total (lnTimes Λ) x = ∑ n ∈ inds x, Λ n * log (x/n) := by
    rw [psi,total,inds,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [log_div p.ne' (inds_pos hn).ne',lnTimes_at]
    ring
  rw [abs_sub_comm,s,abs_of_nonneg]
  · exact log_loss hx
  exact sum_nonneg fun _ hn => mul_nonneg vonMangoldt_nonneg (log_nonneg (inds_div p.le hn))

end ElementaryRH.Selberg
