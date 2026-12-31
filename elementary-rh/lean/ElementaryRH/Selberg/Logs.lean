import ElementaryRH.Selberg.Formula

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y : ℝ} {n m : ℕ}

theorem psi_six (hx : 0 ≤ x) : ψ x ≤ 6*x := by
  have h := psi_le_const_mul_self hx
  rw [log_four] at h
  nlinarith [c_le]

theorem sqrt_delta {x : ℝ} (hx : 1 ≤ x) :
    1/√x ≤ 2*(√x - √(x-1)) := by
  have p : 0 < x := by linarith
  apply (div_le_iff₀ (sqrt_pos_of_pos p)).mpr
  nlinarith [sq_sqrt p.le,sq_sqrt (show 0 ≤ x-1 by linarith),sq_nonneg (√x-√(x-1))]

theorem sum_sqrt_inv (n : ℕ) : (∑ k ∈ Ioc 0 n, 1/√(k:ℝ)) ≤ 2*√(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have h := sqrt_delta (show 1 ≤ (↑(n+1):ℝ) by simp)
    rw [Nat.cast_add_one,add_sub_cancel_right] at h
    push_cast
    linarith

theorem quotient_sqrt (hx : 0 ≤ x) :
    (∑ k ∈ inds x, √(x/k)) ≤ 2*x := by
  simp_rw [sqrt_div hx,div_eq_mul_one_div (√x) (√_)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_sqrt_inv _) (sqrt_nonneg x)).trans ?_
  nlinarith [sq_sqrt hx,mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le hx)) (sqrt_nonneg x)]

theorem log_sqrt_bound (hx : 0 ≤ x) : log x ≤ 2*√x := by
  have h := log_le_self (sqrt_nonneg x)
  rw [log_sqrt hx] at h
  linarith

theorem log_sq_bound (hx : 1 ≤ x) : log x ^ 2 ≤ 16 * √x := by
  have p := zero_le_one.trans hx
  have h := log_sqrt_bound (sqrt_nonneg x)
  rw [log_sqrt p] at h
  nlinarith [log_nonneg hx,sqrt_nonneg (√x),sq_sqrt (sqrt_nonneg x)]

theorem quotient_log (hx : 0 ≤ x) :
    (∑ k ∈ inds x, log (x/k)) ≤ 4*x := by
  have e : (∑ k ∈ inds x, log (x/k)) ≤ ∑ k ∈ inds x, 2*√(x/k) :=
    sum_le_sum fun _ _ => log_sqrt_bound (by positivity)
  rw [← mul_sum] at e
  linarith [quotient_sqrt hx]

theorem quotient_log_sq (hx : 0 ≤ x) :
    (∑ k ∈ inds x, log (x/k)^2) ≤ 32*x := by
  have e : (∑ k ∈ inds x, log (x/k)^2) ≤ ∑ k ∈ inds x, 16*√(x/k) :=
    sum_le_sum fun _ hk => log_sq_bound (inds_div hx hk)
  rw [← mul_sum] at e
  linarith [quotient_sqrt hx]

theorem psi_gap (n : ℕ) : 0 ≤ ∑ k ∈ Ioc 0 n, (6 - Λ k) := by
  have h := psi_six (Nat.cast_nonneg (α:=ℝ) n)
  rw [psi,Nat.floor_natCast] at h
  rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith

theorem weight_gap {f : ℕ → ℝ} (h : ∀ k : ℕ, 1 ≤ k → f (k+1) ≤ f k) (n : ℕ) :
    (∑ k ∈ Ioc 0 n, (6 - Λ k)) * f n ≤ ∑ k ∈ Ioc 0 n, (6-Λ k)*f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),sum_Ioc_succ_top (Nat.zero_le n),add_mul]
    apply add_le_add_left
    by_cases hn : n = 0
    · simp [hn]
    exact (mul_le_mul_of_nonneg_left (h n (Nat.one_le_iff_ne_zero.mpr hn)) (psi_gap n)).trans ih

theorem log_loss (hx : 1 ≤ x) :
    (∑ k ∈ inds x, Λ k * log (x/k)) ≤ 24*x := by
  have p := zero_lt_one.trans_le hx
  have m : ∀ k : ℕ, 1 ≤ k → log (x/(↑(k+1):ℝ)) ≤ log (x/k) := by
    intro k hk
    have h : (0:ℝ) < k := by exact_mod_cast hk
    exact log_le_log (by positivity) (div_le_div_of_nonneg_left p.le h (by simp))
  have q := weight_gap (f:=fun k => log (x/k)) m ⌊x⌋₊
  have hN : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ from (Nat.le_floor_iff p.le).mpr (by simpa using hx : ((1:ℕ):ℝ) ≤ x))
  have t := (mul_nonneg (psi_gap _) (log_nonneg ((one_le_div hN).mpr (Nat.floor_le p.le)))).trans q
  simp_rw [sub_mul,sum_sub_distrib,← mul_sum] at t
  unfold inds
  have s := quotient_log p.le
  unfold inds at s
  linarith

end ElementaryRH.Selberg
