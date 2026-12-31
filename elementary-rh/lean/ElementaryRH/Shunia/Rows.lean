import ElementaryRH.Shunia.Binomial
import ElementaryRH.Shunia.CarryAverage

noncomputable section
open Real Finset Chebyshev
open scoped ArithmeticFunction

namespace ElementaryRH

def H (n : ℕ) : ℝ := ∑ p ∈ shell n, log p / p

theorem log_Q_sum (n : ℕ) : log (Q n) = ∑ p ∈ shell n, log p := by
  rw [Q_eq, Nat.cast_prod, log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (mem_shell.mp hp).2.ne_zero

theorem log_Q (n : ℕ) : log (Q n) = θ (2*n) - θ n := by
  rw [log_Q_sum, shell, show (2:ℝ)*n = (↑(2*n) : ℝ) by norm_cast, theta, theta,
    Nat.floor_natCast, Nat.floor_natCast, eq_sub_iff_add_eq, add_comm, sum_filter, sum_filter,
    sum_filter]
  exact sum_Ioc_consecutive _ (Nat.zero_le n) (by omega)

theorem log_G (n : ℕ) :
    log (G n) = log (n.centralBinom:ℝ) + θ n - θ (2*n) := by
  have h := congrArg (fun k : ℕ => log k) (G_mul_Q n)
  rw [Nat.cast_mul,log_mul (by exact_mod_cast (G_pos n).ne')
    (by exact_mod_cast (Q_pos n).ne'), log_Q] at h
  linarith

theorem log_Q_le (n : ℕ) : log (Q n) ≤ 2*n := by
  have h := congrArg (fun k : ℕ => log k) (G_mul_Q n)
  rw [Nat.cast_mul,log_mul (by exact_mod_cast (G_pos n).ne')
    (by exact_mod_cast (Q_pos n).ne')] at h
  have h' := (central_bounds n).2
  rw [log_four] at h'
  nlinarith [log_natCast_nonneg (G n),c_le]

theorem log_row {n m : ℕ} (hm : m ≤ n) :
    log (row n m) = ∑ p ∈ shell n, (↑(m*n/p) : ℝ) * log p := by
  rw [row_eq hm, Nat.cast_prod, log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · exact fun p hp => Nat.cast_ne_zero.mpr (pow_ne_zero _ (mem_shell.mp hp).2.ne_zero)

theorem log_Cprod (N m : ℕ) : log (Cprod N m) = ∑ n ∈ Ico N (2*N), log (row n m) := by
  rw [Cprod, Nat.cast_prod, log_prod]
  exact fun n _ => Nat.cast_ne_zero.mpr (row_pos n m).ne'

theorem log_Bprod (N : ℕ) : log (Bprod N) = ∑ n ∈ Ico N (2*N), log (Q n) := by
  rw [Bprod, Nat.cast_prod, log_prod]
  exact fun n _ => Nat.cast_ne_zero.mpr (Q_pos n).ne'

theorem log_Bprod_le (N : ℕ) : log (Bprod N) ≤ 4*(N:ℝ)^2 := by
  rw [log_Bprod]
  calc
    _ ≤ ∑ _n ∈ Ico N (2*N), 4*(N:ℝ) := by
      refine sum_le_sum fun n hn => (log_Q_le n).trans ?_
      exact_mod_cast (show 2*n ≤ 4*N from by have := (mem_Ico.mp hn).2; omega)
    _ = _ := by
      rw [sum_const, Nat.card_Ico, show 2*N-N = N by omega, nsmul_eq_mul]
      ring

theorem rounding {n m : ℕ} (hm : m ≤ n) :
    0 ≤ (m:ℝ)*n*H n - log (row n m) ∧
    (m:ℝ)*n*H n - log (row n m) ≤ log (Q n) := by
  rw [log_row hm, H, mul_sum, ← sum_sub_distrib, log_Q_sum]
  have aux (p : ℕ) (hp : p ∈ shell n) :
      let z := (m:ℝ)*n*(log p / p) - (↑(m*n/p) : ℝ)*log p
      0 ≤ z ∧ z ≤ log p := by
    intro z
    let x := (m:ℝ)*n / p
    have h : ⌊x⌋₊ = m*n/p := by
      rw [show x = (↑(m*n) : ℝ)/p by simp [x], Nat.floor_div_natCast, Nat.floor_natCast]
    have eq : z = (x - ⌊x⌋₊)*log p := by dsimp [z]; rw [h]; unfold x; ring
    have hlo := Nat.floor_le (by unfold x; positivity : 0 ≤ x)
    have hhi := Nat.lt_floor_add_one x
    rw [eq]
    exact ⟨mul_nonneg (sub_nonneg.mpr hlo) (log_natCast_nonneg p),
      mul_le_of_le_one_left (log_natCast_nonneg p) (by linarith)⟩
  exact ⟨sum_nonneg fun p h => (aux p h).1, sum_le_sum fun p h => (aux p h).2⟩

theorem rounding_block {N m : ℕ} (hm : m ≤ N) :
    let E := (m:ℝ) * (∑ n ∈ Ico N (2*N), n * H n) - log (Cprod N m)
    0 ≤ E ∧ E ≤ log (Bprod N) := by
  dsimp
  rw [log_Cprod, log_Bprod, mul_sum, ← sum_sub_distrib]
  simp_rw [← mul_assoc]
  exact ⟨sum_nonneg fun n h => (rounding (hm.trans (mem_Ico.mp h).1)).1,
    sum_le_sum fun n h => (rounding (hm.trans (mem_Ico.mp h).1)).2⟩

end ElementaryRH
