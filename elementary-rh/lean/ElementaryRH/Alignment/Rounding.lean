import ElementaryRH.Alignment.Saw
import ElementaryRH.ShellLimits.Blocks

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

def allPrimes (N : ℕ) := (Ioc N (4*N)).filter Nat.Prime
def first (N p : ℕ) := max N ((p+1)/2)
def last (N p : ℕ) := min (2*N) p

theorem prime_info (hp : p ∈ allPrimes N) : N < p ∧ p ≤ 4*N :=
  mem_Ioc.mp (mem_filter.mp hp).1

theorem shells_eq (hn : n ∈ Ico N (2*N)) :
    shell n = (allPrimes N).filter (fun p => n < p ∧ p ≤ 2*n) := by
  have u := mem_Ico.mp hn
  ext p
  rw [mem_shell,mem_filter,allPrimes,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨⟨by omega,d⟩,h⟩
  · exact fun t => ⟨t.2,t.1.2⟩

theorem shell_swap (f : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ico N (2*N), ∑ p ∈ shell n, f n p) =
      ∑ p ∈ allPrimes N, ∑ n ∈ Ico (first N p) (last N p), f n p := by
  calc
    _ = ∑ n ∈ Ico N (2*N), ∑ p ∈ allPrimes N,
        if n < p ∧ p ≤ 2*n then f n p else 0 := by
      exact sum_congr rfl fun n hn => by rw [shells_eq hn,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext n
      rw [mem_filter,mem_Ico,mem_Ico,first,last]
      omega

theorem allPrimes_bound (N : ℕ) : ∑ p ∈ allPrimes N, log p ≤ 8*N := by
  have p : 0 ≤ ((4*N:ℕ):ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ θ (↑(4*N:ℕ)) := by
      rw [theta,Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg _ fun i _ _ => log_natCast_nonneg i
      intro i hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (prime_info hi).1,(prime_info hi).2⟩,
        (mem_filter.mp hi).2⟩
    _ ≤ log 4 * ↑(4*N:ℕ) := theta_le_log4_mul_x p
    _ ≤ _ := by
      rw [log_four]
      push_cast
      nlinarith [c_le]

def rowRound (m n : ℕ) := (m:ℝ)*n*H n - log (row n m) - log (Q n)/2
def roundError (N m : ℕ) := block (rowRound m) N

theorem row_round_eq (hm : m ≤ n) :
    rowRound m n = ∑ p ∈ shell n, centered ((m:ℝ)/p) n * log p := by
  rw [rowRound,log_row hm,log_Q_sum,H,mul_sum,Finset.sum_div,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have e : ⌊(m:ℝ)/p*n⌋₊ = m*n/p := by
    rw [show (m:ℝ)/p*n = (↑(m*n:ℕ):ℝ)/p by push_cast; ring,Nat.floor_div_natCast,Nat.floor_natCast]
  rw [centered,frac,e]
  ring

theorem sum_round (hm : m ≤ N) : roundError N m =
    ∑ p ∈ allPrimes N, (∑ n ∈ Ico (first N p) (last N p), centered ((m:ℝ)/p) n) * log p := by
  simp_rw [roundError,block,sum_mul]
  rw [← shell_swap (fun n p => centered ((m:ℝ)/p) n * log p)]
  exact sum_congr rfl fun n hn => row_round_eq (hm.trans (mem_Ico.mp hn).1)

theorem one_prime_bound (h : 0 < m) (hm : m ≤ N) (hp : p ∈ allPrimes N) :
    |∑ n ∈ Ico (first N p) (last N p), centered ((m:ℝ)/p) n| ≤ 4*(N:ℝ)/m + m := by
  obtain ⟨lo,hi⟩ := prime_info hp
  have a : 0 < (m:ℝ) := by exact_mod_cast h
  have b : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt lo
  have d : (m:ℝ)/p ≤ 1 := (div_le_one b).mpr (by exact_mod_cast hm.trans lo.le)
  have e : first N p ≤ last N p := by unfold first last; omega
  apply (saw_sum (by positivity) d e).trans
  apply add_le_add
  · rw [one_div,inv_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) a.le
  · apply (mul_le_mul_of_nonneg_left (show (last N p:ℝ) ≤ p from Nat.cast_le.mpr (min_le_right ..))
      (by positivity : 0 ≤ (m:ℝ)/p)).trans_eq
    exact div_mul_cancel₀ _ b.ne'

theorem rounding_bound (h : 0 < m) (hm : m ≤ N) :
    |roundError N m| ≤ (4*(N:ℝ)/m + m) * (8*N) := by
  rw [sum_round hm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (allPrimes_bound N) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [abs_mul,abs_of_nonneg (log_natCast_nonneg p)]
  exact mul_le_mul_of_nonneg_right (one_prime_bound h hm hp) (log_natCast_nonneg p)

end ElementaryRH.Comparison
