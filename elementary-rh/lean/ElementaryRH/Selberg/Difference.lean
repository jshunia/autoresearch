import ElementaryRH.Selberg.Square

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y : ℝ} {n m : ℕ}

def changeMean (n : ℕ) := squareMean n - squareMean (n-1)
def simpleTerm (n : ℕ) := 2 * ((log n-1)/n)
def remainder (n : ℕ) := changeMean n - simpleTerm n

theorem sum_changeMean (n : ℕ) : ∑ k ∈ Ioc 0 n, changeMean k = squareMean n := by
  induction n with
  | zero => simp [squareMean]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,changeMean,Nat.add_sub_cancel,add_sub_cancel]

theorem remainder_eq (hn : 1 ≤ n) :
    remainder (n+1) = ((n:ℝ)*logPoly (n+1)-squareSum n) / (n*(n+1:ℝ)) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [remainder,changeMean,simpleTerm,Nat.add_sub_cancel,squareMean,squareMean,
    show squareSum (n+1) = squareSum n + log (↑(n+1):ℝ)^2 from sum_Ioc_succ_top (Nat.zero_le n) _,
    Nat.cast_add_one,logPoly]
  field_simp
  ring

theorem inv_sqrt_delta (hx : 1 ≤ x) :
    √(x+1)/(x*(x+1)) ≤ 4*(1/√x - 1/√(x+1)) := by
  have p := zero_lt_one.trans_le hx
  have s := sqrt_pos_of_pos p
  have t : 0 < √(x+1) := by positivity
  have d := sqrt_delta (by linarith : 1 ≤ x+1)
  rw [add_sub_cancel_right] at d
  have e := div_le_iff₀ t |>.mp d
  have h := sqrt_le_sqrt (by linarith : x ≤ x+1)
  have a : √(x+1) ≤ 2*√x := by
    nlinarith [sq_sqrt p.le,sq_sqrt (by positivity : 0 ≤ x+1)]
  have g : 1 ≤ 4*(√(x+1)-√x)*√x := by
    linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h)]
  have j : √(x+1)/(x*(x+1)) = 1/√(x+1)/x := by
    field_simp
    nlinarith [sq_sqrt (by positivity : 0 ≤ x+1)]
  rw [j]
  apply (div_le_iff₀ p).mpr
  rw [show 4 * (1/√x - 1/√(x+1)) * x = (4*(√(x+1)-√x)*√x)/√(x+1) by
    field_simp
    rw [sq_sqrt p.le]]
  exact div_le_div_of_nonneg_right g t.le

theorem remainder_bound (hn : 1 ≤ n) :
    |remainder (n+1)| ≤ 144 * (1/√(n:ℝ)-1/√(↑(n+1):ℝ)) := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [remainder_eq hn,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(n+1)),Nat.cast_add_one]
  refine (div_le_div_of_nonneg_right (square_error n) (by positivity)).trans ?_
  rw [mul_div_assoc]
  linarith [inv_sqrt_delta p]

theorem abs_remainder (n : ℕ) : (∑ k ∈ Ioc 0 n, |remainder k|) ≤ 146 := by
  suffices (∑ k ∈ Ioc 0 n, |remainder k|) + 144 * (1/√(n:ℝ)) ≤ 146 by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    rcases eq_zero_or_pos n with e|e
    · subst n
      norm_num [remainder,changeMean,simpleTerm,squareMean,squareSum]
    · linarith [remainder_bound e]

end ElementaryRH.Selberg
