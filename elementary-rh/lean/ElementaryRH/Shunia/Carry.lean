import ElementaryRH.Shunia.Arithmetic

noncomputable section
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)
open scoped ArithmeticFunction

namespace ElementaryRH

abbrev c : ℝ := log 2
theorem c_pos : 0 < c := log_pos (by norm_num)
theorem c_le : c ≤ 1 := by
  unfold c
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem exp_c : exp c = 2 := exp_log (by norm_num)
theorem log_four : log 4 = 2*c := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]

def weight (r : ℕ) : ℝ := Λ r / r
def F (y : ℝ) : ℝ := (∑ r ∈ Ioc ⌊exp y⌋₊ ⌊2 * exp y⌋₊, weight r) - c
def carry (v : ℝ) : ℝ :=
  exp (-v) * ((⌊2 * exp v⌋₊ : ℝ) - 2 * ⌊exp v⌋₊)
def logFact (n : ℕ) : ℝ := log n.factorial
def carrySum (y : ℝ) : ℝ :=
  exp (-y) * (logFact ⌊2 * exp y⌋₊ - 2 * logFact ⌊exp y⌋₊)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

theorem floor_double {x : ℝ} (h : 0 ≤ x) :
    ⌊2*x⌋₊ = 2*⌊x⌋₊ ∨ ⌊2*x⌋₊ = 2*⌊x⌋₊+1 := by
  have hl : 2*⌊x⌋₊ ≤ ⌊2*x⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le h]
  have hu : ⌊2*x⌋₊ < 2*⌊x⌋₊+2 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    linarith [Nat.lt_floor_add_one x]
  omega

theorem carry_bounds (v : ℝ) : 0 ≤ carry v ∧ carry v ≤ exp (-v) := by
  unfold carry
  rcases floor_double (exp_pos v).le with h|h <;>
    rw [h] <;> push_cast <;> simp [add_sub_cancel_left, (exp_pos (-v)).le]

theorem carry_zero {v : ℝ} (h : v < -c) : carry v = 0 := by
  have l : 2 * exp v < 1 := by
    rw [← exp_c, ← exp_add, ← exp_zero]
    exact exp_lt_exp.mpr (by linarith)
  have a : ⌊2 * exp v⌋₊ = 0 := Nat.floor_eq_zero.mpr l
  have b : ⌊exp v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp [carry,a,b]

theorem logFact_succ (n : ℕ) : logFact (n+1) = log (n+1) + logFact n := by
  unfold logFact
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero _)]

theorem logFact_eq {n M : ℕ} (hm : n ≤ M) :
    logFact n = ∑ r ∈ Ioc 0 M, Λ r * (↑(n/r) : ℝ) := by
  induction n with
  | zero => simp [logFact]
  | succ n ih =>
    have hd : (Ioc 0 M).filter (fun r => r ∣ n + 1) = (n+1).divisors := by
      ext r
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hm⟩,h.1⟩⟩
    rw [logFact_succ, ih (by omega)]
    simp only [Nat.succ_div, Nat.cast_add, Nat.cast_ite, Nat.cast_zero,
      mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ← sum_filter, hd, vonMangoldt_sum,
      Nat.cast_add_one, zero_add]
    ac_rfl

theorem carrySum_eq {M : ℕ} {y : ℝ} (hm : ⌊2*exp y⌋₊ ≤ M) :
    carrySum y = ∑ r ∈ Ioc 0 M, weight r * carry (y-log r) := by
  have h : ⌊exp y⌋₊ ≤ M := (Nat.floor_mono (by linarith [exp_pos y] : exp y ≤ 2*exp y)).trans hm
  rw [carrySum, logFact_eq hm, logFact_eq h, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hp : (0:ℝ) < r := by exact_mod_cast (mem_Ioc.mp hr).1
  rw [weight, carry, neg_sub, exp_sub, exp_sub, exp_log hp, ← mul_div_assoc,
    Nat.floor_div_natCast, Nat.floor_div_natCast, exp_neg]
  field_simp

theorem central_log (n : ℕ) :
    logFact (2*n) - 2*logFact n = log (n.centralBinom : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at h
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hc : (n.centralBinom:ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  change n.centralBinom * n.factorial * n.factorial = _ at h
  unfold logFact
  rw [← h, Nat.cast_mul, Nat.cast_mul, log_mul (mul_ne_zero hc hn) hn, log_mul hc hn]
  ring

theorem central_bounds (n : ℕ) :
    n*log 4 - log (2*n+1) ≤ log (n.centralBinom:ℝ) ∧ log (n.centralBinom:ℝ) ≤ n*log 4 := by
  have hn : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have lo := log_le_log (by positivity : (0:ℝ) < 4^n) (show (4:ℝ)^n ≤ (2*n+1)*n.centralBinom by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n)
  rw [log_pow, log_mul (by positivity) hn.ne'] at lo
  have hi := log_le_log hn (show (n.centralBinom : ℝ) ≤ 4^n by exact_mod_cast Nat.centralBinom_le_four_pow n)
  rw [log_pow] at hi
  exact ⟨by linarith, hi⟩

theorem carrySum_bound {y : ℝ} (hy : 0 ≤ y) :
    |carrySum y - 2*c| ≤ (y+4) * exp (-y) := by
  let n := ⌊exp y⌋₊
  have hlo : (n:ℝ) ≤ exp y := Nat.floor_le (exp_pos _).le
  have hhi : exp y < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : 1 ≤ exp y := one_le_exp_iff.mpr hy
  have hl : log (2*n+1) ≤ y+2 := calc
    _ ≤ log (4*exp y) := log_le_log (by positivity) (by linarith)
    _ = 2*c + y := by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp,log_four]
    _ ≤ _ := by linarith [c_le]
  have hp : 0 ≤ log (2*n+1) := log_nonneg (by simp)
  obtain ⟨l,u⟩ := central_bounds n
  rw [log_four] at l u
  have raw : |logFact ⌊2*exp y⌋₊ - 2*logFact n - 2*c*exp y| ≤ y+4 := by
    rcases floor_double (exp_pos y).le with d|d
    · rw [d, central_log]
      exact abs_le.mpr ⟨by nlinarith [c_le,c_pos],by nlinarith [c_pos]⟩
    · rw [d, logFact_succ, Nat.cast_mul, Nat.cast_ofNat, add_sub_assoc, central_log]
      exact abs_le.mpr ⟨by nlinarith [c_le,c_pos],by nlinarith [c_pos]⟩
  have ee : exp (-y) * exp y = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [carrySum, show exp (-y)*(logFact ⌊2*exp y⌋₊ - 2*logFact ⌊exp y⌋₊) - 2*c =
     (logFact ⌊2*exp y⌋₊ - 2*logFact n - 2*c*exp y)*exp (-y) by
       dsimp [n]; linear_combination (2*c)*ee,
     abs_mul, abs_of_pos (exp_pos (-y))]
  exact mul_le_mul_of_nonneg_right raw (exp_pos _).le

theorem F_bound (y : ℝ) : |F y| ≤ 12 := by
  let S := Ioc ⌊exp y⌋₊ ⌊2*exp y⌋₊
  have ep := exp_pos y
  have lb : 0 ≤ ∑ r ∈ S, weight r := sum_nonneg fun r _ => weight_nonneg r
  have ub : ∑ r ∈ S, weight r ≤ 12 := by
    calc
      _ ≤ ∑ r ∈ S, Λ r / exp y := by
        apply sum_le_sum
        intro r hr
        have h : exp y < (r:ℝ) := (Nat.floor_lt ep.le).mp (mem_Ioc.mp hr).1
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg ep h.le
      _ ≤ Chebyshev.psi (2*exp y) / exp y := by
        rw [← sum_div]
        apply div_le_div_of_nonneg_right _ ep.le
        exact sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩)
          (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ _ := by
        apply (div_le_iff₀ ep).mpr
        have h := Chebyshev.psi_le_const_mul_self (x := 2*exp y) (by positivity)
        rw [log_four] at h
        nlinarith [c_le]
  change |(∑ r ∈ S, weight r) - c| ≤ 12
  exact abs_le.mpr ⟨by linarith [c_le],by linarith [c_pos]⟩

end ElementaryRH
