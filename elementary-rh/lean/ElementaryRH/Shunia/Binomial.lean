import ElementaryRH.Shunia.Arithmetic

open Finset

namespace ElementaryRH

theorem Q_factorization (n p : ℕ) : (Q n).factorization p = if p ∈ shell n then 1 else 0 := by
  simpa using Q_pow_factorization n 1 p

theorem row_add {n a b : ℕ} (h : a+b ≤ n) :
    row n (a+b) = row n a * row n b * Nat.gcd (((a+b)*n).choose (a*n)) (Q n) := by
  have le : a*n ≤ (a+b)*n := Nat.mul_le_mul_right _ (by omega)
  have hp := Nat.choose_pos le
  have hg := Nat.gcd_pos_of_pos_left (Q n) hp
  have he := Nat.mul_pos (row_pos n a) (row_pos n b)
  apply Nat.eq_of_factorization_eq (row_pos n _).ne' (Nat.mul_pos he hg).ne'
  intro p
  rw [Nat.factorization_mul he.ne' hg.ne', Nat.factorization_mul (row_pos n a).ne' (row_pos n b).ne',
    Nat.factorization_gcd hp.ne' (Q_pos n).ne', Finsupp.add_apply, Finsupp.add_apply,
    row_factorization h, row_factorization (by omega : a ≤ n), row_factorization (by omega : b ≤ n)]
  change _ = _ + min _ ((Q n).factorization p)
  rw [Q_factorization]
  split
  · rename_i hs
    obtain ⟨⟨hn,_⟩,hprime⟩ := mem_shell.mp hs
    have short : (a+b)*n < p^2 := by nlinarith
    have shortA := le.trans_lt short
    have shortB : b*n < p^2 := (Nat.mul_le_mul_right n (Nat.le_add_left b a)).trans_lt short
    have raw := Nat.choose_mul_factorial_mul_factorial le
    rw [show (a+b)*n-a*n = b*n by rw [add_mul, Nat.add_sub_cancel_left]] at raw
    have fac := congrArg (fun v : ℕ => v.factorization p) raw
    rw [Nat.factorization_mul (Nat.mul_pos hp (Nat.factorial_pos _)).ne' (Nat.factorial_ne_zero _),
      Nat.factorization_mul hp.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply, Finsupp.add_apply,
      factorial_short hprime shortA, factorial_short hprime shortB, factorial_short hprime short] at fac
    rw [min_eq_left (Nat.factorization_choose_le_one short)]
    omega
  · simp

theorem row_zero (n : ℕ) : row n 0 = 1 := by simp [row]

theorem row_one (n : ℕ) : row n 1 = 1 := by
  rcases eq_zero_or_pos n with rfl|hn
  · simp [row]
  rw [row_eq (show 1 ≤ n from hn)]
  exact prod_eq_one fun p hp => by rw [one_mul, Nat.div_eq_of_lt (mem_shell.mp hp).1.1, pow_zero]

theorem row_binomial {n m : ℕ} (hm : m ≤ n) :
    row n m = ∏ j ∈ Icc 1 m, Nat.gcd ((j*n).choose n) (Q n) := by
  induction m with
  | zero => simp [row_zero]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih (by omega),
      show m+1 = 1+m by omega, row_add (by omega : 1+m ≤ n), row_one, one_mul, one_mul]

theorem Cprod_binomial {N m : ℕ} (hm : m ≤ N) :
    Cprod N m = ∏ n ∈ Ico N (2*N), ∏ j ∈ Icc 1 m, Nat.gcd ((j*n).choose n) (Q n) :=
  prod_congr rfl fun _ hn => row_binomial (hm.trans (mem_Ico.mp hn).1)

theorem Cprod_double {N r : ℕ} (h : 2*r ≤ N) :
    Cprod N (2*r) = Cprod N r ^ 2 *
      ∏ n ∈ Ico N (2*N), Nat.gcd (Nat.centralBinom (r*n)) (Q n) := by
  rw [Cprod, Cprod, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun n hn => ?_
  have hr : r+r ≤ n := (two_mul r ▸ h : r+r ≤ N).trans (mem_Ico.mp hn).1
  rw [two_mul r, row_add hr, pow_two, Nat.centralBinom, ← mul_assoc, two_mul r]

end ElementaryRH
