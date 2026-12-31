-- Joseph M. Shunia. Small-prime lemmas adapted from GcdProduct.Arithmetic.
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Factorial

open Finset

namespace ElementaryRH

def G (n : ℕ) := Nat.gcd (Nat.centralBinom n) (n.factorial ^ 2)
def Q (n : ℕ) := Nat.centralBinom n / G n
def shell (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime
def row (n m : ℕ) := Nat.gcd (m*n).factorial (Q n ^ m)
def Cprod (N m : ℕ) := ∏ n ∈ Ico N (2*N), row n m
def Bprod (N : ℕ) := ∏ n ∈ Ico N (2*N), Q n
def L (N : ℕ) := ∑ n ∈ Ico N (2*N), n

theorem mem_shell {p n : ℕ} : p ∈ shell n ↔ (n < p ∧ p ≤ 2*n) ∧ p.Prime := by
  rw [shell, mem_filter, mem_Ioc]

theorem G_pos (n : ℕ) : 0 < G n :=
  Nat.gcd_pos_of_pos_left _ (Nat.centralBinom_pos n)

theorem log_two_mul_le_twice_div (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    Nat.log p (2 * n) ≤ 2 * (n / p) := by
  let k := n / p
  have hk : 1 ≤ k := (Nat.one_le_div_iff hp.pos).mpr hpn
  have hkp : k + 1 ≤ p ^ k :=
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))).trans (Nat.pow_le_pow_left hp.two_le k)
  have hpow : 2 * (k + 1) ≤ p ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]
    nlinarith [Nat.mul_self_le_mul_self hkp]
  have hn : n < p * (k + 1) := by
    have hmod := Nat.mod_lt n hp.pos
    have hdiv := Nat.mod_add_div n p
    dsimp [k]
    nlinarith
  have hlarge : 2 * n < p ^ (2 * k + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left p hpow
    nlinarith
  exact Nat.le_of_lt_succ
    (Nat.log_lt_of_lt_pow (by have := hp.two_le; omega) hlarge)

theorem div_le_factorization_factorial (n p : ℕ) (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
  have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  simpa using (single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)

theorem centralBinom_factorization_le_factorial_sq (n p : ℕ)
    (hp : p.Prime) (hpn : p ≤ n) :
    (Nat.centralBinom n).factorization p ≤ (n.factorial ^ 2).factorization p := by
  have hlog : (Nat.centralBinom n).factorization p ≤ Nat.log p (2 * n) :=
    Nat.factorization_choose_le_log
  have h := (hlog.trans (log_two_mul_le_twice_div n p hp hpn)).trans
    (Nat.mul_le_mul_left 2 (div_le_factorization_factorial n p hp))
  simpa using h

theorem G_factorization (n p : ℕ) :
    (G n).factorization p =
      if p ≤ n then (Nat.centralBinom n).factorization p else 0 := by
  rw [G, Nat.factorization_gcd (Nat.centralBinom_pos n).ne'
    (pow_ne_zero _ (Nat.factorial_ne_zero n))]
  change min ((Nat.centralBinom n).factorization p)
    ((n.factorial ^ 2).factorization p) = _
  by_cases hp : p.Prime
  · by_cases hpn : p ≤ n
    · rw [ite_eq_left hpn, min_eq_left (centralBinom_factorization_le_factorial_sq n p hp hpn)]
    · have hfac : n.factorial.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        exact fun h => hpn ((hp.dvd_factorial).mp h)
      simp [hpn, Nat.factorization_pow, hfac]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem centralBinom_large {n p : ℕ} (hp : p.Prime) (h : n < p) (hu : p ≤ 2*n) :
    n.centralBinom.factorization p = 1 := by
  have lt : 2*n < p^2 := by nlinarith [hp.two_le]
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega)
    (Nat.log_lt_of_lt_pow (by have := hp.two_le; omega) lt)]
  simp [Nat.Ico_succ_singleton, filter_singleton, Nat.mod_eq_of_lt h,
    show 2*n-n = n by omega, show p ≤ n+n by omega]

theorem shell_prod_pos (n : ℕ) (f : ℕ → ℕ) : 0 < ∏ p ∈ shell n, p ^ f p :=
  prod_pos fun _ hp => pow_pos (mem_shell.mp hp).2.pos _

theorem shell_prod_factorization (n : ℕ) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ shell n, q ^ f q).factorization p = if p ∈ shell n then f p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (mem_shell.mp hq).2.ne_zero)]
  have off : ∀ q ∈ shell n, q ≠ p → (q ^ f q).factorization p = 0 := by
    intro q hq h
    simp [Nat.factorization_pow, (mem_shell.mp hq).2.factorization, h]
  split
  · rename_i h
    rw [sum_eq_single_of_mem p h off, Nat.factorization_pow_self (mem_shell.mp h).2]
  · rename_i h
    exact sum_eq_zero fun q hq => off q hq (by rintro rfl; contradiction)

theorem G_mul_shell (n : ℕ) : G n * ∏ p ∈ shell n, p = n.centralBinom := by
  have hs := shell_prod_pos n (fun _ => 1)
  have hF := shell_prod_factorization n (fun _ => 1)
  simp only [pow_one] at hs hF
  apply Nat.eq_of_factorization_eq (Nat.mul_pos (G_pos n) hs).ne' (Nat.centralBinom_pos n).ne'
  intro p
  rw [Nat.factorization_mul (G_pos n).ne' hs.ne', Finsupp.add_apply, G_factorization, hF]
  by_cases hp : p.Prime
  · by_cases h : p ≤ n
    · simp [h, mem_shell, not_lt_of_ge h]
    · have hn := Nat.lt_of_not_ge h
      by_cases hu : p ≤ 2*n
      · simp [mem_shell, h, hn, hu, hp, centralBinom_large hp hn hu]
      · simp [mem_shell, h, hu, Nat.factorization_centralBinom_eq_zero_of_two_mul_lt
          (Nat.lt_of_not_ge hu)]
  · simp [mem_shell, hp, Nat.factorization_eq_zero_of_not_prime _ hp]

theorem Q_eq (n : ℕ) : Q n = ∏ p ∈ shell n, p :=
  Nat.div_eq_of_eq_mul_right (G_pos n) (G_mul_shell n).symm

theorem Q_pos (n : ℕ) : 0 < Q n := by
  rw [Q_eq]
  exact prod_pos fun _ hp => (mem_shell.mp hp).2.pos

theorem G_mul_Q (n : ℕ) : G n * Q n = n.centralBinom := by rw [Q_eq, G_mul_shell]

theorem row_pos (n m : ℕ) : 0 < row n m :=
  Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos _)

theorem Cprod_pos (N m : ℕ) : 0 < Cprod N m := prod_pos fun n _ => row_pos n m
theorem Bprod_pos (N : ℕ) : 0 < Bprod N := prod_pos fun n _ => Q_pos n

theorem factorial_short {p k : ℕ} (hp : p.Prime) (h : k < p^2) :
    k.factorial.factorization p = k / p := by
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) h)]
  simp [Nat.Ico_succ_singleton]

theorem Q_pow_factorization (n m p : ℕ) :
    (Q n ^ m).factorization p = if p ∈ shell n then m else 0 := by
  rw [Q_eq, ← prod_pow]
  exact shell_prod_factorization n (fun _ => m) p

theorem row_factorization {n m : ℕ} (hm : m ≤ n) (p : ℕ) :
    (row n m).factorization p = if p ∈ shell n then m*n/p else 0 := by
  rw [row,Nat.factorization_gcd (Nat.factorial_ne_zero _) (pow_ne_zero _ (Q_pos n).ne')]
  change min ((m*n).factorial.factorization p) ((Q n ^ m).factorization p) = _
  rw [Q_pow_factorization]
  split
  · rename_i h
    obtain ⟨⟨hn,_⟩,hp⟩ := mem_shell.mp h
    rw [factorial_short hp (by nlinarith : m*n < p^2), min_eq_left]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left m hn.le)).trans
      (Nat.le_of_eq (Nat.mul_div_cancel _ hp.pos))
  · simp

theorem row_eq {n m : ℕ} (hm : m ≤ n) :
    row n m = ∏ p ∈ shell n, p ^ (m*n/p) := by
  apply Nat.eq_of_factorization_eq (row_pos n m).ne' (shell_prod_pos n _).ne'
  intro p
  rw [row_factorization hm, shell_prod_factorization]

theorem Cprod_eq {N m : ℕ} (hm : m ≤ N) :
    Cprod N m = ∏ n ∈ Ico N (2*N), ∏ p ∈ shell n, p ^ (m*n/p) :=
  prod_congr rfl fun _ hn => row_eq (hm.trans (mem_Ico.mp hn).1)

theorem L_formula (N : ℕ) : L N = N * (3*N-1) / 2 := by
  have h := sum_range_add_sum_Ico (fun i => i) (show N ≤ 2*N by omega)
  change (∑ i ∈ range N, i) + L N = ∑ i ∈ range (2*N), i at h
  have e := congrArg (· * 2) h
  rw [add_mul, sum_range_id_mul_two, sum_range_id_mul_two] at e
  have eq : L N * 2 = N * (3*N-1) := by
    rcases eq_zero_or_pos N with h0|h0
    · subst N; rfl
    have a : N - 1 + 1 = N := by omega
    have b : 2*N - 1 + 1 = 2*N := by omega
    have c : 3*N - 1 + 1 = 3*N := by omega
    nlinarith [congrArg (N * ·) a, congrArg (N * ·) b, congrArg (N * ·) c]
  rw [← eq, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end ElementaryRH
