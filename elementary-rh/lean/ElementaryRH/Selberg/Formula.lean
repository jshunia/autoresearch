import ElementaryRH.Selberg.Divisors

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

def lnTimes (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => log n * f n,by simp⟩

theorem lnTimes_at (f : ArithmeticFunction ℝ) (n : ℕ) : lnTimes f n = log n * f n := rfl

theorem lnTimes_mul (f g : ArithmeticFunction ℝ) :
    lnTimes (f*g) = lnTimes f * g + f * lnTimes g := by
  ext n
  rw [lnTimes_at,ArithmeticFunction.mul_apply,mul_sum,ArithmeticFunction.add_apply,
    ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨e,h⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  subst n
  obtain ⟨l,u⟩ := mul_ne_zero_iff.mp h
  rw [Nat.cast_mul,log_mul (by exact_mod_cast l : (p.1:ℝ) ≠ 0)
    (by exact_mod_cast u : (p.2:ℝ) ≠ 0),lnTimes_at,lnTimes_at]
  ring

def symmLambda := lnTimes Λ + Λ * Λ

theorem symmetry : symmLambda = (μ : ArithmeticFunction ℝ) * lnTimes ArithmeticFunction.log := by
  have a : lnTimes (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    ext n
    rcases eq_zero_or_pos n with rfl|h
    · simp
    · simp [lnTimes_at,ArithmeticFunction.zeta_apply,h.ne']
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta,lnTimes_mul,a,mul_add,
    mul_left_comm (μ : ArithmeticFunction ℝ) (lnTimes Λ),ArithmeticFunction.coe_moebius_mul_coe_zeta,
    mul_one,mul_left_comm (μ : ArithmeticFunction ℝ) Λ,ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  rfl

theorem symmLambda_nonneg (n : ℕ) : 0 ≤ symmLambda n := by
  rw [symmLambda,ArithmeticFunction.add_apply,lnTimes_at,ArithmeticFunction.mul_apply]
  have hn : 0 ≤ log n := vonMangoldt_nonneg.trans ArithmeticFunction.vonMangoldt_le_log
  exact add_nonneg (mul_nonneg hn vonMangoldt_nonneg)
    (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

def mass (n : ℕ) := symmLambda n / n

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  div_nonneg (symmLambda_nonneg _) (Nat.cast_nonneg _)

def muR : ArithmeticFunction ℝ := μ

theorem mu_abs (n : ℕ) : |muR n| ≤ 1 := by
  rw [muR,ArithmeticFunction.intCoe_apply,← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

variable {x y : ℝ} {n m : ℕ}

theorem inv_mu_bound (hx : 1 ≤ x) : |invSum muR x| ≤ 2 := by
  have p := zero_lt_one.trans_le hx
  have e : (∑ d ∈ inds x, muR d * (⌊x/d⌋₊:ℝ)) = 1 := by
    simp_rw [← total_ones,← total_mul p.le,muR,ArithmeticFunction.coe_moebius_mul_coe_zeta,
      total_unit hx]
  have t : |x*invSum muR x - 1| ≤ x := by
    rw [invSum,mul_sum,← e,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
    · intro d hd
      rw [show x * (muR d / d) - muR d * (⌊x/d⌋₊:ℝ) =
        muR d * (x/d - ⌊x/d⌋₊) by ring,abs_mul]
      have l := Nat.floor_le (show 0 ≤ x/(d:ℝ) by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr l) (mu_abs d)).trans
        (by linarith [Nat.lt_floor_add_one (x/(d:ℝ))])
    · rw [sum_const,inds_card,nsmul_eq_mul,mul_one]
      exact Nat.floor_le p.le
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ p).mp <;> linarith [abs_le.mp t]

end ElementaryRH.Selberg
