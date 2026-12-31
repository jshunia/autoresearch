import ElementaryRH.Selberg.Difference

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y : ℝ} {n m : ℕ}

theorem flip (hx : 0 ≤ x) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ inds x, ∑ k ∈ inds (x/d), f d k) =
    ∑ k ∈ inds x, ∑ d ∈ inds (x/k), f d k := by
  rw [← rearrange hx f,← rearrange hx (fun k d => f d k)]
  refine sum_congr rfl fun n _ => ?_
  have t (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      p.swap ∈ n.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal] at hp ⊢
    exact ⟨(mul_comm _ _).trans hp.1,hp.2⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) t t
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem simple_total (x : ℝ) : total simpleTerm x =
    2*(invSum ArithmeticFunction.log x - invSum (ζ:ArithmeticFunction ℝ) x) := by
  rw [total,invSum,invSum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  simp [simpleTerm,ArithmeticFunction.zeta_apply,(mem_Ioc.mp hk).1.ne',sub_div]

theorem simple_convolution (hx : 1 ≤ x) :
    (∑ d ∈ inds x, muR d/d * total simpleTerm (x/d)) = 2*(invSum Λ x - 1) := by
  have p := zero_le_one.trans hx
  have a := invSum_mul p muR ArithmeticFunction.log
  have b := invSum_mul p muR (ζ:ArithmeticFunction ℝ)
  rw [muR,ArithmeticFunction.moebius_mul_log_eq_vonMangoldt] at a
  rw [muR,ArithmeticFunction.coe_moebius_mul_coe_zeta,invSum_unit hx] at b
  rw [a,b,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun d _ => by rw [simple_total,muR]; ring

theorem small_convolution (hx : 0 ≤ x) :
    |∑ d ∈ inds x, muR d/d * total remainder (x/d)| ≤ 292 := by
  simp_rw [total,mul_sum]
  rw [flip hx (fun d k => muR d/d * remainder k)]
  simp_rw [← sum_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun k => 2*|remainder k|) ?_).trans ?_)
  · intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (inv_mu_bound (inds_div hx hk)) (abs_nonneg _)
  · rw [← mul_sum]
    unfold inds
    linarith [abs_remainder ⌊x⌋₊]

def mainSum (x : ℝ) := ∑ d ∈ inds x, muR d/d * squareMean ⌊x/d⌋₊

theorem mainSum_bound (hx : 1 ≤ x) : |mainSum x - 2 * log x| ≤ 306 := by
  have e : mainSum x = 2 * (invSum Λ x-1) + ∑ d ∈ inds x, muR d/d * total remainder (x/d) := by
    rw [← simple_convolution hx,← sum_add_distrib,mainSum]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_add,total,total,← sum_add_distrib]
    congr 1
    rw [← sum_changeMean]
    exact sum_congr rfl fun k _ => by rw [remainder,add_sub_cancel]
  rw [e,abs_le]
  constructor <;> linarith [abs_le.mp (small_convolution (zero_le_one.trans hx)),abs_le.mp (mertens hx)]

theorem mainSum_error (hx : 1 ≤ x) :
    |total symmLambda x - x * mainSum x| ≤ 32*x := by
  have p := zero_le_one.trans hx
  rw [symmetry,total_mul p,mainSum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun d : ℕ => log (x/d)^2) ?_).trans
    (quotient_log_sq p))
  intro d hd
  rw [square_total]
  change |muR d * squareSum ⌊x/d⌋₊ - _| ≤ _
  rw [show x*(muR d/d * squareMean ⌊x/d⌋₊) = muR d * (x/d * squareMean ⌊x/d⌋₊) by ring,
    ← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_abs d)).trans (mean_error (inds_div p hd))

theorem selberg_symmetry (hx : 1 ≤ x) :
    |total symmLambda x - 2*x*log x| ≤ 338*x := by
  rw [show total symmLambda x - 2*x*log x =
    total symmLambda x - x*mainSum x + x*(mainSum x-2*log x) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hx)]
  linarith [mainSum_error hx,mul_le_mul_of_nonneg_left (mainSum_bound hx) (zero_le_one.trans hx)]

end ElementaryRH.Selberg
