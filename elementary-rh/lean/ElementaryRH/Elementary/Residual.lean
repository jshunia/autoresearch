import ElementaryRH.Selberg.Symmetry

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y t h d A T : ℝ} {k n : ℕ}

def ratio (y : ℝ) := ψ (exp y) / exp y
def resid (y : ℝ) := ratio y - 1
def accum (y : ℝ) := invSum Λ (exp y)
def avg (a : ℕ → ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ∑ n ∈ inds (exp y), a n * f (y-log n)

theorem ratio_range (y : ℝ) : 0 ≤ ratio y ∧ ratio y ≤ 6 :=
  ⟨div_nonneg (psi_nonneg _) (exp_pos _).le,(div_le_iff₀ (exp_pos _)).mpr (psi_six (exp_pos _).le)⟩

theorem resid_bound (y : ℝ) : |resid y| ≤ 5 := by
  rw [resid,abs_le]
  constructor <;> linarith [ratio_range y]

theorem accum_sum (y : ℝ) : accum y = ∑ n ∈ inds (exp y), weight n := rfl

theorem accum_bound (hy : 0 ≤ y) : |accum y - y| ≤ 6 := by
  have h := mertens (one_le_exp_iff.mpr hy)
  rw [log_exp] at h
  exact h

theorem step_range (hn : n ∈ inds (exp y)) : 0 ≤ log n ∧ log n ≤ y := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1
  exact ⟨log_nonneg hn',(log_le_iff_le_exp (inds_pos hn)).mpr (inds_le (exp_pos _).le hn)⟩

theorem exp_step (hn : n ∈ inds (exp y)) : exp (y-log n) = exp y/n := by
  rw [exp_sub,exp_log (inds_pos hn)]

theorem avg_resid (y : ℝ) :
    avg weight resid y = avg weight ratio y - accum y := by
  simp only [avg,resid,mul_sub,mul_one,sum_sub_distrib,accum_sum]

theorem selberg_expansion (y : ℝ) :
    total symmLambda (exp y) / exp y =
      total (lnTimes Λ) (exp y) / exp y + avg weight ratio y := by
  have t : total symmLambda (exp y) =
      total (lnTimes Λ) (exp y) + total (Λ * Λ : ArithmeticFunction ℝ) (exp y) := by
    simp only [total,symmLambda,ArithmeticFunction.add_apply,sum_add_distrib]
  rw [t,add_div,total_mul (exp_pos y).le,sum_div,avg]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [ratio,exp_step hn,weight]
  change Λ n * ψ (exp y/n) / exp y = _
  have := inds_pos hn
  field_simp

theorem residual_estimate (hy : 0 ≤ y) :
    |y * resid y + avg weight resid y| ≤ 368 := by
  have p := one_le_exp_iff.mpr hy
  have e : |total symmLambda (exp y) / exp y - 2*y| ≤ 338 := by
    have h := selberg_symmetry p
    rw [log_exp] at h
    rw [show total symmLambda (exp y) / exp y - 2*y =
      (total symmLambda (exp y) - 2*exp y*y)/exp y by field_simp,abs_div,abs_of_pos (exp_pos _)]
    exact (div_le_iff₀ (exp_pos _)).mpr h
  have u : |total (lnTimes Λ) (exp y) / exp y - y*ratio y| ≤ 24 := by
    have h := log_moment p
    rw [log_exp] at h
    rw [ratio,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (exp_pos _)]
    exact (div_le_iff₀ (exp_pos _)).mpr h
  rw [selberg_expansion] at e
  rw [avg_resid,resid,abs_le]
  constructor <;> linarith [abs_le.mp e,abs_le.mp u,abs_le.mp (accum_bound hy)]

theorem mass_split (f : ℝ → ℝ) (y : ℝ) :
    avg mass f y =
      (∑ n ∈ inds (exp y), weight n * log n * f (y-log n)) + avg weight (avg weight f) y := by
  have t := raw_sum (exp_pos y).le Λ Λ (fun n => f (y-log n)/n)
  have e : avg weight (avg weight f) y =
      ∑ n ∈ inds (exp y), (Λ * Λ : ArithmeticFunction ℝ) n * (f (y-log n)/n) := by
    rw [t,avg]
    refine sum_congr rfl fun n hn => ?_
    rw [avg,exp_step hn,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.cast_mul,log_mul (inds_pos hn).ne' (inds_pos hk).ne',← sub_sub,weight,weight]
    ring
  rw [e,← sum_add_distrib,avg]
  refine sum_congr rfl fun n _ => ?_
  rw [mass,symmLambda,ArithmeticFunction.add_apply,lnTimes_at,weight]
  ring

end ElementaryRH.Selberg
