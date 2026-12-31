import ElementaryRH.Primitive.Band
import ElementaryRH.ShellLimits.Prices

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

open Laplace (band band_int band_difference)

def variation (x : ℝ) := logAccum (x+c) + logAccum x
def mesh (N : ℕ) := block (fun n => n * F (log n)) N
def mainBand (N : ℕ) := band (log (2*N)) - band (log N)

theorem F_accum (x : ℝ) : F x = logAccum (x+c) - logAccum x - c := by
  rw [Laplace.F_shift,Laplace.H,Laplace.H]
  ring

theorem variation_mono : Monotone variation :=
  (logAccum_mono.comp (monotone_id.add_const c)).add logAccum_mono

theorem variation_bound (x : ℝ) : variation (x+c) - variation x ≤ 26 := by
  have h := (abs_le.mp (F_bound x)).2
  have e := (abs_le.mp (F_bound (x+c))).2
  rw [F_accum] at h e
  unfold variation
  linarith [c_le]

theorem F_variation (h : t ∈ Set.Icc a b) : |F t - F a| ≤ variation b - variation a := by
  rw [F_accum,F_accum,variation,variation,abs_le]
  have u := logAccum_mono h.1
  have v := logAccum_mono h.2
  have p := logAccum_mono (show a+c ≤ t+c by linarith [h.1])
  have q := logAccum_mono (show t+c ≤ b+c by linarith [h.2])
  constructor <;> linarith

theorem exp_integral (hx : 0 < x) :
    (∫ t in log x..log (x+1), exp (2*t)) = x+1/2 := by
  rw [intervalIntegral.integral_comp_mul_left exp (by norm_num : (2:ℝ) ≠ 0),
    integral_exp,smul_eq_mul,two_mul,two_mul,exp_add,exp_add,exp_log (by positivity : 0 < x+1),
    exp_log hx]
  ring

theorem band_cell (hx : 0 < x) :
    |band (log (x+1))-band (log x)-x*F (log x)| ≤
      (variation (log (x+1))-variation (log x)) * (x+1/2) + 6 := by
  let u := log x
  let v := log (x+1)
  have h : u ≤ v := log_le_log hx (by linarith)
  have j : IntervalIntegrable (fun t => exp (2*t)) volume u v :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have d : |band v - band u - F u*(x+1/2)| ≤ (variation v - variation u)*(x+1/2) := by
    rw [band_difference,← exp_integral hx,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (band_int ..) (j.const_mul _),
      ← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le h _ (j.const_mul _)
    filter_upwards with t ht
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (F_variation ⟨ht.1.le,ht.2⟩) (exp_pos _).le
  apply (abs_sub_le _ (F u*(x+1/2)) _).trans
  refine add_le_add d ?_
  change |F u*(x+1/2)-x*F u| ≤ 6
  rw [show F u*(x+1/2)-x*F u = F u/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [F_bound u]

theorem mesh_bound (hN : 0 < N) : |mainBand N - mesh N| ≤ 58*N := by
  have u : N ≤ 2*N := by omega
  let A (n : ℕ) := band (log n)
  let V (n : ℕ) := variation (log n)
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  have e : mainBand N = A (2*N)-A N := by simp [mainBand,A]
  have d : V (2*N) - V N ≤ 26 := by
    simp only [V,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num : (2:ℝ) ≠ 0) p.ne',add_comm (log 2)]
    exact variation_bound (log N)
  rw [e,← sum_Ico_sub A u,mesh,block,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ Ico N (2*N), ((V (n+1)-V n)*(2*N:ℝ)+6) := by
      apply sum_le_sum
      intro n hn
      have q : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le (mem_Ico.mp hn).1
      have r : (n:ℝ)+1 ≤ 2*N := by exact_mod_cast (mem_Ico.mp hn).2
      simp only [V,A,Nat.cast_add,Nat.cast_one]
      apply (band_cell q).trans
      exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith)
        (sub_nonneg.mpr (variation_mono (log_le_log q (by linarith))))) _
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,sum_Ico_sub V u,sum_const,Nat.card_Ico,show 2*N-N=N by omega,
        nsmul_eq_mul]
      nlinarith

end ElementaryRH.Comparison
