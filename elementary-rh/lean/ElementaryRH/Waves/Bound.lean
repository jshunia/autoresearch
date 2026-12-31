import ElementaryRH.Waves.Response

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

open Spectral

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}
variable {z p : ℂ}

theorem wave_real (t : ℝ) (z : ℂ) (x : ℝ) : wave t z x = z.re * exp (-t*x) := by
  rw [wave,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem wave_zero (x y : ℝ) : wave 0 (1/(2*frequency y)) x = massTerm y / 4 := by
  rw [wave,neg_zero,zero_mul,Complex.exp_zero,mul_one,mul_comm (2:ℂ),← div_div,
    ← Complex.ofReal_ofNat (n:=2),Complex.div_ofReal_re,Complex.div_re,Complex.normSq_apply]
  simp only [Complex.one_re,Complex.one_im,frequency,one_mul,zero_mul,zero_div,add_zero,massTerm]
  rw [show (1:ℝ)/2 * (1/2)+y*y = 1/4+y^2 by ring]
  ring

theorem wave_two (x y : ℝ) :
    |wave 2 (1/(2*(2-frequency y))) x| ≤ massTerm y * exp (-2*x) := by
  rw [show wave 2 = wave ((2:ℝ):ℂ) by norm_num,wave_real,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_comm (2:ℂ),← div_div,← Complex.ofReal_ofNat (n:=2),Complex.div_ofReal_re,Complex.div_re,
    Complex.normSq_apply]
  norm_num [frequency,massTerm]
  simp only [← sq y]
  rw [abs_of_nonneg (by positivity)]
  field_simp
  nlinarith [sq_nonneg y]

theorem wave_variable (x y : ℝ) :
    |wave (frequency y) (1/(frequency y*(frequency y-2))) x| ≤ massTerm y * exp (-(1/2)*x) := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.neg_re]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [norm_div,norm_one,norm_mul,massTerm]
  have e : 1/4+y^2 = ‖frequency y‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [frequency]
    ring
  apply one_div_le_one_div_of_le (by positivity)
  rw [e,sq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  norm_num [frequency]

theorem response_bound (x y : ℝ) :
    |response y x - massTerm y / 4| ≤ massTerm y * (exp (-(1/2)*x) + exp (-2*x)) := by
  rw [response,wave_zero,add_assoc,add_sub_cancel_left,mul_add,add_comm (massTerm y * exp (-(1/2)*x))]
  exact (abs_add_le _ _).trans (add_le_add (wave_two ..) (wave_variable ..))

def oscillatory (r : FiniteRoots) (x : ℝ) := ∑ i ∈ r.kept, response (r.node i).im x

theorem oscillatory_lap (ht : 0 < t) (r : FiniteRoots) :
    Transform t (oscillatory r) (r.total (t+1/2) / (t*(t+2))) := by
  rw [total_eq,Finset.sum_div]
  exact Transform.sum (F:=fun i => response (r.node i).im) _ fun _ _ => response_lap ht _

theorem oscillatory_bound (r : FiniteRoots) (x : ℝ) :
    |oscillatory r x - r.mass/4| ≤ r.mass * (exp (-(1/2)*x) + exp (-2*x)) := by
  rw [oscillatory,FiniteRoots.mass,Finset.sum_div,← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => response_bound ..)

end ElementaryRH.Laplace
