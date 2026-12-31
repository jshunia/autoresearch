import ElementaryRH.RealMoments.ODE
import ElementaryRH.ThetaGrid.Theta
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def halfLog (x : ℝ) := log x / 2
def ray (b x : ℝ) := exp (-(b*x))/x

def J := moment (volume.restrict (Set.Ioi 0)) (ray π) halfLog
def Jdot := dot (volume.restrict (Set.Ioi 0)) (ray π) halfLog

theorem halfLog_meas : Measurable halfLog := measurable_log.div_const _
theorem ray_meas (b : ℝ) : Measurable (ray b) := by unfold ray; fun_prop

theorem real_power (hx : 0 < x) (a : ℝ) : exp (a * halfLog x) = x ^ (a/2) := by
  rw [rpow_def_of_pos hx,halfLog]
  congr 1
  ring

theorem real_ray (hx : 0 < x) (b a : ℝ) :
    ray b x * exp (a * halfLog x) = x ^ (a/2-1) * exp (-(b*x)) := by
  rw [real_power hx,rpow_sub hx,rpow_one,ray]
  ring

theorem gamma_integrable (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a-1) * exp (-(b*x))) (Set.Ioi 0) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi ha hb
  by_contra e
  rw [integral_undef e] at h
  exact (mul_pos (rpow_pos_of_pos (by positivity) a) (Gamma_pos_of_pos ha)).ne h

theorem ray_table (hb : 0 < b) :
    Table (volume.restrict (Set.Ioi 0)) (ray b) halfLog (Set.Ioi 0) := by
  refine ⟨ray_meas b,halfLog_meas,isOpen_Ioi,fun a ha => ?_⟩
  change 0 < a at ha
  exact (gamma_integrable (show 0 < a/2 by positivity) hb).congr_fun
    (fun _ hx => (real_ray hx b a).symm) measurableSet_Ioi

theorem complex_power (hx : 0 < x) (s : ℂ) :
    Complex.exp (s * ↑(halfLog x)) = (x:ℂ)^(s/2) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),← Complex.ofReal_log hx.le,halfLog]
  push_cast
  congr 1
  ring

theorem ray_cpow (hx : 0 < x) (s : ℂ) (b : ℝ) :
    term (ray b) halfLog s x = (x:ℂ) ^ (s/2-1) * Complex.exp (-(↑b*↑x)) := by
  rw [term,complex_power hx,ray,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.cpow_sub _ _ (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),
    Complex.cpow_one]
  ring

theorem J_formula (hs : 0 < s.re) :
    J s = (1/(π:ℂ))^(s/2) * Complex.Gamma (s/2) := by
  have p : 0 < (s/2).re := by simp [hs]
  rw [J,moment,← Complex.integral_cpow_mul_exp_neg_mul_Ioi p pi_pos]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => ray_cpow hx ..

theorem J_nonzero (hs : 0 < s.re) : J s ≠ 0 := by
  rw [J_formula hs,Complex.cpow_def_of_ne_zero (by exact_mod_cast
    (show (1/π:ℝ) ≠ 0 by positivity) : (1/(π:ℂ)) ≠ 0)]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (by simp [hs]))

theorem J_shift (hs : 0 < s.re) :
    J (s+2) = (1/(π:ℂ)) * (s/2) * J s := by
  have p : (s/2) ≠ 0 := ne_of_apply_ne Complex.re (by simp [hs.ne'])
  rw [J_formula (by simp; linarith : 0 < (s+2).re),J_formula hs,
    show (s+2)/2 = s/2+1 by ring,Complex.Gamma_add_one _ p,
    Complex.cpow_add _ _ (by exact_mod_cast (show (1/π:ℝ) ≠ 0 by positivity) : (1/(π:ℂ)) ≠ 0),
    Complex.cpow_one]
  ring

theorem ray_integral (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Set.Ioi 0, ray b x * exp (a*halfLog x)) = (1/b)^(a/2)*Gamma (a/2) := by
  refine (setIntegral_congr_fun measurableSet_Ioi fun x hx => real_ray hx b a).trans ?_
  exact integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hb

end ElementaryRH.Moments
