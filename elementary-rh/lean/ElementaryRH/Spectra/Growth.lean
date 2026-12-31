import ElementaryRH.Spectra.Even

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

open Moments
variable {R x t : ℝ} {z w : ℂ}

theorem growth_log (hR : 1 ≤ R) (hx : 1 ≤ x) :
    -(π*x) + (1/2+2*R)*halfLog x ≤ 3*R*√R + (-1)*x := by
  have p := zero_lt_one.trans_le hx
  have q := zero_lt_one.trans_le hR
  have u := log_le_self (div_nonneg p.le q.le)
  rw [log_div p.ne' q.ne'] at u
  have e := mul_le_mul_of_nonneg_left u q.le
  rw [mul_div_cancel₀ _ q.ne'] at e
  have f := mul_le_mul_of_nonneg_left (Selberg.log_sqrt_bound q.le) q.le
  have l := mul_le_mul_of_nonneg_right pi_gt_three.le p.le
  unfold halfLog
  linarith [show 0 ≤ R*√R by positivity,log_le_self p.le]

theorem growth_heat (hR : 1 ≤ R) (hx : 1 ≤ x) :
    Lheat (1/2+2*R) x ≤ (2*exp (3*R*√R))*exp ((-1)*x) := by
  have p := zero_lt_one.trans_le hx
  have u : heatRay x ≤ 2*exp (-(π*x)) := by
    apply (div_le_self (heat_pos p).le hx).trans
    apply (heat_bound hx).trans
    gcongr
    norm_num
  rw [Lheat]
  apply (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (growth_log hR hx)) (by norm_num)

theorem growth_I (hR : 1 ≤ R) :
    (I (1/2+((2*R:ℝ):ℂ))).re ≤ 2 * exp (3*R*√R) := by
  have p : (-1:ℝ)<0 := by norm_num
  rw [← Complex.ofReal_one,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div,
    ← Complex.ofReal_add,I_real,Complex.ofReal_re]
  apply (setIntegral_mono_on (Lheat_int _) ((integrableOn_exp_mul_Ioi p (1:ℝ)).const_mul
    (2*exp (3*R*√R))) measurableSet_Ioi (fun x hx => growth_heat hR (le_of_lt hx))).trans
  rw [integral_const_mul,integral_exp_mul_Ioi p]
  simp only [mul_one,div_neg,div_one,neg_neg]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by norm_num))

theorem poly_factor (hz : ‖z‖ ≤ R) : ‖z^2-1/4‖ ≤ R^2+1 := by
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_div,norm_one,Complex.norm_ofNat]
  gcongr
  norm_num

theorem exp_growth (hR : 1 ≤ R) :
    1 + ((2*R)^2+1)*(2*exp (3*R*√R)+2*exp (3*R*√R)) ≤ exp (26*R*√R) := by
  have p := one_le_sqrt.mpr hR
  have q := one_le_mul_of_one_le_of_one_le hR p
  have l := le_mul_of_one_le_right (zero_le_one.trans hR) p
  have u : 21 ≤ exp (21*R*√R) := by linarith [add_one_le_exp (21*R*√R)]
  have v : R^2 ≤ exp (2*R*√R) := by
    rw [show 2*R*√R = R*√R + R*√R by ring,exp_add,sq]
    exact mul_self_le_mul_self (zero_le_one.trans hR) (by linarith [add_one_le_exp (R*√R)])
  have w := one_le_exp_iff.mpr (by linarith : 0 ≤ 3*R*√R)
  have r : 1 ≤ R^2 := one_le_pow₀ hR
  calc
    _ ≤ 21*R^2*exp (3*R*√R) := by nlinarith [one_le_mul_of_one_le_of_one_le r w]
    _ ≤ exp (21*R*√R)*exp (2*R*√R)*exp (3*R*√R) := by gcongr
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem approx_growth (l : ℕ) (R : ℝ) (hR : 1 ≤ R) (z : ℂ) (hz : ‖z‖ = 2*R) :
    ‖(approx l).eval z‖ ≤ exp (26*R*√R) := by
  have e := (partial_le l hz.le).trans (growth_I hR)
  have d := (partial_le l ((norm_neg z).trans hz).le).trans (growth_I hR)
  rw [approx_eval]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul]
  exact (add_le_add_right (mul_le_mul (poly_factor hz.le)
    ((norm_add_le _ _).trans (add_le_add e d)) (norm_nonneg _) (by positivity)) _).trans
      (exp_growth hR)

end ElementaryRH.Spectral
