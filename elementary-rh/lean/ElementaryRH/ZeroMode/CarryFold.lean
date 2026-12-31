import ElementaryRH.Scales.Uniform
import ElementaryRH.Shunia.CarryAverage

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

theorem signal_F : Signal F 12 := ⟨F_measurable,F_bound⟩

def foldF (K a y v x : ℝ) := (carry v:ℂ) * packet F K a (y-v) x

theorem foldF_integrable (K a y : ℝ) :
    Integrable (Function.uncurry (foldF K a y)) (volume.prod volume) := by
  have e : Function.uncurry (foldF K a y) = fun p : ℝ × ℝ =>
      (carry p.1:ℂ) * tiltedHat (a*K) p.2 * ↑(F (y-p.1+K*p.2)) := by
    funext p
    rw [Function.uncurry,foldF,packet_eq,mul_assoc]
  rw [e]
  apply ((carry_integrable.ofReal (𝕜:=ℂ)).mul_prod (tiltedHat_int _)).mul_bdd (c:=12)
  · apply Measurable.aestronglyMeasurable
    have := F_measurable
    fun_prop
  · exact Eventually.of_forall fun p => by rw [Complex.norm_real,Real.norm_eq_abs]; exact F_bound _

theorem foldF_left (K a y v : ℝ) :
    (∫ x, foldF K a y v x) = (carry v:ℂ) * Z F K a (y-v) 0 := by
  simp only [foldF,Z,ft_eq,phase_zero,one_mul,integral_const_mul]

theorem foldF_right (K a y x : ℝ) :
    (∫ v, foldF K a y v x) =
      tiltedHat (a*K) x * ↑(∫ v, carry v * F (y+K*x-v)) := by
  rw [← integral_complex_ofReal,← integral_const_mul]
  congr 1
  funext v
  rw [foldF,packet_eq,Complex.ofReal_mul,show y+K*x-v=y-v+K*x by ring,mul_left_comm]

theorem carryZ_int (K a y : ℝ) : Integrable (fun v => (carry v:ℂ) * Z F K a (y-v) 0) := by
  have h : Integrable (fun v => ∫ x, foldF K a y v x) := (foldF_integrable K a y).integral_prod_left
  simpa only [foldF_left] using h

variable {a K R M y H η ε : ℝ}

theorem tilt_unit (hk : 0 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    |a*K*x| ≤ K := by
  rw [abs_mul,abs_of_nonneg (mul_nonneg ha hk)]
  exact (mul_le_of_le_one_right (mul_nonneg ha hk) hx).trans (mul_le_of_le_one_left hk ha')

theorem foldF_norm (hk : 0 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : K ≤ y) (x : ℝ) :
    ‖∫ v, foldF K a y v x‖ ≤ hat x * (10*exp (2*K) * ((1+y)*exp (-y))) := by
  rw [foldF_right,tiltedHat]
  rcases le_total 1 |x| with hx|hx
  · simp [hat_off hx]
  have xk : |K*x| ≤ K := by
    rw [abs_mul,abs_of_nonneg hk]
    exact mul_le_of_le_one_right hk hx
  obtain ⟨l,u⟩ := abs_le.mp xk
  have hy' : 0 ≤ y+K*x := by linarith
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (hat_le _).1,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_eq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hat_le _).1
  have hm := exp_le_exp.mpr ((le_abs_self _).trans (tilt_unit hk ha ha' hx))
  apply (mul_le_mul hm (equation5 hy') (abs_nonneg _) (exp_pos _).le).trans
  calc
    _ ≤ exp K * (10*(1+y)*exp (-y+K)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by linarith)
    _ = _ := by rw [two_mul,exp_add,exp_add]; ring

theorem foldF_bound (hk : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : K ≤ y) :
    ‖∫ v, (carry v:ℂ) * Z F K a (y-v) 0‖ ≤ 10*exp (2*K) * gauge K R 0 y := by
  have d : 0 ≤ K := zero_le_one.trans hk
  have h : 0 ≤ y := d.trans hy
  simp_rw [← foldF_left]
  rw [integral_integral_swap (foldF_integrable K a y)]
  refine (norm_integral_le_of_norm_le (hat_int.mul_const _) (Eventually.of_forall
    (foldF_norm d ha ha' hy))).trans ?_
  rw [integral_mul_const,hat_mass,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [gauge,max_eq_left h]
  apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · exact (show 1+y ≤ K+y by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  · linarith [level_base (zero_lt_one.trans_le hk) R 0 y,le_max_right ((y-R)/2) 0]

end ElementaryRH
