import ElementaryRH.Location.RealSum

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Chebyshev
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg)

variable {a b x y : ℝ} {s : ℂ}

def dev (y : ℝ) := ψ (exp y) - exp y
def W := moment (volume.restrict (Set.Ici 0)) dev (fun y => -y)

theorem dev_meas : Measurable dev :=
  (psi_mono.measurable.comp continuous_exp.measurable).sub continuous_exp.measurable

theorem exp_scale (y : ℝ) : scale (exp y) = exp (y/2) * (1+y)^810 := by
  rw [scale,growth,log_exp,sqrt_eq_rpow,rpow_def_of_pos (exp_pos _),log_exp,mul_one_div]

theorem power_decay (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun y : ℝ => y^n * exp (-(b*y))) (Set.Ici 0) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  simpa only [add_sub_cancel_right,rpow_natCast] using
    gamma_integrable (by positivity : 0 < (n:ℝ)+1) hb

theorem power_sum_bound (hy : 0 ≤ y) (n : ℕ) :
    (1+y)^n ≤ 2^n * (1+y^n) := by
  rcases le_total y 1 with a|a
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+y ≤ 2) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+y ≤ 2*y) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem dev_table (hG : CentralBound) : Table (volume.restrict (Set.Ici 0)) dev (fun t => -t) (Set.Ioi (1/2)) := by
  obtain ⟨C,hC,h⟩ := prime_error_of_gcd hG
  refine ⟨dev_meas,measurable_id.neg,isOpen_Ioi,fun a ha => ?_⟩
  have p : 0 < a-1/2 := sub_pos.mpr ha
  have i := ((power_decay p 0).add (power_decay p 810)).const_mul (C*2^810)
  have := dev_meas
  refine i.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  change 0 ≤ y at hy
  have q := h _ (one_le_exp_iff.mpr hy)
  rw [exp_scale] at q
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  simp only [Pi.add_apply,pow_zero,one_mul]
  apply (mul_le_mul_of_nonneg_right q (exp_pos _).le).trans
  have e : exp (y/2) * exp (a * -y) = exp (-((a-1/2)*y)) := by
    rw [← exp_add]; congr 1; ring
  calc
    _ = C * (1+y)^810 * exp (-((a-1/2)*y)) := by rw [← e]; ac_rfl
    _ ≤ C * (2^810*(1+y^810)) * exp (-((a-1/2)*y)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (power_sum_bound hy _) hC) (exp_pos _).le
    _ = _ := by rw [mul_assoc C,mul_assoc,add_mul,one_mul]; ac_rfl

theorem W_expanded (hG : CentralBound) (_ha : 1 < a) : Expanded W a (a-1/2) :=
  (dev_table hG).expand (fun t ht => (by linarith [ht.1] : 1/2 < t))

theorem W_cont (hG : CentralBound) (hs : 1/2 < s.re) : ContinuousAt W s := (dev_table hG).cont hs

end ElementaryRH.Moments
