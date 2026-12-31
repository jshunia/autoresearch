import ElementaryRH.Location.Critical

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def adjusted : ℝ → ℂ :=
  (Set.Ioi 1).indicator (fun x => ((1+2*heat x:ℝ):ℂ) - 1) +
  (Set.Ioo 0 1).indicator (fun x => ((1+2*heat x:ℝ):ℂ) - ↑(x ^ (-(1/2):ℝ)))

def integrand (s : ℂ) (x : ℝ) := (x:ℂ)^(s/2-1) * adjusted x
def integralPart (s : ℂ) := (∫ x in Set.Ioi 0, integrand s x) / 2

theorem integrand_eq (s : ℂ) (hx : 0 < x) :
    integrand s x = (Complex.exp (s * ↑(halfLog x)) / ↑x) * adjusted x := by
  rw [integrand,complex_power hx,Complex.cpow_sub _ _
    (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),Complex.cpow_one]

theorem integrand_high (s : ℂ) (hx : 1 < x) :
    integrand s x = 2 * term heatRay halfLog s x := by
  rw [integrand_eq s (zero_lt_one.trans hx),adjusted,Pi.add_apply,
    Set.indicator_of_mem (Set.mem_Ioi.mpr hx),Set.indicator_of_notMem (Set.notMem_Ioo_of_ge hx.le),
    term,heatRay]
  push_cast
  ring

theorem adjusted_inv (hx : 1 < x) : adjusted x⁻¹ = ↑(2 * √x * heat x : ℝ) := by
  have p := zero_lt_one.trans hx
  have e := inv_lt_one_of_one_lt₀ hx
  rw [adjusted,Pi.add_apply,Set.indicator_of_notMem (Set.notMem_Ioi.mpr e.le),
    Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨inv_pos.mpr p,e⟩),zero_add,
    ← Complex.ofReal_sub,inv_rpow p.le,rpow_neg p.le,inv_inv,← sqrt_eq_rpow]
  have h := binomial_theta p
  rw [one_div] at h
  exact congrArg Complex.ofReal (by linarith)

theorem integrand_flip (s : ℂ) (hx : 1 < x) :
    ((x^2)⁻¹:ℝ) • integrand s x⁻¹ = 2 * term heatRay halfLog (1-s) x := by
  have p := zero_lt_one.trans hx
  have e : Complex.exp ((1-s)*↑(halfLog x)) =
      ↑(√x) * Complex.exp (s*↑(halfLog x⁻¹)) := by
    rw [sub_mul,Complex.exp_sub,one_mul,← Complex.ofReal_exp,
      show exp (halfLog x) = √x by rw [← one_mul (halfLog x),real_power p,← sqrt_eq_rpow],
      show halfLog x⁻¹ = -halfLog x by rw [halfLog,log_inv,halfLog,neg_div],
      Complex.ofReal_neg,mul_neg,Complex.exp_neg,div_eq_mul_inv]
  rw [Complex.real_smul,integrand_eq s (inv_pos.mpr p),adjusted_inv hx,term,e,heatRay]
  push_cast
  have h : (x:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp

theorem high_int (s : ℂ) : IntegrableOn (fun x => 2 * term heatRay halfLog s x) (Set.Ioi 1) :=
  (heat_table.integrable (Set.mem_univ _)).const_mul _

theorem low_int (s : ℂ) : IntegrableOn (integrand s) (Set.Ioc 0 1) := by
  have e : (fun x : ℝ => x⁻¹) '' Set.Ioi 1 = Set.Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t,(ht : 1 < t),rfl⟩
      exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ ht⟩
    · intro hx
      exact ⟨x⁻¹,(one_lt_inv₀ hx.1).mpr hx.2,inv_inv _⟩
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,← e,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f':=fun x => -(x^2)⁻¹)
    measurableSet_Ioi (fun x hx => (hasDerivAt_inv (show x ≠ 0 from (zero_lt_one.trans hx).ne')).hasDerivWithinAt)
      inv_injective.injOn]
  simp only [abs_neg,abs_inv,abs_pow,sq_abs]
  exact (high_int (1-s)).congr_fun (fun _ hx => (integrand_flip s hx).symm) measurableSet_Ioi

theorem integralPart_eq (s : ℂ) : integralPart s = I s + I (1-s) := by
  have hi : IntegrableOn (integrand s) (Set.Ioi 1) :=
    (high_int s).congr_fun (fun _ hx => (integrand_high s hx).symm) measurableSet_Ioi
  rw [integralPart,← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (low_int s) hi,
    integral_Ioc_eq_integral_Ioo,I_flip,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => integrand_flip s hx),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => integrand_high s hx),
    integral_const_mul,integral_const_mul]
  unfold I moment
  ring

end ElementaryRH.Moments
