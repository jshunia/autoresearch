import ElementaryRH.Shunia.Carry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Real Set MeasureTheory Filter
open scoped ArithmeticFunction

namespace ElementaryRH

def stepError (x : ℝ) : ℝ :=
  (⌊exp x⌋₊ : ℝ) * exp (-x) - (Ici 0).indicator 1 x

theorem stepError_measurable : Measurable stepError := by
  have hn := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp continuous_exp.measurable.nat_floor
  exact (hn.mul (continuous_exp.comp continuous_neg).measurable).sub
    (measurable_const.indicator measurableSet_Ici)

theorem stepError_integrable : Integrable stepError := by
  have h : IntegrableOn (fun x => exp (-x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  refine ((integrable_indicator_iff measurableSet_Ici).mpr h).mono'
    stepError_measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,stepError]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr hx),Pi.one_apply]
    have hh : exp x * exp (-x) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos x).le) (exp_pos (-x)).le
    have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (exp x)) (exp_pos (-x))
    exact abs_le.mpr ⟨by linarith,by linarith [exp_pos (-x)]⟩
  · have he := Nat.floor_eq_zero.mpr (exp_lt_one_iff.mpr (lt_of_not_ge hx))
    simp [hx,he]

theorem carry_decompose (x : ℝ) :
    carry x = 2 * (stepError (x+c) - stepError x + (Ico (-c) 0).indicator 1 x) := by
  have hs : (Ici 0).indicator (1 : ℝ → ℝ) (x+c) - (Ici 0).indicator 1 x =
      (Ico (-c) 0).indicator 1 x := by
    simp only [indicator,mem_Ici,mem_Ico,Pi.one_apply]
    have h := c_pos
    split_ifs <;> grind
  unfold stepError carry
  rw [← hs, exp_add, exp_c, mul_comm (exp x), neg_add, exp_add, exp_neg c, exp_c]
  ring

private theorem chip : Integrable ((Ico (-c) 0).indicator (1 : ℝ → ℝ)) := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem carry_integrable : Integrable carry := by
  simp_rw [show carry = fun x => 2 * (stepError (x+c) - stepError x +
    (Ico (-c) 0).indicator 1 x) from funext carry_decompose]
  exact (((stepError_integrable.comp_add_right c).sub stepError_integrable).add chip).const_mul _

theorem carry_mass : (∫ v, carry v) = 2*c := by
  simp_rw [carry_decompose]
  have hi : Integrable (fun x => stepError (x+c) - stepError x) :=
    (stepError_integrable.comp_add_right c).sub stepError_integrable
  rw [integral_const_mul, integral_add hi chip, integral_sub (stepError_integrable.comp_add_right c) stepError_integrable,
    integral_add_right_eq_self, integral_indicator_one measurableSet_Ico, volume_real_Ico]
  simp [max_eq_left c_pos.le]

theorem F_measurable : Measurable F := by
  let f : ℕ × ℕ → ℝ := fun p => (∑ n ∈ Finset.Ioc p.1 p.2, weight n) - c
  exact (measurable_of_countable f).comp
    (continuous_exp.measurable.nat_floor.prodMk
      (measurable_const.mul continuous_exp.measurable).nat_floor)

theorem carry_F_integrable (y : ℝ) : Integrable (fun v => carry v * F (y-v)) := by
  refine (carry_integrable.mul_const 12).mono'
    (carry_integrable.aestronglyMeasurable.mul
      (F_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (carry_bounds v).1]
  exact mul_le_mul_of_nonneg_left (F_bound _) (carry_bounds v).1

end ElementaryRH
