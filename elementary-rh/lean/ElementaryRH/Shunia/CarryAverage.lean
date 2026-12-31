import ElementaryRH.Shunia.CarryIntegral

noncomputable section
open Real Set MeasureTheory
open scoped ArithmeticFunction

namespace ElementaryRH

theorem mem_log_band {y v : ℝ} {r : ℕ} (hr : 0 < r) :
    r ∈ Finset.Ioc ⌊exp (y-v)⌋₊ ⌊2*exp (y-v)⌋₊ ↔
      v ∈ Ioc (y-log r) (y+c-log r) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [Finset.mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (by positivity),
    ← lt_log_iff_exp_lt hp, ← exp_c, ← exp_add, ← log_le_iff_le_exp hp, mem_Ioc]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

def carryIndices (y : ℝ) := Finset.Ioc 0 ⌊2*exp (y+c)⌋₊

theorem carry_expand (y v : ℝ) :
    carry v * (F (y-v) + c) = ∑ r ∈ carryIndices y,
      weight r * (Ioc (y-log r) (y+c-log r)).indicator carry v := by
  by_cases hv : v < -c
  · rw [carry_zero hv,zero_mul]
    exact (Finset.sum_eq_zero fun r _ => by simp [indicator,carry_zero hv]).symm
  have hb : ⌊2 * exp (y-v)⌋₊ ≤ ⌊2*exp (y+c)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
  have sub : Finset.Ioc ⌊exp (y-v)⌋₊ ⌊2*exp (y-v)⌋₊ ⊆ carryIndices y :=
    fun r hr => Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hr).1,
      (Finset.mem_Ioc.mp hr).2.trans hb⟩
  rw [F,sub_add_cancel,Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [indicator_of_mem ((mem_log_band (Finset.mem_Ioc.mp (sub hr)).1).mp hr),mul_comm]
  · intro r hr no
    rw [indicator_of_notMem (mt (mem_log_band (Finset.mem_Ioc.mp hr).1).mpr no),mul_zero]

theorem carrySum_on (y : ℝ) {u : ℝ} (h : u ∈ Ioc y (y+c)) :
    carrySum u = ∑ r ∈ carryIndices y, weight r * carry (u-log r) :=
  carrySum_eq (Nat.floor_mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.2) (by norm_num)))

theorem carrySum_integrable (y : ℝ) : IntegrableOn carrySum (Ioc y (y+c)) := by
  have hi : Integrable (fun u => ∑ r ∈ carryIndices y, weight r * carry (u-log r)) :=
    integrable_finsetSum _ fun r _ => (carry_integrable.comp_sub_right _).const_mul _
  exact hi.integrableOn.congr_fun (fun _ hu => (carrySum_on y hu).symm) measurableSet_Ioc

theorem carry_exchange (y : ℝ) :
    (∫ v, carry v * (F (y-v) + c)) = ∫ u in Ioc y (y+c), carrySum u := by
  simp_rw [carry_expand]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => carrySum_on y hu),
    integral_finsetSum _ (fun r _ =>
      (carry_integrable.indicator measurableSet_Ioc).const_mul (weight r)),
    integral_finsetSum _ (fun r _ =>
      ((carry_integrable.comp_sub_right _).const_mul (weight r)).integrableOn)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : y ≤ y+c := by linarith [c_pos]
  rw [integral_const_mul, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (by linarith)]

theorem carry_average (y : ℝ) :
    (∫ v, carry v * F (y-v)) = ∫ u in Ioc y (y+c), carrySum u - 2*c := by
  have h := carry_exchange y
  simp_rw [mul_add] at h
  rw [integral_add (carry_F_integrable y) (carry_integrable.mul_const c),
    integral_mul_const, carry_mass] at h
  rw [integral_sub (carrySum_integrable y)
      (integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)),
    setIntegral_const, smul_eq_mul,volume_real_Ioc, add_sub_cancel_left,max_eq_left c_pos.le]
  linarith

theorem equation5 {y : ℝ} (hy : 0 ≤ y) :
    |∫ v, carry v * F (y-v)| ≤ 5 * (1+y) * exp (-y) := by
  rw [carry_average, ← Real.norm_eq_abs]
  have h : ∀ u ∈ Ioc y (y+c), ‖carrySum u - 2*c‖ ≤ 5 * (1+y) * exp (-y) := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (carrySum_bound (hy.trans hu.1.le)).trans ?_
    apply mul_le_mul _ (exp_le_exp.mpr (neg_le_neg hu.1.le)) (exp_pos _).le (by positivity)
    linarith [c_le,hu.2]
  refine (norm_setIntegral_le_of_norm_le_const (by rw [volume_Ioc]; finiteness) h).trans ?_
  rw [volume_real_Ioc,add_sub_cancel_left,max_eq_left c_pos.le]
  exact mul_le_of_le_one_right (by positivity) c_le

end ElementaryRH
