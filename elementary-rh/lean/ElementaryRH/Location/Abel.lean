import ElementaryRH.Location.Error

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Chebyshev
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg)

variable {a b x y : ℝ} {s : ℂ}

def rayTerm (a : ℝ) (n : ℕ) :=
  (Set.Ici (log n)).indicator (fun y => Λ n * exp (-a*y))

theorem rayTerm_int (ha : 1 < a) (n : ℕ) :
    Integrable (rayTerm a n) (volume.restrict (Set.Ici 0)) := by
  rw [rayTerm,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr (log_natCast_nonneg n))]
  exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_Ioi (show -a < 0 by linarith) _)).const_mul _

theorem rayTerm_eval (ha : 1 < a) (n : ℕ) :
    (∫ y in Set.Ici 0, rayTerm a n y) = (Λ n * reciprocal a n)/a := by
  rw [rayTerm,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr (log_natCast_nonneg n)),
    integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (show -a < 0 by linarith),
    neg_div_neg_eq,← reciprocal_exp ha]
  rcases eq_zero_or_pos n with h|h
  · simp [h]
  simp [back,alive,h.ne',mul_div_assoc]

theorem rayTerm_total (a y : ℝ) : (∑' n, rayTerm a n y) = ψ (exp y) * exp (a * -y) := by
  rw [psi,sum_mul,tsum_eq_sum (s := Ioc 0 ⌊exp y⌋₊)]
  · refine sum_congr rfl fun n hn => ?_
    obtain ⟨p,h⟩ := mem_Ioc.mp hn
    have l := (log_le_iff_le_exp (by exact_mod_cast p : 0 < (n:ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos y).le).mp h)
    rw [rayTerm,Set.indicator_of_mem (Set.mem_Ici.mpr l),neg_mul,mul_neg]
  · intro n hn
    rcases eq_zero_or_pos n with h|h
    · simp [rayTerm,h,Set.indicator]
    apply Set.indicator_of_notMem
    intro e
    apply hn
    exact mem_Ioc.mpr ⟨h,(Nat.le_floor_iff (exp_pos y).le).mpr
      ((log_le_iff_le_exp (by exact_mod_cast h : 0 < (n:ℝ))).mp e)⟩

theorem psi_integral (ha : 1 < a) :
    (∫ y in Set.Ici 0, ψ (exp y) * exp (a * -y)) = psiMoment a / a := by
  have h : ∀ n y, ‖rayTerm a n y‖ = rayTerm a n y := by
    intro n y
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact Set.indicator_nonneg (fun y _ => mul_nonneg vonMangoldt_nonneg (exp_pos _).le) _
  simp_rw [← rayTerm_total]
  rw [← integral_tsum_of_summable_integral_norm (rayTerm_int ha)]
  · simp_rw [rayTerm_eval ha,psiMoment,tsum_div_const]
  · simp_rw [h,rayTerm_eval ha]
    exact (psiMoment_sum ha).div_const _

theorem W_real (hG : CentralBound) (ha : 1 < a) : W a = ↑(psiMoment a / a - 1/(a-1)) := by
  have e : ∀ y, ψ (exp y) * exp (a * -y) = dev y * exp (a * -y) + exp ((1-a)*y) := by
    intro y
    rw [dev,sub_mul,show (1-a)*y = y + a * -y by ring,exp_add,sub_add_cancel]
  have f := psi_integral ha
  have p : 1-a < 0 := by linarith
  simp_rw [e] at f
  rw [integral_add ((dev_table hG).int a (by exact (show 1/2 < a by linarith)))
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi p _)),
    integral_Ici_eq_integral_Ioi (f := fun y => exp ((1-a)*y)),
    integral_exp_mul_Ioi p, mul_zero,exp_zero,show 1-a = -(a-1) by ring,neg_div_neg_eq] at f
  rw [W,moment_real,← f,add_sub_cancel_right]

end ElementaryRH.Moments
