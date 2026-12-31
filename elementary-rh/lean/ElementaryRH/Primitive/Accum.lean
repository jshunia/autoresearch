import ElementaryRH.RealTests.Bernstein
import ElementaryRH.Location.Critical
import ElementaryRH.PrimeError.Estimates

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

open Moments
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg)

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

def H (x : ℝ) := logAccum x - x
def jump (t : ℝ) (n : ℕ) :=
  (Set.Ici (log n)).indicator (fun y => weight n * exp (-t*y))

theorem H_meas : Measurable H := logAccum_mono.measurable.sub measurable_id
theorem H_bound (hx : 0 ≤ x) : |H x| ≤ 6 := Selberg.accum_bound hx

theorem H_valid : Valid H := by
  intro t ht
  refine ⟨?_,rfl⟩
  have h : IntegrableOn (fun x => 6 * exp (-t*x)) (Set.Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) _)).const_mul _
  have := H_meas
  apply h.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (H_bound hx) (exp_pos _).le

theorem jump_int (ht : 0 < t) (n : ℕ) :
    Integrable (jump t n) (volume.restrict (Set.Ici 0)) := by
  rw [jump,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr (log_natCast_nonneg n))]
  exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) _)).const_mul _

theorem jump_integral (ht : 0 < t) (n : ℕ) :
    (∫ y in Set.Ici 0, jump t n y) = (Λ n * reciprocal (t+1) n)/t := by
  rw [jump,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr (log_natCast_nonneg n)),
    integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ht),
    neg_div_neg_eq,← reciprocal_exp (by linarith : 1 < t+1)]
  rcases eq_zero_or_pos n with h|h
  · simp [h,weight]
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  rw [alive,ite_eq_right h.ne',one_mul,back,add_mul,one_mul,exp_add,exp_neg (log n),
    exp_log p,mul_neg,neg_mul,weight]
  ring

theorem jump_total (t y : ℝ) : (∑' n, jump t n y) = logAccum y * exp (-t*y) := by
  rw [logAccum,sum_mul,tsum_eq_sum (s := Ioc 0 ⌊exp y⌋₊)]
  · refine sum_congr rfl fun n hn => ?_
    obtain ⟨p,h⟩ := mem_Ioc.mp hn
    have l := (log_le_iff_le_exp (by exact_mod_cast p : 0 < (n:ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos y).le).mp h)
    rw [jump,Set.indicator_of_mem (Set.mem_Ici.mpr l)]
  · intro n hn
    rcases eq_zero_or_pos n with h|h
    · simp [jump,h,Set.indicator,weight]
    apply Set.indicator_of_notMem
    intro e
    exact hn (mem_Ioc.mpr ⟨h,(Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp (by exact_mod_cast h : 0 < (n:ℝ))).mp e)⟩)

theorem lap_accum (ht : 0 < t) : lap t logAccum = psiMoment (t+1) / t := by
  have h : ∀ n y, ‖jump t n y‖ = jump t n y := by
    intro n y
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact Set.indicator_nonneg (fun y _ => mul_nonneg (weight_nonneg n) (exp_pos _).le) _
  simp_rw [lap,← jump_total]
  rw [← integral_tsum_of_summable_integral_norm (jump_int ht)]
  · simp_rw [jump_integral ht,psiMoment,tsum_div_const]
  · simp_rw [h,jump_integral ht]
    exact (psiMoment_sum (show 1 < t+1 by linarith)).div_const _

theorem lap_id (ht : 0 < t) : Transform t (fun x => x) (1/t^2) := by
  constructor
  · simpa only [pow_one,neg_mul] using power_decay ht 1
  rw [lap,integral_Ici_eq_integral_Ioi]
  have e := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) ht
  have g : Gamma 2 = 1 := by simp
  rw [g,show (2:ℝ)-1=1 by norm_num,Real.rpow_two,div_pow,one_pow,mul_one] at e
  simpa only [rpow_one,neg_mul] using e

theorem lap_H (ht : 0 < t) : Transform t H ((psiMoment (t+1)-1/t)/t) := by
  refine ⟨(H_valid t ht).int,?_⟩
  have q := ((H_valid t ht).add (lap_id ht)).eq
  simp only [H,sub_add_cancel] at q
  change lap t logAccum = lap t H + 1/t^2 at q
  rw [lap_accum ht] at q
  rw [show (psiMoment (t+1)-1/t)/t = psiMoment (t+1)/t - 1/t^2 by ring]
  linarith

end ElementaryRH.Laplace
