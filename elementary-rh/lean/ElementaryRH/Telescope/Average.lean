import ElementaryRH.Signed.Uniform

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {y z r v C : ℝ}

def tentAverage (r y z : ℝ) := ∫ u in Ioc 0 z, Vtent r (y+u)
def logWindow (n : ℕ) (y z : ℝ) := Ico (log n-y-z) (log n-y)

theorem window_mem {n : ℕ} (hn : 0 < n) (y v z : ℝ) :
    n ∈ Finset.Ioc ⌊exp (y+v)⌋₊ ⌊exp (y+v+z)⌋₊ ↔ v ∈ logWindow n y z := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Finset.mem_Ioc,Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le,
    ← lt_log_iff_exp_lt hp,← log_le_iff_le_exp hp,logWindow,mem_Ico]
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

theorem window_expand (hr : 0 < r) (y z v : ℝ) :
    tent r v * logBand (y+v) z = (∑ n ∈ Finset.Ioc 0 ⌊exp (y+z+r)⌋₊, weight n *
      (logWindow n y z).indicator (tent r) v) - tent r v * z := by
  rcases le_total r |v| with h|h
  · simp [tent_off hr h,indicator]
  have sub : Finset.Ioc ⌊exp (y+v)⌋₊ ⌊exp (y+v+z)⌋₊ ⊆ Finset.Ioc 0 ⌊exp (y+z+r)⌋₊ := by
    intro n hn
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨Nat.zero_lt_of_lt l,u.trans
      (Nat.floor_mono (exp_le_exp.mpr (by linarith [le_abs_self v])))⟩
  rw [logBand,weighted,mul_sub,Finset.mul_sum]
  congr 1
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [indicator_of_mem ((window_mem (Finset.mem_Ioc.mp (sub hn)).1 y v z).mp hn),mul_comm]
  · intro n hn no
    rw [indicator_of_notMem (mt (window_mem (Finset.mem_Ioc.mp hn).1 y v z).mpr no),mul_zero]

theorem window_int (hr : 0 < r) (y z : ℝ) (n : ℕ) :
    Integrable (fun v => weight n * (logWindow n y z).indicator (tent r) v) :=
  ((tent_int hr).indicator measurableSet_Ico).const_mul _

theorem tent_logBand_int (hr : 0 < r) (y z : ℝ) :
    Integrable (fun v => tent r v * logBand (y+v) z) := by
  simp_rw [window_expand hr]
  exact (integrable_finsetSum _ fun n _ => window_int hr y z n).sub ((tent_int hr).mul_const z)

theorem window_integral (hr : 0 < r) (y z : ℝ) :
    (∫ v, tent r v * logBand (y+v) z) =
    (∑ n ∈ Finset.Ioc 0 ⌊exp (y+z+r)⌋₊, weight n * ∫ v in logWindow n y z, tent r v) - z := by
  simp_rw [window_expand hr]
  rw [integral_sub (integrable_finsetSum _ fun n _ => window_int hr y z n) ((tent_int hr).mul_const z),
    integral_finsetSum _ (fun n _ => window_int hr y z n),integral_mul_const,tent_mass hr,one_mul]
  simp_rw [integral_const_mul,logWindow,integral_indicator measurableSet_Ico]

theorem window_flip (r y : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    (∫ u in Ioc 0 z, tent r (log n-(y+u))) = ∫ v in logWindow n y z, tent r v := by
  simp_rw [← sub_sub (log n)]
  rw [← intervalIntegral.integral_of_le hz,intervalIntegral.integral_comp_sub_left,sub_zero,
    intervalIntegral.integral_of_le (by linarith),logWindow,integral_Ico_eq_integral_Ioc]

theorem tentAverage_eq (hr : 0 < r) (y : ℝ) (hz : 0 ≤ z) :
    tentAverage r y z = ∫ v, tent r v * logBand (y+v) z := by
  let s := Finset.Ioc 0 ⌊exp (y+z+r)⌋₊
  have i (n : ℕ) : IntegrableOn (fun u => weight n * tent r (log n-(y+u))) (Ioc 0 z) :=
    ((continuous_const.mul ((tent_cont r).comp
      (continuous_const.sub (continuous_const.add continuous_id)))).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  have e (u : ℝ) (hu : u ∈ Ioc 0 z) : Vtent r (y+u) =
      (∑ n ∈ s, weight n * tent r (log n-(y+u))) - 1 := by
    rw [Vtent,sample_cut (fun _ h => tent_off hr h.le)
      (by linarith [hu.2] : y+u+r ≤ y+z+r)]
  rw [tentAverage,setIntegral_congr_fun measurableSet_Ioc e,integral_sub
    (integrable_finsetSum s fun n _ => i n)
    (integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)),
    integral_finsetSum s (fun n _ => i n),setIntegral_const,smul_eq_mul,volume_real_Ioc,
    sub_zero,max_eq_left hz,mul_one,window_integral hr]
  simp only [s,integral_const_mul,window_flip _ _ hz]

end ElementaryRH
