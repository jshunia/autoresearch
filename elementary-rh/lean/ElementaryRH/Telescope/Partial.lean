import ElementaryRH.Telescope.Average

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set Chebyshev
open scoped ArithmeticFunction
variable {y z r v C : ℝ}

def psiRatio (t : ℝ) := exp (-t) * ψ (exp t)

theorem psiRatio_sum (t : ℝ) {u : ℝ} (hu : u ≤ t) :
    psiRatio u = ∑ n ∈ Finset.Ioc 0 ⌊exp t⌋₊,
      (Ici (log n)).indicator (fun v => exp (-v) * Λ n) u := by
  have sub : Finset.Ioc 0 ⌊exp u⌋₊ ⊆ Finset.Ioc 0 ⌊exp t⌋₊ := by
    intro n hn
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1,
      (Finset.mem_Ioc.mp hn).2.trans (Nat.floor_mono (exp_le_exp.mpr hu))⟩
  have iff (n : ℕ) (hn : n ∈ Finset.Ioc 0 ⌊exp t⌋₊) :
      n ∈ Finset.Ioc 0 ⌊exp u⌋₊ ↔ u ∈ Ici (log n) := by
    have hp := (Finset.mem_Ioc.mp hn).1
    rw [Finset.mem_Ioc,and_iff_right hp,Nat.le_floor_iff (exp_pos _).le,mem_Ici,
      log_le_iff_le_exp (by exact_mod_cast hp : 0 < (n:ℝ))]
  rw [psiRatio,psi,Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · exact Finset.sum_congr rfl fun n hn => (indicator_of_mem ((iff n (sub hn)).mp hn) (fun v => exp (-v)*Λ n)).symm
  · exact fun n hn no => indicator_of_notMem (mt (iff _ hn).mpr no) _

theorem psiRatio_term (y t : ℝ) (n : ℕ) :
    IntegrableOn ((Ici (log n)).indicator (fun v : ℝ => exp (-v) * Λ n)) (Icc y t) :=
  ((show Continuous (fun v : ℝ => exp (-v)*Λ n) by fun_prop).continuousOn.integrableOn_Icc).indicator
    measurableSet_Ici

theorem psiRatio_int (y t : ℝ) : IntegrableOn psiRatio (Icc y t) :=
  IntegrableOn.congr_fun (integrable_finsetSum (Finset.Ioc 0 ⌊exp t⌋₊) (fun n _ => psiRatio_term y t n))
    (fun _ h => (psiRatio_sum t h.2).symm) measurableSet_Icc

theorem psiRatio_term_integral {t : ℝ} (h : y ≤ t) {n : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊exp t⌋₊) :
    (∫ u in Icc y t, (Ici (log n)).indicator (fun v : ℝ => exp (-v) * Λ n) u) =
      (exp (-(max y (log n)))-exp (-t))*Λ n := by
  obtain ⟨l,b⟩ := Finset.mem_Ioc.mp hn
  have hnt := (log_le_iff_le_exp (by exact_mod_cast l : 0 < (n:ℝ))).mpr
    ((Nat.le_floor_iff (exp_pos _).le).mp b)
  have e : Icc y t ∩ Ici (log n) = Icc (max y (log n)) t := by
    ext u
    simp only [mem_inter_iff,mem_Icc,mem_Ici,max_le_iff]
    tauto
  rw [setIntegral_indicator measurableSet_Ici,e,integral_mul_const,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (max_le h hnt),intervalIntegral.integral_comp_neg exp,integral_exp]

theorem psiRatio_integral {t : ℝ} (h : y ≤ t) :
    (∫ u in Icc y t, psiRatio u) = psiRatio y + weighted (exp y) (exp t) - psiRatio t := by
  have e : EqOn psiRatio (fun u => ∑ n ∈ Finset.Ioc 0 ⌊exp t⌋₊,
      (Ici (log n)).indicator (fun v => exp (-v) * Λ n) u) (Icc y t) :=
    fun _ hu => psiRatio_sum t hu.2
  rw [setIntegral_congr_fun measurableSet_Icc e,integral_finsetSum _ (fun n _ => psiRatio_term y t n)]
  have a : (∑ n ∈ Finset.Ioc 0 ⌊exp t⌋₊, ∫ u in Icc y t,
        (Ici (log n)).indicator (fun v : ℝ => exp (-v) * Λ n) u) =
      ∑ n ∈ Finset.Ioc 0 ⌊exp t⌋₊, (exp (-(max y (log n)))-exp (-t))*Λ n :=
    Finset.sum_congr rfl fun n hn => psiRatio_term_integral h hn
  rw [a]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_Ioc_consecutive _
    (Nat.zero_le ⌊exp y⌋₊) (Nat.floor_mono (exp_le_exp.mpr h))]
  unfold psiRatio weighted psi
  simp only [Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨l,b⟩ := Finset.mem_Ioc.mp hn
    rw [max_eq_left ((log_le_iff_le_exp (by exact_mod_cast l : 0 < (n:ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp b))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hv := (Nat.floor_lt (exp_pos _).le).mp (Finset.mem_Ioc.mp hn).1
    have p := (exp_pos _).trans hv
    rw [max_eq_right ((lt_log_iff_exp_lt p).mpr hv).le,exp_neg,exp_log p,weight,div_eq_inv_mul]

theorem logBand_partial (y : ℝ) (hz : 0 ≤ z) :
    logBand y z = (psiRatio (y+z)-1) - (psiRatio y-1) +
      ∫ u in Icc y (y+z), psiRatio u - 1 := by
  rw [integral_sub (psiRatio_int ..)
    (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)),
    psiRatio_integral (by linarith),setIntegral_const,volume_real_Icc,add_sub_cancel_left,
    max_eq_left hz,smul_eq_mul,logBand]
  ring

theorem prime_ratio (pnt : PrimeNumberTheorem) : Tendsto psiRatio atTop (𝓝 1) := by
  have hp := (Asymptotics.isEquivalent_iff_tendsto_one (v:=fun x : ℝ => x)
    ((eventually_gt_atTop 0).mono fun _ h => h.ne')).mp pnt
  refine (hp.comp tendsto_exp_atTop).congr' (Eventually.of_forall fun x => ?_)
  change ψ (exp x) / exp x = exp (-x)*ψ (exp x)
  rw [exp_neg,div_eq_inv_mul]

theorem logBand_limit (pnt : PrimeNumberTheorem) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ z ∈ Icc 0 c, |logBand y z| ≤ 3*ε := by
  obtain ⟨Y,h⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (prime_ratio pnt) ε he)
  have b (t : ℝ) (ht : Y ≤ t) : |psiRatio t - 1| ≤ ε := by
    rw [← Real.dist_eq]; exact (h t ht).le
  filter_upwards [eventually_ge_atTop Y] with y hy
  intro z hz
  have d : |∫ u in Icc y (y+z), psiRatio u - 1| ≤ ε := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (by rw [volume_Icc]; finiteness)
      (fun u hu => (Real.norm_eq_abs _).trans_le (b u (hy.trans hu.1)))).trans ?_
    rw [volume_real_Icc,add_sub_cancel_left,max_eq_left hz.1]
    exact mul_le_of_le_one_right he.le (hz.2.trans c_le)
  rw [logBand_partial y hz.1]
  exact (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add (b _ (by linarith [hz.1])) (b _ hy))) d).trans_eq (by ring))

theorem tentAverage_limit (pnt : PrimeNumberTheorem) (hr : 0 < r) (hz : z ∈ Icc 0 c) :
    Tendsto (fun y => tentAverage r y z) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨Y,h⟩ := eventually_atTop.1 (logBand_limit pnt (show 0 < ε/4 by positivity))
  filter_upwards [eventually_ge_atTop (Y+r)] with y hy
  rw [dist_zero_right,tentAverage_eq hr y hz.1]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((tent_int hr).mul_const (3*(ε/4)))
    (Eventually.of_forall fun v => ?_)) ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_val hr _).1]
    rcases le_total r |v| with a|a
    · simp [tent_off hr a]
    exact mul_le_mul_of_nonneg_left (h _ (by linarith [abs_le.mp a]) _ hz) (tent_val hr _).1
  · rw [integral_mul_const,tent_mass hr]; linarith

end ElementaryRH
