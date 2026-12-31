import ElementaryRH.Elementary.Density

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

theorem prime_ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := min (ε/4) 1
  have p : 0 < d := lt_min (by positivity) zero_lt_one
  have b : 4*d ≤ ε := by linarith [show d ≤ ε/4 from min_le_left ..]
  obtain ⟨δ,hδ,step⟩ := improve p (min_le_right ..)
  by_contra! no
  have all (n : ℕ) : ∀ᶠ y : ℝ in atTop, |resid y| ≤ 5-n*δ := by
    induction n with
    | zero => simpa using Eventually.of_forall (f:=atTop) resid_bound
    | succ n ih =>
      have h : ε ≤ 5-n*δ := by
        by_contra! v
        apply no
        filter_upwards [ih] with y hy
        rw [Real.dist_eq]
        exact not_le.mpr (lt_of_le_of_lt hy v)
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact step _ (b.trans h) ih
  obtain ⟨n,h⟩ := exists_nat_gt (5/δ)
  obtain ⟨y,hy⟩ := (all n).exists
  linarith [abs_nonneg (resid y),(div_lt_iff₀ hδ).mp h]

theorem elementary_pnt : Asymptotics.IsEquivalent atTop ψ (fun x : ℝ => x) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => h.ne')).mpr ?_
  refine (prime_ratio_limit.comp tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change ψ (exp (log x)) / exp (log x) = ψ x / x
  rw [exp_log hx]

end ElementaryRH.Selberg
