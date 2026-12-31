import ElementaryRH.Harmonic.Multiplier

noncomputable section
open MeasureTheory Real Set Filter FourierTransform

namespace ElementaryRH

private def major (R x : ℝ) : ℝ :=
  (Icc 0 1).indicator 1 x + (Ioc 1 R).indicator (fun t : ℝ => 1/t) x +
    R * (Ioi R).indicator (fun t => t ^ (-2:ℝ)) x

private theorem major_mass {R : ℝ} (h : 1 ≤ R) :
    Integrable (major R) ∧ (∫ x, major R x) = 2 + log R := by
  have rp : 0 < R := by linarith
  have h1 : Integrable ((Icc 0 1).indicator (1:ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top))
  have h2 : Integrable ((Ioc 1 R).indicator (fun t => 1/t)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc 1 R) :=
      continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h3 := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) rp)
  refine ⟨(h1.add h2).add (h3.const_mul R),?_⟩
  unfold major
  have hi : Integrable (fun x => (Icc 0 1).indicator (1:ℝ → ℝ) x +
      (Ioc 1 R).indicator (fun t => 1/t) x) := h1.add h2
  rw [integral_add hi (h3.const_mul R), integral_add h1 h2,
    integral_indicator_one measurableSet_Icc, Real.volume_real_Icc,
    integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le h,
    integral_one_div_of_pos zero_lt_one rp,integral_const_mul,integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) rp]
  norm_num [Real.rpow_neg_one,rp.ne']
  ring

private theorem major_pos {R : ℝ} (h : 1 ≤ R) (x : ℝ) : 0 ≤ major R x := by
  have rp : 0 < R := by linarith
  unfold major
  refine add_nonneg (add_nonneg ?_ ?_) (mul_nonneg rp.le ?_)
  · exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact indicator_nonneg (fun _ ht => one_div_nonneg.mpr (zero_le_one.trans ht.1.le)) _
  · exact indicator_nonneg (fun _ ht => rpow_nonneg (rp.le.trans (mem_Ioi.mp ht).le) _) _

private theorem major_small {R x : ℝ} (h : 1 ≤ R) (hx : 0 ≤ x) (hu : x ≤ 1) :
    major R x = 1 := by
  rw [major,indicator_of_mem (mem_Icc.mpr ⟨hx,hu⟩),
    indicator_of_notMem (show x ∉ Ioc 1 R from fun e => (not_lt.mpr hu) e.1),
    indicator_of_notMem (show x ∉ Ioi R from not_lt.mpr (hu.trans h))]
  simp

private theorem major_middle {R x : ℝ} (hx : 1 < x) (hu : x ≤ R) :
    major R x = 1/x := by
  rw [major,indicator_of_mem (mem_Ioc.mpr ⟨hx,hu⟩),
    indicator_of_notMem (show x ∉ Icc 0 1 from fun e => (not_lt.mpr e.2) hx),
    indicator_of_notMem (show x ∉ Ioi R from not_lt.mpr hu)]
  simp

private theorem major_tail {R x : ℝ} (h : 1 ≤ R) (hu : R < x) :
    major R x = R/x^2 := by
  rw [major,indicator_of_mem (mem_Ioi.mpr hu),
    indicator_of_notMem (show x ∉ Icc 0 1 from fun e => (not_lt.mpr (e.2.trans h)) hu),
    indicator_of_notMem (show x ∉ Ioc 1 R from fun e => (not_lt.mpr e.2) hu),
    Real.rpow_neg (by linarith), Real.rpow_two]
  simp [div_eq_mul_inv]

theorem multiplier_estimate {g : ℝ → ℂ} (gc : Continuous g) (gi : Integrable g)
    {R A : ℝ} (hr : 1 ≤ R) (ha : 0 ≤ A)
    (h0 : ∀ ξ, ‖𝓕 g ξ‖ ≤ A)
    (h1 : ∀ ξ, 1 < |ξ| → |ξ| ≤ R → ‖𝓕 g ξ‖ ≤ A * (1/|ξ|))
    (h2 : ∀ ξ, R < |ξ| → ‖𝓕 g ξ‖ ≤ A * (R/|ξ|^2)) :
    Multiplier g (A * (2*(2+log R))) := by
  have h (ξ : ℝ) : ‖𝓕 g ξ‖ ≤ A * (major R ξ + major R (-ξ)) := by
    have e : major R |ξ| ≤ major R ξ + major R (-ξ) := by
      rcases le_total 0 ξ with s|s
      · rw [abs_of_nonneg s]; exact le_add_of_nonneg_right (major_pos hr _)
      · rw [abs_of_nonpos s]; exact le_add_of_nonneg_left (major_pos hr _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e ha)
    rcases le_or_gt |ξ| 1 with u|u
    · rw [major_small hr (abs_nonneg _) u,mul_one]
      exact h0 ξ
    rcases le_or_gt |ξ| R with v|v
    · rw [major_middle u v]; exact h1 ξ u v
    · rw [major_tail hr v]; exact h2 ξ v
  obtain ⟨hi,hv⟩ := major_mass hr
  have aux : Integrable (fun ξ => A * (major R ξ + major R (-ξ))) :=
    (hi.add hi.comp_neg).const_mul _
  have fi := aux.mono' (ft_cont gi).aestronglyMeasurable (Eventually.of_forall h)
  refine ⟨gc,gi,fi,(integral_mono fi.norm aux h).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hi hi.comp_neg,integral_neg_eq_self,hv,two_mul]

end ElementaryRH
