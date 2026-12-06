import AhlbergHoffman.Strict.MI.BK.Quantile
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PlanarFPP.EdgeLaw

/-! # The bounded density tilt

The perturbation in Section 2 of the preprint, including its distribution
function and one-edge relative entropy. All integrals use the original edge
law or ordinary Lebesgue measure on the rank interval. -/

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal NNReal unitInterval Topology
open AhlbergHoffman.R413.WeightedBK AhlbergHoffman.Strict.BK

namespace PlanarFPP

noncomputable section

private abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private def draw (ν : Measure ℝ≥0) (u : ℝ) := quantile ν u.toNNReal

private theorem measurable_draw (ν : Measure ℝ≥0) : Measurable (draw ν) :=
  measurable_quantile.comp (by fun_prop)

private theorem map_draw (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    unitLaw.map (draw ν) = ν := by
  apply Eq.trans _ (map_quantile_uniformLaw (F := ν))
  rw [show unitLaw = (volume : Measure I).map ((↑) : I → ℝ) from
    unitInterval.measurePreserving_coe.map_eq.symm, uniformLaw,
    Measure.map_map (measurable_draw _) measurable_subtype_coe,
    Measure.map_map measurable_quantile measurable_uniformValue]
  apply Measure.map_congr
  filter_upwards with u
  apply congrArg (quantile ν)
  exact Subtype.ext (Real.coe_toNNReal _ u.2.1)

private theorem ae_interior_rank : ∀ᵐ u ∂unitLaw, u ∈ Ioo (0 : ℝ) 1 := by
  rw [show unitLaw = volume.restrict (Ioo (0 : ℝ) 1) from
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem rank_quantile {ν : Measure ℝ≥0} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {u : ℝ≥0} (h₀ : 0 < u) (h₁ : u < 1) : G ν (quantile ν u) = u := by
  obtain ⟨t, ht⟩ := exists_G_eq (F := ν) (fun _ => measure_singleton _) ⟨h₀, h₁⟩
  have hqt : quantile ν u ≤ t := (quantile_le_iff h₁).2 ht.ge
  exact le_antisymm (((monotone_G ν) (show (quantile ν u : ℝ) ≤ t from hqt)).trans ht.le)
    ((quantile_le_iff h₁).1 le_rfl)

private theorem ae_rank_draw (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ u ∂unitLaw, G ν (draw ν u) = u := by
  filter_upwards [ae_interior_rank] with u hu
  exact (rank_quantile (ν := ν) (Real.toNNReal_pos.mpr hu.1)
    (by simpa using hu.2)).trans (Real.coe_toNNReal _ hu.1.le)

private theorem measurable_rank (ν : Measure ℝ≥0) : Measurable (fun t : ℝ≥0 => G ν t) :=
  (monotone_G ν).measurable.comp measurable_coe_nnreal_real

/-- The rank of an edge with an atomless law is uniform, including for laws with gaps. -/
theorem map_rank (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ν.map (fun t : ℝ≥0 => G ν t) = volume.restrict (Icc 0 1) := by
  conv_lhs => arg 2; rw [← map_draw ν]
  rw [Measure.map_map (measurable_rank ν) (measurable_draw ν)]
  exact (Measure.map_congr (ae_rank_draw ν)).trans Measure.map_id

/-- Radon–Nikodym weight as a function of the original rank. -/
def tiltWeight (δ u : ℝ) : ℝ := 1 + δ * (1 - 2 * u)

theorem tiltWeight_bounds {δ u : ℝ} (hδ : 0 ≤ δ) (hu : u ∈ Icc 0 1) :
    1 - δ ≤ tiltWeight δ u ∧ tiltWeight δ u ≤ 1 + δ := by
  unfold tiltWeight
  constructor <;> nlinarith [mul_nonneg hδ hu.1, mul_nonneg hδ (sub_nonneg.mpr hu.2)]

/-- The law with density (1+δ(1-2F)) with respect to the original law. -/
def tiltedLaw (ν : Measure ℝ≥0) (δ : ℝ) : Measure ℝ≥0 :=
  ν.withDensity fun t => ENNReal.ofReal (tiltWeight δ (G ν t))

private theorem measurable_weight (ν : Measure ℝ≥0) (δ : ℝ) :
    Measurable (fun t : ℝ≥0 => ENNReal.ofReal (tiltWeight δ (G ν t))) :=
  ENNReal.measurable_ofReal.comp ((show Continuous (tiltWeight δ) by unfold tiltWeight; fun_prop).measurable.comp
    (measurable_rank ν))

private theorem integral_weight {p δ : ℝ} (hp : p ∈ Icc 0 1) (hδ : δ ∈ Icc 0 (1/2)) :
    ∫⁻ u in Icc 0 p, ENNReal.ofReal (tiltWeight δ u) = ENNReal.ofReal (p + δ*p*(1-p)) := by
  have hc : Continuous (tiltWeight δ) := by unfold tiltWeight; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu =>
      (by linarith [hδ.2] : 0 ≤ 1-δ).trans (tiltWeight_bounds hδ.1 ⟨hu.1, hu.2.trans hp.2⟩).1),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hp.1]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => u + δ*u*(1-u)) (f' := tiltWeight δ) (a := 0) (b := p)
    (fun u _ => by
      convert ((hasDerivAt_id u).add (((hasDerivAt_const u δ).mul (hasDerivAt_id u)).mul
        ((hasDerivAt_const u 1).sub (hasDerivAt_id u)))) using 1
      · rfl
      · change 1 + δ*(1-2*u) = 1 + ((0*u+δ*1)*(1-u) + δ*u*(0-1))
        ring)
    (hc.intervalIntegrable 0 p)
  simpa using congrArg ENNReal.ofReal h

theorem tiltedLaw_probability (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) : IsProbabilityMeasure (tiltedLaw ν δ) := by
  constructor
  rw [tiltedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun u => ENNReal.ofReal (tiltWeight δ u)) := by unfold tiltWeight; fun_prop
  rw [← lintegral_map hm (measurable_rank ν), map_rank ν, integral_weight (by simp) hδ]
  norm_num

/-- The CDF of the perturbed law is exactly (F+δF(1-F)). -/
theorem tiltedLaw_Iic (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) (t : ℝ≥0) :
    tiltedLaw ν δ (Iic t) = ENNReal.ofReal (G ν t + δ * G ν t * (1 - G ν t)) := by
  let p := G ν t
  have hp : p ∈ Icc 0 1 := ⟨G_nonneg _ _, G_le_one _ _⟩
  rw [tiltedLaw, withDensity_apply _ measurableSet_Iic]
  conv_lhs => arg 1; arg 1; rw [← map_draw ν]
  rw [setLIntegral_map measurableSet_Iic (measurable_weight ν δ) (measurable_draw ν)]
  have he : draw ν ⁻¹' Iic t =ᵐ[unitLaw] Iic p := by
    filter_upwards [ae_interior_rank] with u hu
    change (quantile ν u.toNNReal ≤ t) = (u ≤ G ν t)
    have hu' : u.toNNReal < 1 := by simpa using hu.2
    exact propext (by rw [quantile_le_iff hu', Real.coe_toNNReal _ hu.1.le])
  rw [setLIntegral_congr he]
  calc
    _ = ∫⁻ u in Iic p, ENNReal.ofReal (tiltWeight δ u) ∂unitLaw :=
      lintegral_congr_ae ((ae_restrict_of_ae (ae_rank_draw ν)).mono fun u hu => by rw [hu])
    _ = _ := by
      rw [show unitLaw = volume.restrict (Icc (0 : ℝ) 1) from rfl,
        Measure.restrict_restrict measurableSet_Iic,
        show Iic p ∩ Icc 0 1 = Icc 0 p by ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind]
      exact integral_weight hp hδ

private theorem integral_square (δ : ℝ) :
    ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal ((δ * (1 - 2*u))^2) = ENNReal.ofReal (δ^2 / 3) := by
  have hc : Continuous (fun u : ℝ => (δ * (1 - 2*u))^2) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc
    (ae_of_all _ fun u => sq_nonneg _), ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => δ^2 * (u - 2*u^2 + (4/3)*u^3)) (f' := fun u => (δ*(1-2*u))^2)
    (a := 0) (b := 1) (fun u _ => by
      convert (((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).const_mul 2)).add
        (((hasDerivAt_id u).pow 3).const_mul (4/3))).const_mul (δ^2) using 1
      · rfl
      · simp only [id_eq]
        ring)
    (hc.intervalIntegrable 0 1)
  rw [h]
  congr 1
  ring

/-- One changed edge costs at most (δ²/3) in relative entropy. -/
theorem klDiv_tiltedLaw_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) :
    klDiv (tiltedLaw ν δ) ν ≤ ENNReal.ofReal (δ^2 / 3) := by
  let _ := tiltedLaw_probability ν hδ
  have hac : tiltedLaw ν δ ≪ ν := withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal ((δ * (1 - 2 * G ν t))^2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [Measure.rnDeriv_withDensity ν (measurable_weight ν δ)] with t ht
      have hw := (tiltWeight_bounds hδ.1 ⟨G_nonneg ν t, G_le_one ν t⟩).1
      have hpos : 0 < tiltWeight δ (G ν t) := by linarith [hδ.2]
      change ((tiltedLaw ν δ).rnDeriv ν t) = _ at ht
      rw [ht, ENNReal.toReal_ofReal hpos.le, klFun_apply]
      apply ENNReal.ofReal_le_ofReal
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
      unfold tiltWeight at *
      nlinarith only [hlog]
    _ = _ := by
      rw [← lintegral_map (show Measurable (fun u : ℝ => ENNReal.ofReal ((δ*(1-2*u))^2))
        by fun_prop) (measurable_rank ν), map_rank ν, integral_square]

/-- The monotone quantile coupling sends a weight to the same rank in the tilted law. -/
def tiltTransport (ν : Measure ℝ≥0) (δ : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  draw (tiltedLaw ν δ) (G ν t)

theorem measurable_tiltTransport (ν : Measure ℝ≥0) (δ : ℝ) : Measurable (tiltTransport ν δ) :=
  (measurable_draw _).comp (measurable_rank _)

theorem map_tiltTransport (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) : ν.map (tiltTransport ν δ) = tiltedLaw ν δ := by
  let _ := tiltedLaw_probability ν hδ
  change ν.map (draw (tiltedLaw ν δ) ∘ (fun t : ℝ≥0 => G ν t)) = _
  rw [← Measure.map_map (measurable_draw _) (measurable_rank _), map_rank, map_draw]

theorem rank_tiltedLaw (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) (t : ℝ≥0) :
    G (tiltedLaw ν δ) t = G ν t + δ * G ν t * (1 - G ν t) := by
  let _ := tiltedLaw_probability ν hδ
  have h := (ofReal_G (tiltedLaw ν δ) t).trans (tiltedLaw_Iic ν hδ t)
  have h₀ := G_nonneg ν t
  have h₁ := G_le_one ν t
  have hp : 0 ≤ G ν t + δ * G ν t * (1 - G ν t) :=
    add_nonneg h₀ (mul_nonneg (mul_nonneg hδ.1 h₀) (sub_nonneg.mpr h₁))
  simpa only [ENNReal.toReal_ofReal (G_nonneg _ _), ENNReal.toReal_ofReal hp] using
    congrArg ENNReal.toReal h

theorem tiltTransport_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) (t : ℝ≥0) : tiltTransport ν δ t ≤ t := by
  change quantile _ (G ν t).toNNReal ≤ t
  by_cases h : (G ν t).toNNReal < 1
  · rw [quantile_le_iff h, Real.coe_toNNReal _ (G_nonneg ν t), rank_tiltedLaw ν hδ]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hδ.1 (G_nonneg ν t))
      (sub_nonneg.mpr (G_le_one ν t)))
  · simp [quantile, h]

theorem rank_tiltTransport (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {δ : ℝ} (hδ : δ ∈ Icc 0 (1/2)) {t : ℝ≥0} (ht : G ν t ∈ Ioo 0 1) :
    let q := G ν (tiltTransport ν δ t)
    G ν t = q + δ * q * (1 - q) := by
  let _ := tiltedLaw_probability ν hδ
  have hac : tiltedLaw ν δ ≪ ν := withDensity_absolutelyContinuous _ _
  let _ : NullSingletonClass (tiltedLaw ν δ) := ⟨fun u => hac (measure_singleton u)⟩
  dsimp only
  rw [← rank_tiltedLaw ν hδ]
  change _ = G (tiltedLaw ν δ) (quantile _ (G ν t).toNNReal)
  rw [rank_quantile (Real.toNNReal_pos.mpr ht.1) (by simpa using ht.2),
    Real.coe_toNNReal _ ht.1.le]

theorem ae_rank_interior (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ t : ℝ≥0 ∂ν, G ν t ∈ Ioo 0 1 := by
  apply ae_of_ae_map (measurable_rank ν).aemeasurable (p := fun u => u ∈ Ioo 0 1)
  rw [map_rank]
  exact ae_interior_rank

end
end PlanarFPP
