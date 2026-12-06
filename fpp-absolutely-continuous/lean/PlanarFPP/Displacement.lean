import PlanarFPP.Tilt
import Mathlib.Analysis.Calculus.Monotone

/-! # Uniform downward displacement

Absolute continuity transfers almost-everywhere differentiability of the CDF
to the edge law. Closed sets on which the rank stays away from both ends and
the CDF has bounded slopes exhaust that law up to a null set. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open AhlbergHoffman.R413.WeightedBK

namespace PlanarFPP
noncomputable section

private def good (ν : Measure ℝ≥0) (n : ℕ) : Set ℝ≥0 :=
  {t | 1 ≤ (n + 1 : ℝ) * G ν t} ∩ {t | 1 ≤ (n + 1 : ℝ) * (1 - G ν t)} ∩
    ⋂ y : ℝ≥0, {t | G ν t - G ν y ≤ (n + 1 : ℝ) * |(t : ℝ) - y|}

private theorem good_closed (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (n : ℕ) : IsClosed (good ν n) := by
  have hc : Continuous (fun t : ℝ≥0 => G ν t) :=
    (continuous_G (F := ν) (fun _ => measure_singleton _)).comp continuous_subtype_val
  exact ((isClosed_le continuous_const (continuous_const.mul hc)).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub hc)))).inter
    (isClosed_iInter fun y => isClosed_le (hc.sub continuous_const)
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs)))

private theorem good_mono (ν : Measure ℝ≥0) : Monotone (good ν) := by
  intro m n hmn t ht
  simp only [good, mem_inter_iff, mem_ofPred_eq, mem_iInter] at ht ⊢
  have h : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  exact ⟨⟨ht.1.1.trans (mul_le_mul_of_nonneg_right h (G_nonneg ν t)),
    ht.1.2.trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (G_le_one ν t)))⟩,
    fun y => (ht.2 y).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

private theorem global_slope (ν : Measure ℝ≥0) {x : ℝ} (hx : DifferentiableAt ℝ (G ν) x) :
    ∃ L : ℝ, ∀ y : ℝ, G ν x - G ν y ≤ L * |x-y| := by
  obtain ⟨C, hC⟩ := hx.isBigO_sub.bound
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨max C (1 / r), fun y => ?_⟩
  by_cases hy : |x-y| < r
  · have h := hb (show y ∈ Metric.ball x r by rwa [Metric.mem_ball, Real.dist_eq, abs_sub_comm])
    change ‖G ν y - G ν x‖ ≤ C * ‖y-x‖ at h
    simp only [Real.norm_eq_abs] at h
    rw [abs_sub_comm (G ν y), abs_sub_comm y] at h
    exact ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have h : 1 ≤ (1 / r) * |x-y| := (one_div_mul_cancel hr.ne').ge.trans
        (mul_le_mul_of_nonneg_left (le_of_not_gt hy) (by positivity))
    exact (by linarith [G_le_one ν x, G_nonneg ν y] : G ν x - G ν y ≤ 1) |>.trans
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

private theorem ae_good (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume) : ∀ᵐ t ∂ν, t ∈ ⋃ n, good ν n := by
  have hd : ∀ᵐ t : ℝ≥0 ∂ν, DifferentiableAt ℝ (G ν) (t : ℝ) :=
    ae_of_ae_map measurable_coe_nnreal_real.aemeasurable
      (hac.ae_le (monotone_G ν).ae_differentiableAt)
  filter_upwards [hd, ae_rank_interior ν] with t ht hp
  obtain ⟨L, hL⟩ := global_slope ν ht
  obtain ⟨n, hn⟩ := exists_nat_gt (max L (max (1/G ν t) (1/(1-G ν t))))
  have hb : max L (max (1/G ν t) (1/(1-G ν t))) ≤ (n + 1 : ℝ) := by linarith
  have h₀ := ((le_max_left (1/G ν t) _).trans (le_max_right L _)).trans hb
  have h₁ := ((le_max_right _ (1/(1-G ν t))).trans (le_max_right L _)).trans hb
  refine mem_iUnion.mpr ⟨n, ?_⟩
  simp only [good, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  exact ⟨⟨(div_le_iff₀ hp.1).mp h₀, (div_le_iff₀ (sub_pos.mpr hp.2)).mp h₁⟩,
    fun y => (hL y).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb) (abs_nonneg _))⟩

/-- A single closed set and a single positive constant work for every tilt
parameter. Taking the requested mass to be (575/576) gives the manuscript's
good-edge event. -/
theorem uniform_tilt_displacement (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hac : ν.map ((↑) : ℝ≥0 → ℝ) ≪ volume) {b : ℝ≥0∞} (hb : b < 1) :
    ∃ S : Set ℝ≥0, IsClosed S ∧ b ≤ ν S ∧ ∃ g : ℝ, 0 < g ∧
      ∀ t ∈ S, ∀ δ ∈ Ioc (0 : ℝ) (1/2), g*δ ≤ (t : ℝ) - tiltTransport ν δ t := by
  let _ := nullSingleton_of_absolutelyContinuous hac
  have hu : ν (⋃ n, good ν n) = 1 := by
    have he : (⋃ n, good ν n) =ᵐ[ν] univ := (ae_good ν hac).mono fun t ht => propext ⟨fun _ => trivial, fun _ => ht⟩
    rw [measure_congr he, measure_univ]
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) (good_mono ν)
  rw [hu] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hb)).exists
  let L : ℝ := n + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let η := 1/L
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨good ν n, good_closed ν n, hn.le, η^2/(2*L), by positivity, ?_⟩
  intro t ht δ hδ
  simp only [good, mem_inter_iff, mem_ofPred_eq, mem_iInter] at ht
  let p := G ν t
  let q := G ν (tiltTransport ν δ t)
  have hep : η ≤ p := (div_le_iff₀ hL).2 (by simpa [L, p, mul_comm] using ht.1.1)
  have hec : η ≤ 1-p := (div_le_iff₀ hL).2 (by simpa [L, p, mul_comm] using ht.1.2)
  have hr := rank_tiltTransport ν ⟨hδ.1.le, hδ.2⟩
    (show G ν t ∈ Ioo 0 1 from ⟨hη.trans_le hep, by change p < 1; linarith⟩)
  change p = q + δ*q*(1-q) at hr
  have hq : 0 ≤ q := G_nonneg _ _
  have hqp : q ≤ p := (monotone_G ν) (show (tiltTransport ν δ t : ℝ) ≤ t from
    tiltTransport_le ν ⟨hδ.1.le, hδ.2⟩ t)
  have hqlo : η/2 ≤ q := by
    have hδq : δ*q ≤ q := by nlinarith [mul_le_mul_of_nonneg_right hδ.2 hq]
    nlinarith only [hr, hep, hδq, mul_nonneg hδ.1.le (sq_nonneg q)]
  have hprod : (η/2)*η ≤ q*(1-q) :=
    mul_le_mul hqlo (by linarith : η ≤ 1-q) hη.le hq
  have hs := ht.2 (tiltTransport ν δ t)
  rw [abs_of_nonneg (sub_nonneg.mpr (show (tiltTransport ν δ t : ℝ) ≤ t from
    tiltTransport_le ν ⟨hδ.1.le, hδ.2⟩ t))] at hs
  change p - q ≤ L * _ at hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*L)]
  nlinarith only [hs, hr, mul_le_mul_of_nonneg_left hprod hδ.1.le]

end
end PlanarFPP
