import ElementaryRH.Spectra.Growth

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

open Moments
variable {R x t : ℝ} {z w : ℂ}

theorem tails_small (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖I (1/2+z) - partialI l z‖ < ε := by
  have h := tendstoUniformlyOn_tsum_nat (f:=fun n z => b n * z^n)
    (s:={z : ℂ | ‖z‖ ≤ R}) (b_abs R).summable
    (fun n z hz => by
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg _))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    ((Metric.tendstoUniformlyOn_iff.mp h) ε hε)] with l hl
  intro z hz
  rw [← (b_sum z).tsum_eq,← dist_eq_norm]
  exact hl z hz

theorem uniform_approx (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖P (1/2+z) - (approx l).eval z‖ < ε := by
  let δ := ε/2/(R^2+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [tails_small R hδ] with l hl
  intro z hz
  have e := hl z hz
  have d := hl (-z) (by simpa)
  rw [approx_eval,centered,add_sub_add_left_eq_sub,← mul_sub,add_sub_add_comm,norm_mul]
  have u := (norm_add_le _ _).trans_lt (add_lt_add e d)
  apply (mul_le_mul_of_nonneg_right (poly_factor hz) (norm_nonneg _)).trans_lt
  apply (mul_lt_mul_of_pos_left u (by positivity : 0 < R^2+1)).trans_eq
  unfold δ
  field_simp
  ring

theorem no_root_on (K : Set ℂ) (hc : IsCompact K) (hn : ∀ z ∈ K, z.re ≠ 0) :
    ∀ᶠ l in atTop, ∀ z ∈ K, (approx l).eval z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn e
    (f:=fun z => ‖P (1/2+z)‖) ((P_cont.comp (continuous_const.add continuous_id)).norm.continuousOn)
  have p : 0 < ‖P (1/2+w)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := critical_line log_central_gcd _ he
    simp at h
    exact hn w hw (by linarith)
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  filter_upwards [uniform_approx R p] with l hl
  intro z hz h
  have q := hl z (hR z hz)
  rw [h,sub_zero] at q
  exact q.not_ge (hm hz)

theorem approx_axis (r : ℕ → FiniteRoots) (h : ∀ l, Factors (approx l) (r l).node) :
    AxisLimit r := by
  intro R U hu hU
  let K := Metric.closedBall (0:ℂ) R ∩ Uᶜ
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right hu.isClosed_compl
  have hn : ∀ z ∈ K, z.re ≠ 0 := fun z hz he => hz.2 (hU z he)
  filter_upwards [no_root_on K hc hn] with l hl
  intro i hi
  by_contra e
  exact hl _ ⟨Metric.mem_closedBall.mpr (by simpa using hi),e⟩ ((h l).root i)

end ElementaryRH.Spectral
