import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace ProofGraph.DynamicalSpecial

open Filter
open scoped Topology

/-- In local coordinates at fixed points, a nonconstant analytic semiconjugacy
raises the source multiplier to its positive local degree. -/
theorem multiplier_of_semiconjugate_germs {f g h : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hnonzero : ¬ ∀ᶠ z in 𝓝 0, h z = 0)
    (hcomm : ∀ᶠ z in 𝓝 0, h (f z) = g (h z)) :
    ∃ e : ℕ, 0 < e ∧ deriv g 0 = (deriv f 0) ^ e := by
  obtain ⟨e, u, hu, hu0, hfactor⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnonzero
  simp only [sub_zero, smul_eq_mul] at hfactor
  have he : 0 < e := by
    by_contra! h
    have hzero := hfactor.self_of_nhds
    simp [Nat.eq_zero_of_le_zero h, hh0, hu0.symm] at hzero
  refine ⟨e, he, ?_⟩
  have hfd (z : ℂ) : z * dslope f 0 z = f z := by
    simpa [hf0] using sub_smul_dslope f 0 z
  have hgd (z : ℂ) : z * dslope g 0 z = g z := by
    simpa [hg0] using sub_smul_dslope g 0 z
  have ft : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf0] using hf.continuousAt.tendsto
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [hh0] using hh.continuousAt.tendsto
  have hcoeff :
      (fun z => dslope f 0 z ^ e * u (f z)) =ᶠ[𝓝[≠] 0]
      (fun z => u z * dslope g 0 (h z)) := by
    filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds,
      (ft.eventually hfactor).filter_mono nhdsWithin_le_nhds,
      hcomm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hfz hc hne
    apply mul_left_cancel₀ (pow_ne_zero e (show z ≠ 0 from hne))
    calc
      z ^ e * (dslope f 0 z ^ e * u (f z)) = (z * dslope f 0 z) ^ e * u (f z) := by
        rw [mul_pow, mul_assoc]
      _ = h (f z) := by rw [hfd, hfz]
      _ = g (h z) := hc
      _ = z ^ e * (u z * dslope g 0 (h z)) := by
        rw [← mul_assoc, ← hz, hgd]
  have lhs := ((continuousAt_dslope_same.mpr hf).tendsto.pow e).mul
    (hu.continuousAt.tendsto.comp ft)
  have rhs := hu.continuousAt.tendsto.mul
    ((continuousAt_dslope_same.mpr hg).tendsto.comp ht)
  have hlim := tendsto_nhds_unique_of_eventuallyEq (lhs.mono_left nhdsWithin_le_nhds)
    (rhs.mono_left nhdsWithin_le_nhds) hcoeff
  simp only [dslope_same] at hlim
  exact (mul_right_cancel₀ hu0 (hlim.trans (mul_comm _ _))).symm

end ProofGraph.DynamicalSpecial
