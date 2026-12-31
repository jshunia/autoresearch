import ElementaryRH.Telescope.Strip

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set Asymptotics Chebyshev
variable {y z r v C : ℝ}

theorem unsmooth (hy : 0 ≤ y) (hz : z ∈ Icc 0 c) :
    |tentAverage (decay y) y z - logBand y z| ≤ 12*exp 2*rate y := by
  have hr := decay_pos y
  have e : logBand y z = ∫ v, tent (decay y) v * logBand y z := by
    rw [integral_mul_const,tent_mass hr,one_mul]
  rw [tentAverage_eq hr y hz.1,e,← integral_sub (tent_logBand_int hr y z)
    ((tent_int hr).mul_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((tent_int hr).mul_const (12*exp 2*rate y))
    (Eventually.of_forall fun v => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (tent_val hr _).1]
    rcases le_total (decay y) |v| with hv|hv
    · simp [tent_off hr hv]
    exact mul_le_mul_of_nonneg_left (logBand_shift_error hy hz hv) (tent_val hr _).1
  · rw [integral_mul_const,tent_mass hr,one_mul]

theorem log_bands (pnt : PrimeNumberTheorem) : LogBandBound := by
  obtain ⟨C,hc,h⟩ := tent_estimate pnt
  refine ⟨12*exp 2+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4000] with y hy
  have e : 0 ≤ y := by linarith
  intro z hz
  have t := unsmooth e hz
  rw [abs_sub_comm] at t
  rw [add_mul]
  have b := h _ hy _ ⟨le_rfl,decay_le e⟩ z hz
  exact ((by simpa only [Real.norm_eq_abs] using
    norm_le_norm_sub_add (logBand y z) (tentAverage (decay y) y z)) : |logBand y z| ≤
      |logBand y z - tentAverage (decay y) y z| + |tentAverage (decay y) y z|).trans (add_le_add t b)

theorem prime_bands (pnt : PrimeNumberTheorem) : BandBound :=
  band_of_logBand (log_bands pnt)

theorem log_C_estimate (pnt : PrimeNumberTheorem) :
    (fun N : ℕ => log (Cprod N (Nat.sqrt N)) - log 2 * Nat.sqrt N * L N) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2 * (1 + log N)^810) :=
  log_Cprod_of_band (prime_bands pnt)

end ElementaryRH
