import ElementaryRH.Mixture.Budget

noncomputable section
open Real Filter MeasureTheory Chebyshev Disk.Binary

namespace ElementaryRH

def baseRate (Y : ℝ) := (1+Y)^809 * decay Y

theorem baseRate_pos {Y : ℝ} (hy : 0 ≤ Y) : 0 < baseRate Y := by
  have := decay_pos Y
  unfold baseRate
  positivity

theorem grid_mixture (pnt : PrimeNumberTheorem) (D₀ : ℝ) (hd : 0 ≤ D₀) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S : ℝ, ∀ᶠ Y : ℝ in atTop, ∀ (L : ℝ) (W : ℝ → ℝ),
      GridWeight S L W →
      volume {h ∈ Set.Icc (-D₀) D₀ |
        C₀ * baseRate Y * (1+L*decay Y) < sample W (Y+h) - c} ≤
        ENNReal.ofReal (2*exceptionCap) := by
  obtain ⟨K,hk,pl⟩ := placement D₀ hd
  obtain ⟨A,hA⟩ := psi_sub_theta_le_mul_sqrt
  have ha (x : ℝ) : ψ x - θ x ≤ |A| * √x :=
    (hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
  refine ⟨(76+|A|)*K^809, by positivity,fun S => ?_⟩
  filter_upwards [pl S] with Y h
  obtain ⟨J,t,p⟩ := h
  intro L W g
  have he := decay_pos Y
  have hz := p.Z_pos
  have b := finite_mixture pnt p.large p.depth p.valid g p.width p.cover
    (by positivity : 0 < 8 * (K*(1+Y))^809 * decay Y) p.variance_cost
  refine le_trans (measure_mono ?_) b
  intro h hh
  refine ⟨hh.1,lt_of_le_of_lt ((p.total_cost (abs_nonneg A) ha g.lip_nonneg).trans_eq ?_) hh.2⟩
  rw [mul_pow,baseRate]
  simp only [mul_assoc]

end ElementaryRH
