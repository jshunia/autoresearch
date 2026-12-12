import Mathlib

namespace ProofGraph.ControlAndEnergies

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def coulomb (x y : Space) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖x - y‖)⁻¹

noncomputable def admissibleLO (C : ℝ) : Prop :=
  ∀ (N : ℕ) (_ : 0 < N) (P : Measure (Fin N → Space)), IsProbabilityMeasure P →
    (∀ σ : Equiv.Perm (Fin N), P.map (fun x i => x (σ i)) = P) →
    ∀ ρ : Space → ℝ≥0∞, Measurable ρ →
      (∑ i : Fin N, P.map (fun x => x i)) = volume.withDensity ρ →
      let pair := ∫⁻ x, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), coulomb (x i) (x j) ∂P
      let self := ∫⁻ x, ∫⁻ y, coulomb x y ∂(volume.withDensity ρ) ∂(volume.withDensity ρ)
      let power := ∫⁻ x, (ρ x) ^ (4 / 3 : ℝ) ∂volume
      pair ≠ ⊤ → self ≠ ⊤ → power ≠ ⊤ →
        -C * power.toReal ≤ pair.toReal - self.toReal / 2

noncomputable def controlCost (k : ℝ) (σ : ℝ≥0) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  let μ := (gaussianReal 0 (σ^2)).prod (gaussianReal 0 1)
  ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (k * (f w.1)^2 +
    (w.1 + f w.1 + g (w.1 + f w.1 + w.2))^2) ∂μ

abbrev ControlAnswer := ℝ → NNReal → ((ℝ → ℝ) × (ℝ → ℝ) × ℝ)

noncomputable def optimalControl (A : ControlAnswer) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ σ : ℝ≥0,
    let (f, g, value) := A k σ
    Measurable f ∧ Measurable g ∧ 0 ≤ value ∧
      controlCost k σ f g = ENNReal.ofReal value ∧
      ∀ u v : ℝ → ℝ, Measurable u → Measurable v →
        ENNReal.ofReal value ≤ controlCost k σ u v

end ProofGraph.ControlAndEnergies
