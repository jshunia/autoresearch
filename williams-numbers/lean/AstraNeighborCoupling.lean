import Mathlib

namespace AstraShunia

/-- A density with prescribed row and column averages from a bilinear form.
Here p and q are the two reference measures and a and b are restricted ones. -/
noncomputable def neighborWeight {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (K : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (p a : E) (q b : F) : ℝ :=
  K a q + K p b - K a b

/-- A mixed observation detects only the interaction of the two deleted pieces. -/
theorem neighborWeight_defect {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (K : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (p a : E) (q b : F) :
    neighborWeight K p a q b = K p q - K (p - a) (q - b) := by
  simp only [neighborWeight, map_sub, LinearMap.sub_apply]
  ring

/-- If the interaction vanishes the observation agrees with the product law. -/
theorem neighborWeight_preserved {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (K : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (p a : E) (q b : F) (hn : K p q = 1) (h : K (p - a) (q - b) = 0) :
    neighborWeight K p a q b = 1 := by
  rw [neighborWeight_defect, hn, h, sub_zero]

/-- An upper comparison function rules out any nonzero positive subsolution
detected by it. This uses only the symmetry of the integral operator. -/
theorem neighborWeight_dual {E : Type*} (pair : E → E → ℝ)
    (J : E → E) (c f : E) (hs : pair (J c) f = pair c (J f))
    (hc : pair c f ≤ pair (J c) f) (hf : pair c (J f) < pair c f) : False := by
  exact (not_lt_of_ge (hc.trans_eq hs)) hf

end AstraShunia
