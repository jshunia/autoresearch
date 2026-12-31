import ElementaryRH.Regularized.Split

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def value (s : ℂ) :=
  if s = 0 then -1 / 2 else
    (integralPart s - 1 / s - 1 / (1 - s)) / ((π:ℂ) ^ (-s/2) * Complex.Gamma (s/2))

theorem factor_ne (h : s ≠ 0) (hn : ¬∃ n : ℕ, s = -2*(n+1)) :
    (π:ℂ) ^ (-s/2) * Complex.Gamma (s/2) ≠ 0 := by
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr pi_pos.ne')))
    (Complex.Gamma_ne_zero ?_)
  intro n e
  cases n with
  | zero => exact h (by simpa using e)
  | succ m =>
    apply hn
    refine ⟨m,?_⟩
    push_cast at e
    linear_combination 2*e

theorem to_symmetric (hz : value s = 0) (hn : ¬∃ n : ℕ, s = -2*(n+1)) (h : s ≠ 1) :
    P s = 0 := by
  have p : s ≠ 0 := fun e => by norm_num [value,e] at hz
  rw [value,ite_eq_right p,div_eq_zero_iff] at hz
  have q := hz.resolve_right (factor_ne p hn)
  rw [integralPart_eq] at q
  have u : 1-s ≠ 0 := sub_ne_zero.mpr h.symm
  rw [P]
  field_simp at q
  linear_combination -q

theorem value_critical_line (hG : CentralBound) (s : ℂ) (hz : value s = 0) (hn : ¬∃ n : ℕ, s = -2*(n+1))
    (h : s ≠ 1) : s.re = 1/2 :=
  critical_line hG s (to_symmetric hz hn h)

end ElementaryRH.Moments
