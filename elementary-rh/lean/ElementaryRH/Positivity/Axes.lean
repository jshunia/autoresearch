import ElementaryRH.Positivity.Tone
import ElementaryRH.Densities.MixtureLemma

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set

def radius := 6*(exceptionCap+1)
theorem radius_pos : 0 < radius := by
  have := exceptionCap_pos
  unfold radius
  positivity

def axes : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

theorem axes_norm (i : Fin 4) : ‖axes i‖ = 1 := by fin_cases i <;> simp [axes]

theorem axes_bound {z : ℂ} {A : ℝ} (h : ∀ i, (axes i * z).re ≤ A) : ‖z‖ ≤ 2*A := by
  have t := h 0
  have u := h 1
  have v := h 2
  have w := h 3
  simp [axes] at t u v w
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (by rw [two_mul]; exact add_le_add (abs_le.mpr ⟨by linarith,t⟩) (abs_le.mpr ⟨by linarith,w⟩))

theorem same_shift (bad : ℂ → Set ℝ)
    (bd : ∀ w, ‖w‖ = 1 → volume (bad w) ≤ ENNReal.ofReal (2*exceptionCap)) :
    ∃ h, |h| ≤ radius ∧ ∀ i, h ∉ bad (axes i) := by
  have p := exceptionCap_pos
  by_contra! no
  have i : Icc (-radius) radius ⊆ ⋃ j : Fin 4, bad (axes j) := by
    intro h hh
    exact mem_iUnion.mpr (no h (abs_le.mpr hh))
  have h := (measure_mono (μ:=volume) i).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun j => bd _ (axes_norm j)))
  rw [volume_Icc,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at h
  have s := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  unfold radius at s
  norm_num at s
  linarith

theorem shift_exp {a h : ℝ} (hl : 0 ≤ a) (hu : a ≤ 1) (hh : |h| ≤ radius) :
    exp (a*h) ≤ exp radius := by
  apply exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hh

end ElementaryRH
