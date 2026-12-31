import ElementaryRH.Tents.Smooth

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Finset
variable {f g : ℝ → ℝ} {B K r S a u y : ℝ}

theorem sample_add_mul (hf : ∀ v, S < |v| → f v = 0) (hg : ∀ v, S < |v| → g v = 0)
    (t y : ℝ) :
    sample (fun v => f v + t * g v) y = sample f y + t * sample g y := by
  have off (v : ℝ) (hv : S < |v|) : f v + t * g v = 0 := by rw [hf _ hv,hg _ hv,mul_zero,add_zero]
  rw [sample_cut off le_rfl,sample_cut hf le_rfl,sample_cut hg le_rfl,
    mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

theorem Supported.smooth_exchange (hg : Supported K g) (hr : 0 < r) (y : ℝ) :
    (∫ u, g u * sample (tent r) (y+u)) = sample (smooth g r) y := by
  let s := Ioc 0 ⌊exp (y+(K+r))⌋₊
  have hi (n : ℕ) : Integrable (fun u => weight n * (g u * tent r (log n-y-u))) :=
    (hg.smooth_int hr _).const_mul _
  have eq (u : ℝ) : g u * sample (tent r) (y+u) =
      ∑ n ∈ s, weight n * (g u * tent r (log n-y-u)) := by
    rcases lt_or_ge K |u| with h|h
    · simp [hg.off u h]
    rw [sample_cut (fun _ h => tent_off hr h.le)
      (by linarith [le_abs_self u] : y+u+r ≤ y+(K+r)),mul_sum]
    apply sum_congr rfl
    intro n _
    rw [← sub_sub,mul_left_comm]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun n _ => hi n),sample_cut (fun _ h => hg.smooth_off hr h) le_rfl]
  exact sum_congr rfl fun _ _ => integral_const_mul ..

theorem Supported.perturb_sample (hg : Supported K g) (hr : 0 < r) (y : ℝ) :
    sample (perturb g r) y = sample (smooth g r) y - sample (smooth g r) (y+c) := by
  have off (v : ℝ) (hv : K+r+c < |v|) : perturb g r v = 0 := by
    have h := abs_sub_abs_le_abs_sub v c
    rw [abs_of_pos c_pos] at h
    rw [perturb,hg.smooth_off hr (by linarith [c_pos] : K+r < |v|),
      hg.smooth_off hr (by linarith : K+r < |v-c|),sub_self]
  have s (v : ℝ) (h : K+r < |v|) := hg.smooth_off hr h
  rw [sample_cut off le_rfl,sample_cut s (by linarith [c_pos] : y+(K+r) ≤ y+(K+r+c)),
    sample_cut s (by linarith : y+c+(K+r) ≤ y+(K+r+c)),← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [perturb,mul_sub,sub_sub]

theorem Supported.perturb_eq (hg : Supported K g) (hr : 0 < r) (hu : r ≤ 1) (y : ℝ) :
    (∫ u, g u * Utent r (y+u)) = sample (perturb g r) y := by
  have i (x : ℝ) : Integrable (fun u => g u * sample (tent r) (x+u)) := by
    have b : Signal (sample (tent r)) (6*exp 2*r⁻¹) := by
      refine ⟨(sample_tent_cont hr).measurable,fun v => ?_⟩
      rw [abs_of_nonneg (sample_tent_bound hr hu _).1]
      exact (sample_tent_bound hr hu _).2
    exact b.test_int hg.int x
  have e (u : ℝ) : g u * Utent r (y+u) =
      g u * sample (tent r) (y+u) - g u * sample (tent r) (y+c+u) := by
    rw [Utent,Vtent,Vtent,add_right_comm y u c,sub_sub_sub_cancel_right,mul_sub]
  simp_rw [e]
  rw [integral_sub (i y) (i (y+c)),hg.perturb_sample hr,hg.smooth_exchange hr,hg.smooth_exchange hr]

end ElementaryRH
