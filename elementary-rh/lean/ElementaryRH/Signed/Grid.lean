import ElementaryRH.Signed.Reference

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

variable {g : ℝ → ℝ} {K r C y R M a ξ : ℝ}

def gain (K : ℝ) := c/(5*K)/(2*exp K)
def lipCost (K : ℝ) := 2*K⁻¹ + gain K * (8*exp K)
def altered (K r : ℝ) (g : ℝ → ℝ) (v : ℝ) :=
  slide (reference K) v + gain K * perturb g r v

theorem gain_pos (hk : 0 < K) : 0 < gain K := by have := c_pos; unfold gain; positivity
theorem lipCost_pos (hk : 0 < K) : 0 < lipCost K := by have := gain_pos hk; unfold lipCost; positivity

theorem altered_grid (hk : Fits K radius) (hg : Supported K g) (hr : 0 < r) (hu : r ≤ 1) :
    GridWeight (3*K+c) (lipCost K * r⁻¹) (altered K r g) where
  radius := add_nonneg (mul_nonneg (by norm_num) hk.pos.le) c_pos.le
  lip_nonneg := mul_nonneg (lipCost_pos hk.pos).le (inv_pos.mpr hr).le
  bounded v := by
    rw [altered]
    rcases le_or_gt |v| (K+1+c) with hv|hv
    · rw [reference_plateau hk hv]
      have e : |gain K * perturb g r v| ≤ c/(5*K) := by
        rw [abs_mul,abs_of_pos (gain_pos hk.pos)]
        exact (mul_le_mul_of_nonneg_left (hg.perturb_bd hr v) (gain_pos hk.pos).le).trans_eq
          (div_mul_cancel₀ _ (by positivity))
      have lo := hk.pos
      have t : c/(5*K) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [c_le,hk.large])
      constructor <;> linarith [abs_le.mp e]
    · rw [hg.perturb_off hr hu hv,mul_zero,add_zero]
      exact (slide_grid (reference_density hk.pos)).bounded v
  vanishes v hv := by
    rw [altered,hg.perturb_off hr hu (by linarith [hk.large] : K+1+c < |v|),
      slide_vanishes (reference_density hk.pos) v hv,mul_zero,add_zero]
  lip u v := by
    rw [altered,altered,add_sub_add_comm,← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (gain_pos hk.pos)]
    apply (add_le_add (slide_lip (reference_density hk.pos) u v)
      (mul_le_mul_of_nonneg_left (hg.perturb_lip hr u v) (gain_pos hk.pos).le)).trans
    have ht : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hu
    have hK := hk.pos
    have p := le_mul_of_one_le_right (show 0 ≤ 2*K⁻¹ * |u-v| by positivity) ht
    unfold lipCost
    linarith only [p]
  partition t ht v hv := by
    have i := (slide_grid (reference_density hk.pos)).partition t ht v hv
    have j := hg.perturb_partition hr hu t (by linarith [hk.large]) v hv
    unfold altered
    rw [Finset.sum_add_distrib,← Finset.mul_sum,i,j,mul_zero,add_zero]

theorem altered_eq (hk : Fits K radius) (hg : Supported K g) (hr : 0 < r) (hu : r ≤ 1)
    (y : ℝ) :
    sample (altered K r g) y - c = (sample (slide (reference K)) y - c) +
      gain K * (∫ u, g u * Utent r (y+u)) := by
  unfold altered
  rw [hg.perturb_eq hr hu,sample_add_mul (slide_grid (reference_density hk.pos)).vanishes
    (fun v h => hg.perturb_off hr hu (by linarith [hk.large] : K+1+c < |v|))]
  ring

theorem rate_shift {h y : ℝ} (hy : radius ≤ y) (hh : |h| ≤ radius) :
    baseRate (y+h) ≤ (2:ℝ)^809 * exp (radius/2) * baseRate y := by
  have p := radius_pos.le.trans hy
  obtain ⟨l,u⟩ := abs_le.mp hh
  rw [baseRate,baseRate,decay,decay,mul_mul_mul_comm ((2:ℝ)^809),← mul_pow,← exp_add]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

end ElementaryRH
