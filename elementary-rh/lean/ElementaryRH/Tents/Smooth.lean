import ElementaryRH.Tents.Signal

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {f g : ℝ → ℝ} {B K r S a u y : ℝ}

structure Supported (K : ℝ) (g : ℝ → ℝ) : Prop where
  int : Integrable g
  bound : ∀ u, |g u| ≤ exp K
  off : ∀ u, K < |u| → g u = 0

def smooth (g : ℝ → ℝ) (r v : ℝ) := ∫ u, g u * tent r (v-u)
def perturb (g : ℝ → ℝ) (r v : ℝ) := smooth g r v - smooth g r (v-c)

theorem tone_supported (hk : 0 < K) (hl : 0 ≤ a) (hu : a ≤ 1) (ξ : ℝ)
    {w : ℂ} (hw : ‖w‖ = 1) : Supported K (tone K a ξ w) :=
  ⟨tone_int hk hl hu hw ξ,fun u => (tone_le hw ..).trans (shade_le hk hl hu u),
    fun _ h => tone_off hk h.le⟩

theorem Supported.smooth_int (hg : Supported K g) (hr : 0 < r) (v : ℝ) :
    Integrable (fun u => g u * tent r (v-u)) := by
  refine hg.int.mul_bdd (c:=r⁻¹) ((tent_cont r).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  exact (Real.norm_of_nonneg (tent_val hr (v-u)).1).trans_le (tent_val hr _).2

theorem Supported.smooth_off (hg : Supported K g) (hr : 0 < r)
    {v : ℝ} (hv : K+r < |v|) : smooth g r v = 0 := by
  have eq (u : ℝ) : g u * tent r (v-u) = 0 := by
    rcases lt_or_ge K |u| with hu|hu
    · rw [hg.off _ hu,zero_mul]
    rw [tent_off hr (by linarith [abs_sub_abs_le_abs_sub v u] : r ≤ |v-u|), mul_zero]
  simp only [smooth,eq,integral_zero]

theorem Supported.smooth_bd (hg : Supported K g) (hr : 0 < r) (v : ℝ) :
    |smooth g r v| ≤ exp K := by
  have ti : Integrable (fun u => tent r (v-u)) := by
    simp_rw [sub_eq_add_neg]
    exact ((tent_int hr).comp_add_left v).comp_neg
  rw [smooth,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ti.const_mul (exp K)) (Eventually.of_forall fun u => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_val hr _).1]
    exact mul_le_mul_of_nonneg_right (hg.bound u) (tent_val hr _).1
  · rw [integral_const_mul,integral_sub_left_eq_self,tent_mass hr,mul_one]

def block (r v : ℝ) := (Icc (v-r) (v+r)).indicator (1 : ℝ → ℝ)

theorem block_int (r v : ℝ) : Integrable (block r v) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem block_mass (hr : 0 < r) (v : ℝ) : ∫ u, block r v u = 2*r := by
  rw [block,integral_indicator_one measurableSet_Icc,volume_real_Icc,max_eq_left (by linarith)]
  ring

theorem block_nn (r v u : ℝ) : 0 ≤ block r v u :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem tent_diff (hr : 0 < r) (v w u : ℝ) :
    |tent r (v-u)-tent r (w-u)| ≤ (block r v u + block r w u) * (r⁻¹ * (|v-w|/r)) := by
  have d := tent_lip hr (v-u) (w-u)
  rw [sub_sub_sub_cancel_right] at d
  by_cases h : r ≤ |v-u| ∧ r ≤ |w-u|
  · rw [tent_off hr h.1,tent_off hr h.2,sub_self,abs_zero]
    exact mul_nonneg (add_nonneg (block_nn ..) (block_nn ..)) (by positivity)
  refine d.trans (le_mul_of_one_le_left (by positivity) ?_)
  have s (z : ℝ) (h : ¬ r ≤ |z-u|) : block r z u = 1 := by
    obtain ⟨l,t⟩ := abs_lt.mp (lt_of_not_ge h)
    exact indicator_of_mem (show u ∈ Icc (z-r) (z+r) from ⟨by linarith,by linarith⟩) _
  rcases not_and_or.mp h with b|b
  · rw [s _ b]; exact le_add_of_nonneg_right (block_nn ..)
  · rw [s _ b]; exact le_add_of_nonneg_left (block_nn ..)

theorem Supported.smooth_lip (hg : Supported K g) (hr : 0 < r) (v w : ℝ) :
    |smooth g r v - smooth g r w| ≤ 4*exp K * r⁻¹ * |v-w| := by
  rw [smooth,smooth,← integral_sub (hg.smooth_int hr v) (hg.smooth_int hr w),← Real.norm_eq_abs]
  have t := (((block_int r v).add (block_int r w)).mul_const
    (r⁻¹ * (|v-w|/r))).const_mul (exp K)
  refine (norm_integral_le_of_norm_le t (Eventually.of_forall fun u => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul (hg.bound _) (tent_diff hr v w u) (abs_nonneg _) (exp_pos _).le
  · rw [integral_const_mul,integral_mul_const,integral_add' (block_int ..) (block_int ..),
      block_mass hr,block_mass hr]
    field_simp
    ring

theorem Supported.perturb_bd (hg : Supported K g) (hr : 0 < r) (v : ℝ) :
    |perturb g r v| ≤ 2 * exp K := by
  rw [perturb,two_mul]
  exact (abs_sub ..).trans (add_le_add (hg.smooth_bd hr _) (hg.smooth_bd hr _))

theorem Supported.perturb_lip (hg : Supported K g) (hr : 0 < r) (v w : ℝ) :
    |perturb g r v - perturb g r w| ≤ 8*exp K*r⁻¹ * |v-w| := by
  rw [perturb,perturb,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (hg.smooth_lip hr v w)
    (hg.smooth_lip hr (v-c) (w-c))).trans_eq ?_)
  rw [sub_sub_sub_cancel_right]
  ring

theorem Supported.perturb_off (hg : Supported K g) (hr : 0 < r) (hu : r ≤ 1)
    {v : ℝ} (hv : K+1+c < |v|) : perturb g r v = 0 := by
  have h := abs_sub_abs_le_abs_sub v c
  rw [abs_of_pos c_pos] at h
  rw [perturb,hg.smooth_off hr (by linarith [c_pos] : K+r < |v|),
    hg.smooth_off hr (by linarith : K+r < |v-c|),sub_self]

theorem Supported.perturb_partition (hg : Supported K g) (hr : 0 < r) (hu : r ≤ 1)
    (t : ℕ) (ht : K+1+c+c ≤ t*c) (v : ℝ) (hv : v ∈ Icc 0 c) :
    ∑ a : Fin (2*t), perturb g r (v + (shift a:ℝ)*c) = 0 := by
  let z (k : ℕ) := v + ((k:ℝ)-t)*c - c
  have eq (a : Fin (2*t)) : perturb g r (v + (shift a:ℝ)*c) =
      smooth g r (z (a.val+1)) - smooth g r (z a.val) := by
    have l : z a.val = v + (shift a:ℝ)*c - c := by simp [z,shift]
    have u : z (a.val+1) = v + (shift a:ℝ)*c := by simp [z,shift]; ring
    rw [perturb,l,u]
  have lo : K+r < |z 0| := lt_of_lt_of_le
    (by simp only [z,Nat.cast_zero]; linarith [c_pos,hv.2] : K+r < -z 0) (neg_le_abs _)
  have hi : K+r < |z (2*t)| := lt_of_lt_of_le
    (by unfold z; push_cast; linarith [hv.1,c_pos] : K+r < z (2*t)) (le_abs_self _)
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => smooth g r (z (k+1)) - smooth g r (z k)),
    Finset.sum_range_sub (fun k => smooth g r (z k)),hg.smooth_off hr hi,hg.smooth_off hr lo,sub_self]

end ElementaryRH
