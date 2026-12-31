import ElementaryRH.Tents.Exchange

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Finset
variable {g : ℝ → ℝ} {K r C y R M a ξ : ℝ}

theorem Fits.large (hk : Fits K radius) : 3 ≤ K := by
  obtain ⟨H,η,ε,_,_,_,_,he,_,h⟩ := hk.params
  have t := h.trans (mul_le_of_le_one_left hk.pos.le he.2.1)
  unfold radius at t
  linarith [exceptionCap_pos]

def patch (K i u : ℝ) := hat ((u-K*i)/K)
def reference (K u : ℝ) := (∑ i ∈ offsets, patch K i u) / (5*K)

theorem patch_int (hk : 0 < K) (i : ℝ) : Integrable (patch K i) :=
  (hat_int.comp_div hk.ne').comp_sub_right _

theorem patch_mass (hk : 0 < K) (i : ℝ) : (∫ u, patch K i u) = K := by
  unfold patch
  rw [integral_sub_right_eq_self (fun u => hat (u/K)),Measure.integral_comp_div,hat_mass,
    abs_of_pos hk,smul_eq_mul,mul_one]

theorem patch_eq (hk : 0 < K) (i u : ℝ) : patch K i u = hat (u/K-i) := by
  rw [patch,sub_div,mul_div_cancel_left₀ _ hk.ne']

theorem reference_eq (hk : 0 < K) {u : ℝ} (hu : |u| ≤ 2*K) : reference K u = 1 / (5*K) := by
  have h : |u/K| ≤ 2 := by rw [abs_div,abs_of_pos hk]; exact (div_le_iff₀ hk).mpr hu
  simp_rw [reference,patch_eq hk,hat_partition h]

theorem reference_density (hk : 0 < K) : Density (3*K) K⁻¹ (reference K) := by
  have hi : Integrable (fun u => ∑ i ∈ offsets, patch K i u) :=
    integrable_finsetSum _ fun i _ => patch_int hk i
  refine ⟨by positivity,by positivity,hi.div_const _,?_,?_,?_⟩
  · unfold reference
    rw [integral_div,integral_finsetSum _ (fun i _ => patch_int hk i)]
    simp_rw [patch_mass hk]
    rw [sum_const,offsets_card,nsmul_eq_mul]
    push_cast
    exact div_self (by positivity)
  · intro u
    refine ⟨div_nonneg (sum_nonneg fun _ _ => (hat_le _).1) (by positivity),?_⟩
    have h : (∑ i ∈ offsets, patch K i u) ≤ ∑ _i ∈ offsets, (1:ℝ) :=
      sum_le_sum fun i _ => (hat_le _).2
    rw [sum_const,offsets_card,nsmul_eq_mul,mul_one] at h
    unfold reference
    apply (div_le_iff₀ (by positivity : 0 < 5*K)).mpr
    push_cast at h
    rwa [mul_left_comm,inv_mul_cancel₀ hk.ne',mul_one]
  · intro u hu
    unfold reference
    rw [sum_eq_zero,zero_div]
    intro i hi
    rw [patch_eq hk]
    have d : 3 < |u/K| := by rw [abs_div,abs_of_pos hk]; exact (lt_div_iff₀ hk).mpr hu
    exact hat_off (by linarith [mem_offsets hi,abs_sub_abs_le_abs_sub (u/K) i])

theorem reference_plateau (hk : Fits K radius) {v : ℝ} (hv : |v| ≤ K+1+c) :
    slide (reference K) v = c / (5*K) := by
  have e : Set.EqOn (reference K) (fun _ => 1/(5*K)) (Set.Ico (v-c) v) := by
    intro u hu
    exact reference_eq hk.pos (abs_le.mpr (by
      constructor <;> linarith [abs_le.mp hv,hu.1,hu.2,c_le,hk.large]))
  rw [slide,setIntegral_congr_fun measurableSet_Ico e,setIntegral_const,
    volume_real_Ico,sub_sub_cancel,max_eq_left c_pos.le,smul_eq_mul,mul_one_div]

theorem patch_test (hk : 0 < K) (i y : ℝ) :
    (∫ u, patch K i u * F (y+u)) = K * (Z F K 0 (y+K*i) 0).re := by
  rw [← signal_F.shade_eq hk,← integral_add_right_eq_self
    (fun u => patch K i u * F (y+u)) (K*i)]
  congr 1
  funext u
  rw [patch,add_sub_cancel_right,shade,zero_mul,exp_zero,mul_one,add_right_comm,add_assoc]

theorem equation27 (hk : Fits K radius)
    (h : NearBound F K 0 y (C*baseRate y)) :
    |sample (slide (reference K)) y - c| ≤ C*baseRate y := by
  have b (i : ℝ) (hi : i ∈ offsets) :
      |∫ u, patch K i u * F (y+u)| ≤ K*(C*baseRate y) := by
    rw [patch_test hk.pos,abs_mul,abs_of_pos hk.pos]
    apply mul_le_mul_of_nonneg_left _ hk.pos.le
    apply (Complex.abs_re_le_norm _).trans
    have l : |K*i| ≤ 2*K := by
      rw [abs_mul,abs_of_pos hk.pos,mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_offsets hi) hk.pos.le
    simpa using h (K*i) l 0
  rw [← integral_slide (reference_density hk.pos)]
  unfold reference
  simp_rw [div_mul_eq_mul_div,integral_div,Finset.sum_mul]
  rw [integral_finsetSum offsets (fun i _ => signal_F.test_int (patch_int hk.pos i) y),
    abs_div,abs_of_pos (mul_pos (by norm_num) hk.pos),div_le_iff₀ (mul_pos (by norm_num) hk.pos)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum b).trans_eq ?_)
  rw [sum_const,offsets_card,nsmul_eq_mul]
  push_cast
  ring

end ElementaryRH
