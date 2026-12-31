import ElementaryRH.Positivity.Direct

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {f g : ℝ → ℝ} {B K r S a u y : ℝ}

def tent (r v : ℝ) := r⁻¹ * hat (v/r)

theorem tent_cont (r : ℝ) : Continuous (tent r) := by
  have := hat_cont
  unfold tent
  fun_prop

theorem tent_val (hr : 0 < r) (v : ℝ) : 0 ≤ tent r v ∧ tent r v ≤ r⁻¹ :=
  ⟨mul_nonneg (by positivity) (hat_le _).1, mul_le_of_le_one_right (by positivity) (hat_le _).2⟩

theorem tent_off (hr : 0 < r) (hu : r ≤ |u|) : tent r u = 0 := by
  have t : 1 ≤ |u/r| := by rw [abs_div,abs_of_pos hr]; exact (one_le_div hr).mpr hu
  rw [tent,hat_off t,mul_zero]

theorem tent_int (hr : 0 < r) : Integrable (tent r) := (hat_int.comp_div hr.ne').const_mul _

theorem tent_mass (hr : 0 < r) : ∫ x, tent r x = 1 := by
  unfold tent
  rw [integral_const_mul,Measure.integral_comp_div,hat_mass,smul_eq_mul,
    abs_of_pos hr,mul_one,inv_mul_cancel₀ hr.ne']

theorem tent_lip (hr : 0 < r) (u v : ℝ) : |tent r u - tent r v| ≤ r⁻¹ * (|u-v|/r) := by
  rw [tent,tent,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hr)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hr).le
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply (abs_abs_sub_abs_le ..).trans
  rw [← sub_div,abs_div,abs_of_pos hr]

theorem tent_neg (r u : ℝ) : tent r (-u) = tent r u := by simp [tent,hat,neg_div]

theorem sample_cut {v : ℝ} (off : ∀ x, S < |x| → g x = 0) (hb : y+S ≤ v) :
    sample g y = ∑ n ∈ Finset.Ioc 0 ⌊exp v⌋₊, weight n * g (log n-y) := by
  refine sample_eq fun n hn => off _ ?_
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have h := (lt_log_iff_exp_lt hp).mpr ((Nat.floor_lt (exp_pos _).le).mp hn)
  exact lt_of_lt_of_le (by linarith : S < log n-y) (le_abs_self _)

theorem sample_cont (hc : Continuous g) (off : ∀ x, S < |x| → g x = 0) :
    Continuous (sample g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have t : Continuous (fun y => ∑ n ∈ Finset.Ioc 0 ⌊exp (x+1+S)⌋₊,
      weight n * g (log n-y)) := by fun_prop
  refine (t.continuousAt (x:=x)).congr ?_
  filter_upwards [gt_mem_nhds (by linarith : x < x+1)] with y hy
  exact (sample_cut off (add_le_add_left (le_of_lt hy) S)).symm

theorem sample_tent_cont (hr : 0 < r) : Continuous (sample (tent r)) :=
  sample_cont (tent_cont _) (fun _ h => tent_off hr h.le)

end ElementaryRH
