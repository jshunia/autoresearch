import RH.Primes.Search.WideSound
import Mathlib.NumberTheory.Chebyshev

open Filter Asymptotics Chebyshev Finset Real RampWindow.Wide
open scoped Topology

namespace ElementaryRH

def PrimeNumberTheorem : Prop := ψ ~[atTop] (fun x : ℝ => x)

theorem theta_ratio (h : PrimeNumberTheorem) :
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  have small : sqrt =o[atTop] (fun x : ℝ => x) := by
    refine (isLittleO_iff_tendsto' (Eventually.of_forall (by rintro x rfl; exact sqrt_zero))).mpr ?_
    refine ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (div_eq_div_iff (sqrt_pos_of_pos hx).ne' hx.ne').mpr (by rw [one_mul, mul_self_sqrt hx.le])
  have hp := (isEquivalent_iff_tendsto_one (v := fun x : ℝ => x)
    ((eventually_gt_atTop 0).mono fun _ hx => hx.ne')).mp h
  have err := (isBigO_psi_sub_theta_sqrt.trans_isLittleO small).tendsto_div_nhds_zero
  simpa only [Pi.div_def, Pi.sub_apply, sub_div, sub_sub_cancel, sub_zero] using hp.sub err

private theorem theta_dilate (h : PrimeNumberTheorem) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => θ (↑(d*k)) / d) atTop (𝓝 (k:ℝ)) := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : Tendsto (fun d : ℕ => (d:ℝ) * k) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const pos
  have hs := ((theta_ratio h).comp hd).mul_const (k:ℝ)
  rw [one_mul] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d dp
  simp only [Function.comp_apply, Nat.cast_mul]
  field_simp

theorem block_sum {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ block a b, log p.val = θ b - θ a := by
  erw [eq_sub_iff_add_eq, add_comm, block, theta, theta, Nat.floor_natCast, Nat.floor_natCast,
    sum_subtype_eq_sum_filter (fun i : ℕ => log i), sum_filter, sum_filter, sum_filter]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) hab

theorem eventually_cell_of_pnt (h : PrimeNumberTheorem) {a n : ℕ} (hn : 0 < n)
    (ha : 2*n ≤ a) : ∀ᶠ d : ℕ in atTop, checkCell n (d*a) (d*(a+1)) = true := by
  have ha' : 0 < a := by omega
  have ap := Nat.cast_pos (α:=ℝ) |>.mpr ha'
  have np := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have cost : keep n * (log ((a:ℝ)+1) - log a) * (a+1) < 1 := by
    have size : 2*(n:ℝ) ≤ a := by exact_mod_cast ha
    rw [← log_div (by positivity) ap.ne']
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity)) (keep_nonneg hn)) (by positivity)) ?_
    unfold keep
    field_simp
    linarith
  have lim := (theta_dilate h (Nat.succ_pos a)).sub (theta_dilate h ha')
  rw [Nat.cast_add_one, add_sub_cancel_left] at lim
  filter_upwards [lim.eventually_const_lt cost, eventually_gt_atTop 0] with d good pos
  have dp := Nat.cast_pos (α:=ℝ) |>.mpr pos
  apply (checkCell_iff hn (Nat.mul_pos pos ha') (Nat.mul_pos pos (Nat.succ_pos a))).mpr
  rw [block_sum (Nat.mul_le_mul_left d (Nat.le_succ a))]
  rw [← sub_div, lt_div_iff₀ dp] at good
  refine le_trans ?_ good.le
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add_one, log_mul dp.ne' (by positivity),
    log_mul dp.ne' ap.ne', add_sub_add_left_eq_sub]
  exact le_of_eq (by ring)

end ElementaryRH
