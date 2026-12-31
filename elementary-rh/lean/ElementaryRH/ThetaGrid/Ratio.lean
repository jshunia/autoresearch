import ElementaryRH.ThetaGrid.Pair

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

variable {r L m n k d : ℕ}

theorem ratio_nn (L d : ℕ) : 0 ≤ ratio L d := by unfold ratio; positivity
theorem ratio_zero (L : ℕ) : ratio L 0 = 1 := by
  rw [ratio,Nat.add_zero,← Nat.centralBinom_eq_two_mul_choose,div_self]
  exact_mod_cast Nat.centralBinom_ne_zero L

theorem ratio_step (h : k < L) :
    ratio L (k+1) = ratio L k * (((L:ℝ)-k)/(L+k+1)) := by
  have a := Nat.choose_succ_right_eq (2*L) (L+k)
  rw [show 2*L-(L+k) = L-k by omega] at a
  have e : ((2*L).choose (L+k+1):ℝ)*(L+k+1) = ((2*L).choose (L+k):ℝ)*((L:ℝ)-k) := by
    simpa only [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_add,Nat.cast_one] using
        congrArg (fun n : ℕ => (n:ℝ)) a
  rw [ratio,ratio,← Nat.add_assoc]
  have b : (L.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero L
  field_simp
  linarith

theorem one_sub_exp_bound {x : ℝ} (hx : x < 1) :
    exp (-(x/(1-x))) ≤ 1-x := by
  have p := sub_pos.mpr hx
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x/(1-x))) p.le
  rw [mul_add,mul_div_cancel₀ x p.ne',mul_one] at h
  nlinarith

theorem ratio_upper (h : d ≤ L) {b : ℝ} (hu : (L:ℝ)+d ≤ b) :
    ratio L d ≤ exp (-((d:ℝ)^2)/b) := by
  induction d with
  | zero => simp [ratio_zero]
  | succ k ih =>
    rw [Nat.cast_succ] at hu ⊢
    have e : k < L := h
    have p : (k:ℝ) ≤ L := by exact_mod_cast e.le
    have q : 0 < (L:ℝ)+k+1 := by positivity
    have t : ((L:ℝ)-k)/(L+k+1) ≤ exp (-(2*k+1:ℝ)/b) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [neg_div,neg_add_eq_sub]
      have lt : (2*k+1:ℝ)/b ≤ (2*k+1)/(L+k+1) :=
        div_le_div_of_nonneg_left (by positivity) q (by linarith)
      linarith [show ((L:ℝ)-k)/(L+k+1) + (2*k+1)/(L+k+1) = 1 by field_simp; ring]
    rw [ratio_step e,show -((k+1:ℝ)^2)/b = -((k:ℝ)^2)/b + -(2*k+1:ℝ)/b by ring,exp_add]
    exact mul_le_mul (ih e.le (by linarith)) t (div_nonneg (sub_nonneg.mpr p) q.le) (exp_pos _).le

theorem ratio_lower {b : ℝ} (hb : 0 < b) (hu : b ≤ (L:ℝ)-d) :
    exp (-((d:ℝ)^2)/b) ≤ ratio L d := by
  induction d with
  | zero => simp [ratio_zero]
  | succ k ih =>
    rw [Nat.cast_succ] at hu ⊢
    have p : (k:ℝ) < L := by linarith
    have pn : (L:ℝ)-k ≠ 0 := (sub_pos.mpr p).ne'
    have e : k < L := by exact_mod_cast p
    have q : 0 < (L:ℝ)+k+1 := by positivity
    have t : exp (-(2*k+1:ℝ)/b) ≤ ((L:ℝ)-k)/(L+k+1) := by
      rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have d : (2*k+1:ℝ)/((L:ℝ)-k) ≤ (2*k+1)/b :=
        div_le_div_of_nonneg_left (by positivity) hb (by linarith)
      have a := (add_le_add_left d 1).trans (add_one_le_exp _)
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ ((L:ℝ)-k)/(L+k+1) by
        exact div_nonneg (sub_nonneg.mpr p.le) q.le)
      have u : (2*k+1:ℝ)/((L:ℝ)-k) + 1 = ((L:ℝ)+k+1)/(L-k) := by
        field_simp [pn]
        ring
      rw [u,div_mul_div_cancel₀ q.ne',div_self pn] at b
      linarith
    rw [ratio_step e,show -((k+1:ℝ)^2)/b = -((k:ℝ)^2)/b + -(2*k+1:ℝ)/b by ring, exp_add]
    exact mul_le_mul (ih (by linarith)) t (exp_pos _).le (ratio_nn ..)

end ElementaryRH.Binomial
