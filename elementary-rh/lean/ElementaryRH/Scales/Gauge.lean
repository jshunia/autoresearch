import ElementaryRH.Scales.Slope

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

def gauge (K R q y : ℝ) := (K + max y 0)^809 * exp (level K R q y)
def inflate (K : ℝ) := K^809 * exp (2*breadth K)
def drift := (3:ℝ)^809 * exp 2

variable {K R q y h : ℝ}

theorem drift_pos : 0 < drift := by unfold drift; positivity
theorem inflate_pos (hk : 0 < K) : 0 < inflate K := by unfold inflate; positivity

theorem gauge_pos (hk : 0 < K) (R q y : ℝ) : 0 < gauge K R q y := by
  unfold gauge
  have := le_max_right y 0
  positivity

theorem level_base (hk : 0 < K) (R q y : ℝ) :
    -y/2 + max ((y-R)/2) 0 ≤ level K R q y := by
  have hw := breadth_pos hk
  refine (add_le_add_right (hinge_bounds hw ((y-R)/2)).1 _).trans (le_add_of_nonneg_right ?_)
  split
  · exact (le_max_right _ _).trans (hinge_bounds hw _).1
  · exact le_rfl

theorem level_aux (hk : 0 < K) (R q y : ℝ) :
    q*exp (-y) ≤ exp (level K R q y) := by
  rcases le_or_gt q 0 with hq|hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hq (exp_pos _).le).trans (exp_pos _).le
  conv_lhs => lhs; rw [← exp_log hq]
  rw [← exp_add,exp_le_exp,level]
  simp only [hq, ↓reduceIte]
  have hw := breadth_pos hk
  linarith [(le_max_right _ _).trans (hinge_bounds hw ((y-R)/2)).1,
    (le_max_left _ _).trans (hinge_bounds hw (log q-y/2)).1]

theorem gauge_exp (hk : 1 ≤ K) (R q y : ℝ) : exp (level K R q y) ≤ gauge K R q y :=
  le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (hk.trans (le_add_of_nonneg_right (le_max_right ..))))

theorem gauge_floor (hk : 1 ≤ K) (R q y : ℝ) : exp (-R/2) ≤ gauge K R q y := by
  refine (exp_le_exp.mpr ?_).trans (gauge_exp hk R q y)
  linarith [level_base (zero_lt_one.trans_le hk) R q y,le_max_left ((y-R)/2) 0]

theorem gauge_early (hk : 1 ≤ K) (R : ℝ) (hq : 0 ≤ q) {Y : ℝ} (hY : 0 ≤ Y) (hy : y ≤ Y) :
    1+q ≤ 2*exp Y * gauge K R q y := by
  have h := zero_lt_one.trans_le hk
  have a : exp (-Y) ≤ exp (level K R q y) :=
    exp_le_exp.mpr (by linarith [level_base h R q y,le_max_right ((y-R)/2) 0])
  have b : q*exp (-Y) ≤ exp (level K R q y) :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hy)) hq).trans (level_aux h R q y)
  have g := gauge_exp hk R q y
  have u : (1+q)*exp (-Y) ≤ 2*gauge K R q y := by linarith
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos Y)] at u
  linarith

theorem gauge_lower (hk : 1 ≤ K) (R q : ℝ) (hy : 0 ≤ y) :
    (1+y)^809 * exp (-y/2) * (1+q*exp (-y/2)) ≤ 2*gauge K R q y := by
  have h := zero_lt_one.trans_le hk
  have t : exp (-y/2) * (1+q*exp (-y/2)) ≤ 2*exp (level K R q y) := by
    rw [mul_add,mul_one,mul_left_comm,← exp_add,add_halves]
    linarith [level_aux h R q y, exp_le_exp.mpr (show -y/2 ≤ level K R q y by
      linarith [level_base h R q y,le_max_right ((y-R)/2) 0])]
  rw [mul_assoc,gauge,max_eq_left hy,mul_left_comm (2:ℝ)]
  exact (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (1+y)^809)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity))

theorem gauge_remove (hk : 1 ≤ K) (hy : 0 ≤ y) (h : q*exp (-y/2) ≤ 1) :
    gauge K y q y ≤ inflate K * ((1+y)^809 * exp (-y/2)) := by
  have hw := breadth_pos (zero_lt_one.trans_le hk)
  have ht : level K y q y ≤ 2*breadth K + -y/2 := by
    have e := (hinge_bounds hw ((y-y)/2)).2
    rw [sub_self,zero_div,max_self,zero_add] at e
    unfold level
    rw [sub_self,zero_div]
    split
    next hq =>
      have a : log q-y/2 ≤ 0 := by
        rw [← exp_le_one_iff,sub_eq_add_neg,exp_add,exp_log hq,← neg_div]
        exact h
      have b := (hinge_bounds hw (log q-y/2)).2
      rw [max_eq_right a] at b
      linarith
    next => linarith
  rw [gauge,inflate,max_eq_left hy,mul_mul_mul_comm (K^809),← mul_pow,← exp_add]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by nlinarith) _) (exp_le_exp.mpr ht)
    (exp_pos _).le (by have : 0 < K := zero_lt_one.trans_le hk; positivity)

theorem gauge_near (hk : 0 < K) (R q y : ℝ) (hh : |h| ≤ 2*K) :
    exp (slope K R q y * h) * gauge K R q (y+h) ≤ drift * gauge K R q y := by
  have t : K + max (y+h) 0 ≤ 3*(K + max y 0) := by
    rw [add_comm K (max (y+h) 0),← le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith [le_max_left y 0,le_max_right y 0,le_abs_self h]
  have p := exp_le_exp.mpr (level_near hk R q y hh)
  rw [add_comm (level K R q y),exp_add,exp_add] at p
  rw [gauge,gauge,drift,mul_left_comm,mul_mul_mul_comm (3^809:ℝ),← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (add_nonneg hk.le (le_max_right ..)) t _)
    p (by positivity) (by have := le_max_right y 0; positivity)

theorem gauge_backward (hk : 0 < K) (R y : ℝ) (hh : 0 ≤ h) :
    gauge K R 0 (y-h) ≤ exp (h/2) * gauge K R 0 y := by
  rw [gauge,gauge,mul_left_comm (exp _),← exp_add]
  exact mul_le_mul (pow_le_pow_left₀ (add_nonneg hk.le (le_max_right ..))
    (add_le_add_right (max_le_max (sub_le_self y hh) le_rfl) _) _) (exp_le_exp.mpr (level_backward hk R y hh))
    (exp_pos _).le (by have := le_max_right y 0; positivity)

end ElementaryRH
