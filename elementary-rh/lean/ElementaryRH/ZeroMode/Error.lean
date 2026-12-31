import ElementaryRH.ZeroMode.Mass

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {a K R M y H η ε : ℝ}

def modeError (K a y v : ℝ) :=
  (carry v:ℂ)*Z F K a (y-v) 0 - (pay a v:ℂ)*Z F K a y 0

theorem modeError_int (ha : a ≤ 1/2) (K y : ℝ) : Integrable (modeError K a y) :=
  (carryZ_int ..).sub (((pay_int ha).ofReal (𝕜:=ℂ)).mul_const _)

theorem modeError_id (K a y v : ℝ) : modeError K a y v =
    (pay a v:ℂ) * ((exp (a*(-v)):ℂ)*Z F K a (y+ -v) 0 - Z F K a y 0) := by
  rw [modeError,mul_sub,← mul_assoc (↑(pay a v):ℂ),← Complex.ofReal_mul,
    pay,mul_assoc (carry v),← exp_add,show a*v+a*(-v)=0 by ring,exp_zero,mul_one,sub_eq_add_neg y v]

theorem modeError_near (hs : Scaled F K R 0 M) (hk : 1 ≤ K) (hm : 0 ≤ M)
    (he : ShiftCost η ε) (ha : a = slope K R 0 y) {v : ℝ} (hv : |v| ≤ η*K) :
    ‖modeError K a y v‖ ≤ pay a v * (loss ε * (M*gauge K R 0 y)) := by
  subst a
  have t := hs.shift signal_F (zero_lt_one.trans_le hk) hm he (by rwa [abs_neg] : |-v| ≤ η*K) y 0
  rw [phase_zero,one_mul] at t
  rw [modeError_id,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pay_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left t (pay_nonneg ..)

theorem modeError_far (hs : Scaled F K R 0 M) (hk : 1 ≤ K) (hm : 0 ≤ M)
    (ha : a = slope K R 0 y) {v : ℝ} (hv : 0 ≤ v) :
    ‖modeError K a y v‖ ≤ exp (-1/4*v) * (21 * (M*gauge K R 0 y)) := by
  subst a
  have ht := mul_nonneg hm (gauge_pos (zero_lt_one.trans_le hk) R 0 y).le
  rw [modeError]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (pay_nonneg _ _),Real.norm_of_nonneg (carry_bounds _).1]
  have t := mul_le_mul (carry_bounds v).2 (hs.tail signal_F hk hm hv y 0)
    (norm_nonneg _) (exp_pos _).le
  have u := mul_le_mul (pay_upper (slope K R 0 y) v) (hs y 0) (norm_nonneg _) (exp_pos _).le
  refine (add_le_add t u).trans ?_
  generalize M * gauge K R 0 y = T at ht ⊢
  rw [← mul_assoc, mul_left_comm (exp _) 20, ← exp_add,
    show exp (-1/4*v) * (21*T) = 20*exp (-1/4*v)*T + exp (-1/4*v)*T by ring]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) (by norm_num)) ht
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [slope_half K R y])) ht

theorem modeError_bound (hs : Scaled F K R 0 M) (hk : 1 ≤ K) (hm : 0 ≤ M)
    (he : ShiftCost η ε) (hε : 0 < ε) (ha : a = slope K R 0 y)
    (hh : 1 ≤ H) (hx : H ≤ η*K) (v : ℝ) :
    ‖modeError K a y v‖ ≤ pay a v * (loss ε * (M*gauge K R 0 y)) +
      expTail H (-1/4) v * (21*(M*gauge K R 0 y)) := by
  rw [expTail]
  by_cases hv : v ∈ Ioi H
  · rw [indicator_of_mem hv]
    have h : 0 ≤ v := le_trans (by linarith : 0 ≤ H) (le_of_lt hv)
    have := loss_pos hε
    have := gauge_pos (zero_lt_one.trans_le hk) R 0 y
    exact (modeError_far hs hk hm ha h).trans
      (le_add_of_nonneg_left (mul_nonneg (pay_nonneg ..) (by positivity)))
  rw [indicator_of_notMem hv,zero_mul,add_zero]
  rcases lt_or_ge v (-c) with lo|lo
  · simp [modeError,pay,carry_zero lo]
  have up : v ≤ H := le_of_not_gt hv
  exact modeError_near hs hk hm he ha (abs_le.mpr ⟨by linarith [c_le],by linarith⟩)

end ElementaryRH
