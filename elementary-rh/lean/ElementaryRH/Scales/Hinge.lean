import ElementaryRH.Window.Sharp

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

def incline (w x : ℝ) := min (max ((x+w)/(2*w)) 0) 1
def hinge (w x : ℝ) := incline w x * x + w * incline w x * (1 - incline w x)

variable {w x h : ℝ}

theorem incline_bounds (w x : ℝ) : 0 ≤ incline w x ∧ incline w x ≤ 1 :=
  ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩

theorem incline_lip (hw : 0 < w) (x h : ℝ) : 2*w*|incline w (x+h)-incline w x| ≤ |h| := by
  have tr (a b : ℝ) : |min a 1 - min b 1| ≤ |a-b| := by
    simp only [min_def,abs_le]
    grind [le_abs_self,neg_le_abs]
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 2*w)]
  refine (tr _ _).trans ((abs_max_sub_max_le_abs _ _ 0).trans ?_)
  rw [← sub_div,show x+h+w-(x+w) = h by ring,abs_div,abs_of_pos (by positivity : 0 < 2*w)]

theorem hinge_top (hw : 0 < w) (x d : ℝ) (hl : 0 ≤ d) (hu : d ≤ 1) :
    d*x+w*d*(1-d) ≤ hinge w x := by
  have p : 0 < 2*w := by positivity
  have grad : (x+w-2*w*incline w x)*(d-incline w x) ≤ 0 := by
    unfold incline
    rcases le_total ((x+w)/(2*w)) 0 with a|a
    · rw [max_eq_right a,min_eq_left zero_le_one,mul_zero,sub_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by simpa using (div_le_iff₀ p).mp a) hl
    rw [max_eq_left a]
    rcases le_total 1 ((x+w)/(2*w)) with b|b
    · rw [min_eq_right b,mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by simpa using (le_div_iff₀ p).mp b))
        (sub_nonpos.mpr hu)
    · rw [min_eq_left b,mul_div_cancel₀ _ p.ne',sub_self,zero_mul]
  unfold hinge
  nlinarith [mul_nonneg hw.le (sq_nonneg (d-incline w x))]

theorem hinge_bounds (hw : 0 < w) (x : ℝ) :
    max x 0 ≤ hinge w x ∧ hinge w x ≤ max x 0 + w := by
  constructor
  · exact max_le (by simpa using hinge_top hw x 1 zero_le_one le_rfl)
      (by simpa using hinge_top hw x 0 le_rfl zero_le_one)
  obtain ⟨lo,hi⟩ := incline_bounds w x
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (le_max_left x 0) lo).trans
      (mul_le_of_le_one_left (le_max_right ..) hi)
  · exact (mul_le_of_le_one_right (mul_nonneg hw.le lo) (sub_le_self 1 lo)).trans
      (mul_le_of_le_one_right hw.le hi)

theorem hinge_delta (hw : 0 < w) (x h : ℝ) :
    hinge w (x+h) - hinge w x ≤ incline w (x+h)*h := by
  obtain ⟨l,u⟩ := incline_bounds w (x+h)
  have H := hinge_top hw x _ l u
  conv_lhs => lhs; unfold hinge
  linarith

theorem hinge_near (hw : 0 < w) (x h : ℝ) (hh : h^2 ≤ 2*w) :
    hinge w (x+h) - hinge w x ≤ incline w x*h + 1 := by
  have q : (incline w (x+h)-incline w x)*h ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,← mul_le_mul_iff_right₀ (by positivity : 0 < 2*w),← mul_assoc,mul_one]
    exact (mul_le_mul_of_nonneg_right (incline_lip hw x h) (abs_nonneg _)).trans
      (by rwa [← sq,sq_abs])
  linarith [hinge_delta hw x h]

theorem hinge_mono (hw : 0 < w) : Monotone (hinge w) := by
  intro a b h
  have t := hinge_delta hw b (a-b)
  rw [add_sub_cancel] at t
  linarith [mul_nonpos_of_nonneg_of_nonpos (incline_bounds w a).1 (sub_nonpos.mpr h)]

end ElementaryRH
