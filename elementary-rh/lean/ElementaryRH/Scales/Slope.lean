import ElementaryRH.Scales.Hinge

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

def breadth (K : ℝ) := 8*K^2

def level (K R q y : ℝ) := -y/2 + hinge (breadth K) ((y-R)/2) +
  if 0 < q then hinge (breadth K) (log q-y/2) else 0

def slope (K R q y : ℝ) := (1 - incline (breadth K) ((y-R)/2) +
  if 0 < q then incline (breadth K) (log q-y/2) else 0) / 2

variable {K R q y h : ℝ}

theorem breadth_pos (hk : 0 < K) : 0 < breadth K := by unfold breadth; positivity

theorem slope_bounds (K R q y : ℝ) : 0 ≤ slope K R q y ∧ slope K R q y ≤ 1 := by
  obtain ⟨hl,hu⟩ := incline_bounds (breadth K) ((y-R)/2)
  obtain ⟨hl',hu'⟩ := incline_bounds (breadth K) (log q-y/2)
  unfold slope
  split <;> constructor <;> linarith

theorem slope_half (K R y : ℝ) : slope K R 0 y ≤ 1/2 := by
  simp only [slope,lt_self_iff_false,ite_false]
  linarith [(incline_bounds (breadth K) ((y-R)/2)).1]

theorem level_near (hk : 0 < K) (R q y : ℝ) (hh : |h| ≤ 2*K) :
    slope K R q y * h + level K R q (y+h) ≤ level K R q y + 2 := by
  have hw := breadth_pos hk
  have s : h^2 ≤ (2*K)^2 := sq_le_sq.mpr (hh.trans (le_abs_self _))
  have a := hinge_near hw ((y-R)/2) (h/2) (by unfold breadth; nlinarith [sq_nonneg K])
  have b := hinge_near hw (log q-y/2) (-h/2) (by unfold breadth; nlinarith [sq_nonneg K])
  rw [show (y-R)/2+h/2 = (y+h-R)/2 by ring] at a
  rw [show log q-y/2+ -h/2 = log q-(y+h)/2 by ring] at b
  unfold slope level
  split <;> linarith

theorem slope_change (hk : 0 < K) (R q y h : ℝ) :
    3*|(slope K R q y - slope K R q (y+h))*K| *K ≤ |h|/8 := by
  have hw := breadth_pos hk
  have a := incline_lip hw ((y-R)/2) (h/2)
  have b := incline_lip hw (log q-y/2) (-h/2)
  rw [show (y-R)/2+h/2 = (y+h-R)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  rw [show log q-y/2+ -h/2 = log q-(y+h)/2 by ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  rw [← abs_of_pos (show 0 < 2*breadth K by positivity),← abs_mul,abs_le] at a b
  rw [abs_mul,abs_of_pos hk,show 3 * (|slope K R q y - slope K R q (y+h)| * K) * K =
    |3*K^2*(slope K R q y - slope K R q (y+h))| by rw [abs_mul,abs_of_pos (by positivity : 0 < 3*K^2)]; ring]
  unfold slope
  unfold breadth at a b ⊢
  split <;> rw [abs_le] <;> constructor <;> linarith [abs_nonneg h]

theorem slope_near (hk : 0 < K) (R q y : ℝ) (hh : |h| ≤ 2*K) :
    3*|(slope K R q y - slope K R q (y+h))*K| ≤ 1 := by
  apply (mul_le_mul_iff_left₀ hk).mp
  linarith [slope_change hk R q y h]

theorem slope_global (hk : 1 ≤ K) (R q y h : ℝ) :
    3*|(slope K R q y - slope K R q (y+h))*K| ≤ |h|/8 := by
  exact (le_mul_of_one_le_right (by positivity) hk).trans
    (slope_change (zero_lt_one.trans_le hk) R q y h)

theorem level_backward (hk : 0 < K) (R y : ℝ) (hh : 0 ≤ h) :
    level K R 0 (y-h) ≤ h/2 + level K R 0 y := by
  simp only [level,lt_self_iff_false,ite_false,add_zero]
  linarith [hinge_mono (breadth_pos hk) (show (y-h-R)/2 ≤ (y-R)/2 by linarith)]

end ElementaryRH
