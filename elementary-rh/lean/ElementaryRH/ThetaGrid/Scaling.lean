import ElementaryRH.ThetaGrid.Ratio
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

open Stirling
variable {r L m n k d : ℕ}

variable {a : ℝ}

def lengthAt (a : ℝ) (m : ℕ) := ⌊a * (oddSize m:ℝ)^2⌋₊
def mesh (a : ℝ) (m : ℕ) := (lengthAt a m:ℝ) / (oddSize m:ℝ)^2

theorem size_pos (m : ℕ) : 0 < (oddSize m:ℝ) := by unfold oddSize; positivity
theorem size_limit : Tendsto (fun m => (oddSize m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=id) (fun _ => by unfold oddSize; simp; omega) tendsto_id)

theorem length_limit (ha : 0 < a) : Tendsto (lengthAt a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp size_limit).const_mul_atTop ha)

theorem length_le (ha : 0 < a) (m : ℕ) : (lengthAt a m:ℝ) ≤ a*(oddSize m:ℝ)^2 :=
  Nat.floor_le (by positivity)

theorem mesh_limit (ha : 0 < a) : Tendsto (mesh a) atTop (𝓝 a) := by
  have t : Tendsto (fun m => (1:ℝ)/(oddSize m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp size_limit)
  have e := (tendsto_const_nhds (x:=a)).sub t
  rw [sub_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le e tendsto_const_nhds ?_ ?_
  · intro m
    have p := size_pos m
    rw [mesh, sub_le_iff_le_add]
    rw [← add_div,le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  · intro m
    have p := size_pos m
    exact (div_le_iff₀ (by positivity : 0 < (oddSize m:ℝ)^2)).mpr (length_le ha m)

theorem middle_eq (hr : 0 < r) (hl : 0 < L) :
    middle r L = stirlingSeq L ^ 2 / stirlingSeq (2*L) * √((L:ℝ) / (r:ℝ)^2) := by
  have p : 0 < (L:ℝ) := by exact_mod_cast hl
  have q : 0 < (r:ℝ) := by exact_mod_cast hr
  have c : 0 < (L.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos L
  have f : (↑(2*L).factorial : ℝ) = (L.centralBinom:ℝ)*L.factorial^2 := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,sq, ← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial L L).symm
  have d : √(2*((2:ℝ)*L)) = 2*√(L:ℝ) := by
    rw [← mul_assoc,show (2:ℝ)*2 = 2^2 by norm_num,sqrt_mul (by positivity),sqrt_sq (by norm_num)]
  have a : (↑L.factorial:ℝ) ≠ 0 := by positivity
  rw [middle,stirlingSeq,stirlingSeq,f,Nat.cast_mul,Nat.cast_ofNat,d,div_pow,mul_pow,
    sq_sqrt (by positivity),sqrt_div p.le,sqrt_sq q.le,← pow_mul,
    show ((2:ℝ)*L/exp 1)^(2*L) = 4^L*((L:ℝ)/exp 1)^(L*2) by
      rw [mul_div_assoc,mul_pow,pow_mul (2:ℝ),show (2:ℝ)^2=4 by norm_num,mul_comm L 2]]
  field_simp
  rw [sq_sqrt p.le]

theorem middle_limit (ha : 0 < a) : Tendsto (fun m => middle (oddSize m) (lengthAt a m))
    atTop (𝓝 (√π * √a)) := by
  have l := length_limit ha
  have s := tendsto_stirlingSeq_sqrt_pi.comp l
  have d := tendsto_stirlingSeq_sqrt_pi.comp (tendsto_atTop_mono (g:=fun m => 2*lengthAt a m) (fun _ => by omega) l)
  have h := ((s.pow 2).div d (sqrt_pos_of_pos pi_pos).ne').mul (mesh_limit ha).sqrt
  rw [sq, mul_div_cancel_right₀ _ (sqrt_pos_of_pos pi_pos).ne'] at h
  refine h.congr' ?_
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with m hm
  exact (middle_eq (Nat.succ_pos _) hm).symm

end ElementaryRH.Binomial
