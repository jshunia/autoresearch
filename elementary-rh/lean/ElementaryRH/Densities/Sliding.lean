import ElementaryRH.Mixture.GridMixture

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

namespace ElementaryRH

structure Density (R A : ℝ) (w : ℝ → ℝ) : Prop where
  radius : 0 ≤ R
  height : 0 ≤ A
  int : Integrable w
  mass : (∫ u, w u) = 1
  val : ∀ u, 0 ≤ w u ∧ w u ≤ A
  off : ∀ u, R < |u| → w u = 0

def slide (w : ℝ → ℝ) (v : ℝ) := ∫ u in Ico (v-c) v, w u

variable {R A : ℝ} {w : ℝ → ℝ}

theorem slide_interval (w : ℝ → ℝ) (v : ℝ) :
    slide w v = ∫ u in v-c..v, w u := by
  rw [slide,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith [c_pos])]

theorem slide_vanishes (g : Density R A w) (v : ℝ) (h : R+c < |v|) :
    slide w v = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => g.off u ?_
  rcases lt_abs.mp h with l|l
  · exact lt_of_lt_of_le (by linarith [hu.1] : R < u) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith [hu.2,c_pos] : R < -u) (neg_le_abs _)

theorem slide_lip (g : Density R A w) (u v : ℝ) : |slide w u - slide w v| ≤ 2*A*|u-v| := by
  have b (x y : ℝ) : |∫ t in x..y, w t| ≤ A * |y-x| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
      (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (g.val t).1).trans_le (g.val t).2)
  rw [slide_interval, slide_interval, intervalIntegral.integral_interval_sub_interval_comm
    g.int.intervalIntegrable g.int.intervalIntegrable g.int.intervalIntegrable]
  refine (abs_sub _ _).trans ((add_le_add (b _ _) (b _ _)).trans_eq ?_)
  rw [sub_sub_sub_cancel_right,abs_sub_comm v u]
  ring

theorem shift_partition (g : Density R A w) (t : ℕ) (ht : R+c+c ≤ t*c)
    (v : ℝ) (hv : v ∈ Icc 0 c) : ∑ a : Fin (2*t), slide w (v + (shift a:ℝ)*c) = 1 := by
  let z (k : ℕ) := v + ((k:ℝ) - t)*c - c
  have h (a : Fin (2*t)) :
      slide w (v + (shift a:ℝ)*c) = ∫ u in z a.val..z (a.val+1), w u := by
    have l : z a.val = v + (shift a:ℝ)*c - c := by simp [z,shift]
    have u : z (a.val+1) = v + (shift a:ℝ)*c := by simp [z,shift]; ring
    rw [slide_interval, l,u]
  have zl : z 0 < -R := by simp only [z,Nat.cast_zero]; linarith [hv.2,c_pos]
  have zr : R < z (2*t) := by unfold z; push_cast; linarith [hv.1,c_pos]
  have hz : z 0 ≤ z (2*t) := by linarith [g.radius]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ u in z k..z (k+1), w u),
    intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => g.int.intervalIntegrable),
    intervalIntegral.integral_of_le hz, ← g.mass]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  apply g.off
  by_contra! he
  exact hx ⟨zl.trans_le (abs_le.mp he).1, (abs_le.mp he).2.trans zr.le⟩

theorem slide_grid (g : Density R A w) : GridWeight (R+c) (2*A) (slide w) where
  radius := add_nonneg g.radius c_pos.le
  lip_nonneg := mul_nonneg (by norm_num) g.height
  bounded v := ⟨setIntegral_nonneg measurableSet_Ico fun x _ => (g.val x).1,
    (setIntegral_le_integral g.int (Eventually.of_forall fun u => (g.val u).1)).trans_eq g.mass⟩
  vanishes := slide_vanishes g
  lip := slide_lip g
  partition := shift_partition g

theorem decay_tendsto : Tendsto decay atTop (𝓝 0) := by
  have h := (tendsto_id (α:=ℝ) (x:=atTop)).atTop_div_const (by norm_num : (0:ℝ) < 2)
  unfold decay
  simp only [neg_div]
  exact tendsto_exp_neg_atTop_nhds_zero.comp h

end ElementaryRH
