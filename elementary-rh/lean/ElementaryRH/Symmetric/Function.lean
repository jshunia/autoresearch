import ElementaryRH.Symmetric.Tail

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def P (s : ℂ) := 1 + s*(s-1)*(I s + I (1-s))
def Pdot (s : ℂ) := (2*s-1)*(I s + I (1-s)) + s*(s-1)*(Idot s - Idot (1-s))

theorem P_reflect (s : ℂ) : P (1-s) = P s := by
  rw [P,sub_sub_cancel,P]
  ring

theorem P_one : P 1 = 1 := by simp [P]

theorem Pdot_small : (Pdot 1).re < 1/40 := by
  have h := heat_integral_small
  norm_num [Pdot] at h ⊢
  exact h

theorem P_cont : Continuous P := by
  have t : Continuous I := continuous_iff_continuousAt.mpr fun _ => heat_table.cont (Set.mem_univ _)
  unfold P
  fun_prop

theorem Pdot_cont : Continuous Pdot := by
  have t : Continuous I := continuous_iff_continuousAt.mpr fun _ => heat_table.cont (Set.mem_univ _)
  have u : Continuous Idot :=
    continuous_iff_continuousAt.mpr fun _ => heat_table.derive.cont (Set.mem_univ _)
  unfold Pdot
  fun_prop

theorem I_monotone {a b : ℝ} (hab : a ≤ b) : (I a).re ≤ (I b).re := by
  rw [I_real,I_real,Complex.ofReal_re,Complex.ofReal_re]
  apply setIntegral_mono_on (Lheat_int a) (Lheat_int b) measurableSet_Ioi
  intro x hx
  have p := zero_lt_one.trans (show 1 < x from hx)
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab
      (div_nonneg (log_nonneg (le_of_lt hx)) (by norm_num))))
    (div_nonneg (heat_pos p).le p.le)

theorem I_nn (a : ℝ) : 0 ≤ (I a).re := by
  rw [I_real,Complex.ofReal_re]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hx => Lheat_nonneg _ (zero_lt_one.trans hx)

theorem center_pos : 1/2 < (P (1/2)).re := by
  have l := I_nn 0
  have u := I_monotone (by norm_num : (1/2:ℝ) ≤ 1)
  have p := heat_integral_small
  simp only [Complex.add_re] at p
  norm_num [Complex.ofReal_div] at u l
  rw [P,show (1:ℂ)-1/2=1/2 by norm_num]
  norm_num
  linarith

theorem P_deriv {f : ℝ → ℂ} {k : ℂ} (t : ℝ) (hf : ∀ u, HasDerivAt f k u) :
    HasDerivAt (fun u => P (f u)) (Pdot (f t)*k) t := by
  have e := heat_table.deriv t hf (Set.mem_univ _)
  have d := heat_table.deriv t (fun u => (hf u).const_sub 1) (Set.mem_univ _)
  have h := (((hf t).mul ((hf t).sub_const 1)).mul (e.add d)).const_add 1
  unfold Pdot Idot I dot
  convert h using 1
  · rfl
  simp only [Pi.mul_apply,Pi.add_apply,dot]
  ring

theorem P_real_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => P u) (Pdot t) t := by
  simpa using P_deriv t deriv_real

theorem I_expanded (a r : ℝ) : Expanded I a r :=
  heat_table.expand (Set.subset_univ _)

theorem P_expanded (a r : ℝ) : Expanded P a r :=
  (Expanded.const 1).add ((Expanded.id.mul (Expanded.id.sub (Expanded.const 1))).mul
    ((I_expanded a r).add (I_expanded (1-a) r).reflect))

theorem Pdot_expanded (a r : ℝ) : Expanded Pdot a r := by
  have d (b : ℝ) : Expanded Idot b r := heat_table.derive.expand (Set.subset_univ _)
  exact ((((Expanded.const 2).mul Expanded.id).sub (Expanded.const 1)).mul
    ((I_expanded a r).add (I_expanded (1-a) r).reflect)).add
    ((Expanded.id.mul (Expanded.id.sub (Expanded.const 1))).mul ((d a).sub (d (1-a)).reflect))

end ElementaryRH.Moments
