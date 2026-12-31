import ElementaryRH.Elementary.Small

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y t h d A T : ℝ} {k n : ℕ}

def reserve (h : ℝ) := (1-exp (-h))/2
def deficitSum (A y x : ℝ) := ∑ n ∈ inds (exp x), mass n * gap A (y-log n)

theorem reserve_pos (hh : 0 < h) : 0 < reserve h :=
  div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))) (by norm_num)

theorem mass_lower (hx : 0 ≤ x) (hh : 0 < h) (hy : y/2 ≤ x+h) (hb : 676 ≤ reserve h*y) :
    reserve h*y ≤
      ∑ n ∈ Ioc ⌊exp x⌋₊ ⌊exp (x+h)⌋₊, mass n := by
  have hi := selberg_symmetry (one_le_exp_iff.mpr (show 0 ≤ x+h by linarith))
  have lo := selberg_symmetry (one_le_exp_iff.mpr hx)
  rw [log_exp] at hi lo
  have hi' : 2*(x+h)-338 ≤ total symmLambda (exp (x+h)) / exp (x+h) :=
    (le_div_iff₀ (exp_pos _)).mpr (by linarith [abs_le.mp hi])
  have lo' : total symmLambda (exp x) / exp (x+h) ≤ (2*x+338)*exp (-h) := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    rw [mul_assoc,← exp_add,show -h+(x+h)=x by ring]
    linarith [abs_le.mp lo]
  have p : 0 < 1-exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have s : reserve h*y ≤
      (total symmLambda (exp (x+h)) - total symmLambda (exp x)) / exp (x+h) := by
    rw [sub_div]
    unfold reserve at hb ⊢
    linarith [mul_le_mul_of_nonneg_right hy p.le,mul_pos hh (exp_pos (-h))]
  have e : total symmLambda (exp (x+h)) - total symmLambda (exp x) =
      ∑ n ∈ Ioc ⌊exp x⌋₊ ⌊exp (x+h)⌋₊, symmLambda n := by
    rw [total,total,inds,inds,sub_eq_iff_eq_add]
    exact (sum_Ioc_consecutive symmLambda (Nat.zero_le _)
      (Nat.floor_mono (exp_le_exp.mpr (le_add_of_nonneg_right hh.le)))).symm.trans (add_comm ..)
  rw [e,sum_div] at s
  refine s.trans (sum_le_sum fun n hn => ?_)
  have pn := (exp_pos _).trans ((Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp hn).1)
  exact div_le_div_of_nonneg_left (symmLambda_nonneg _) pn
    ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Ioc.mp hn).2)

theorem deficitSum_mono (A y : ℝ) : Monotone (deficitSum A y) := by
  intro u v h
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg (mass_nonneg _) (gap_nn ..))
  exact fun _ hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
    (mem_Ioc.mp hn).2.trans (Nat.floor_mono (exp_le_exp.mpr h))⟩

theorem deficitSum_nn (A y x : ℝ) : 0 ≤ deficitSum A y x :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nonneg _) (gap_nn ..)

theorem deficit_block (ha : 3*d ≤ A) (hd : 0 < d) (hh : 0 < h)
    (hy : 0 ≤ y) (hb : 676 ≤ reserve h*y)
    {u : ℝ} (hu : u+h ≤ y/2) (hg : ∀ t ∈ Set.Icc u (u+h), |resid t| ≤ 2*d) :
    d * (reserve h*y) ≤ deficitSum A y (y-u) - deficitSum A y (y-(u+h)) := by
  let x := y-(u+h)
  have hx : 0 ≤ x := by unfold x; linarith
  have hi := mass_lower hx hh (show y/2 ≤ x+h by unfold x; linarith) hb
  have e : deficitSum A y (y-u) - deficitSum A y (y-(u+h)) =
      ∑ n ∈ Ioc ⌊exp x⌋₊ ⌊exp (x+h)⌋₊, mass n * gap A (y-log n) := by
    rw [show y-u=x+h by unfold x; ring,deficitSum,deficitSum,inds,inds,sub_eq_iff_eq_add]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _)
      (Nat.floor_mono (exp_le_exp.mpr (le_add_of_nonneg_right hh.le)))).symm.trans (add_comm ..)
  rw [e]
  refine (mul_le_mul_of_nonneg_left hi hd.le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨l,b⟩ := mem_Ioc.mp hn
  have hnx := (Nat.floor_lt (exp_pos _).le).mp l
  have hp := (exp_pos _).trans hnx
  have h1 := (lt_log_iff_exp_lt hp).mpr hnx
  have h2 := (log_le_iff_le_exp hp).mpr ((Nat.le_floor_iff (exp_pos _).le).mp b)
  have he := hg (y-log n) (by unfold x at h1 h2; constructor <;> linarith)
  rw [mul_comm d]
  exact mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) (mass_nonneg _)

end ElementaryRH.Selberg
