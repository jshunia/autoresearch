import ElementaryRH.Waves.Shift

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

def coeffK (j : ℕ) := 1/(kTerm j*(kTerm j-2))
def transient (j : ℕ) (x : ℝ) := coeffK j * (exp (-2*x) - exp (-(kTerm j)*x))
def correction (l : ℕ) (x : ℝ) :=
  base/2 * (1-exp (-2*x)) + ∑ j ∈ range l, transient j x

theorem k_gt (j : ℕ) : 2 < kTerm j := by unfold kTerm; linarith
theorem coeffK_pos (j : ℕ) : 0 < coeffK j := by
  have h := k_gt j
  have p : 0 < kTerm j := by linarith
  have q : 0 < kTerm j - 2 := by linarith
  unfold coeffK
  positivity

theorem transient_lap (ht : 0 < t) (j : ℕ) :
    Transform t (transient j) (changeTerm t j / (t*(t+2))) := by
  have h := k_gt j
  have p : 0 < kTerm j := by linarith
  have q : 0 < kTerm j - 2 := by linarith
  have e := ((transform_exp (show 0 < t+2 by linarith)).sub
    (transform_exp (show 0 < t+kTerm j by positivity))).scale (coeffK j)
  convert e using 1
  · rfl
  unfold coeffK changeTerm
  field_simp
  ring

theorem correction_lap (ht : 0 < t) (l : ℕ) :
    Transform t (correction l) ((base + ∑ j ∈ range l, changeTerm t j)/(t*(t+2))) := by
  have a : Transform t (fun x => base/2*(1-exp (-2*x))) (base/(t*(t+2))) := by
    convert ((transform_const ht 1).sub
      (transform_exp (show 0 < t+2 by linarith))).scale (base/2) using 1
    field_simp
    ring
  rw [add_div,Finset.sum_div]
  exact a.add (Transform.sum _ (fun j _ => transient_lap ht j))

theorem transient_bound (j : ℕ) (hx : 0 ≤ x) :
    |transient j x| ≤ coeffK j * exp (-2*x) := by
  have e : exp (-(kTerm j)*x) ≤ exp (-2*x) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [k_gt j]) hx)
  rw [transient,abs_mul,abs_of_pos (coeffK_pos _),abs_of_nonneg (sub_nonneg.mpr e)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (coeffK_pos _).le

theorem coeffK_sum (l : ℕ) : ∑ j ∈ range l, coeffK j ≤ 1/2 := by
  let f (j : ℕ) := 1/(2*(2*(j:ℝ)+1))
  have e (j : ℕ) : coeffK j = f j - f (j+1) := by
    unfold coeffK kTerm f
    push_cast
    rw [show (2*(j:ℝ)+3-2)=2*j+1 by ring,show 2*((j:ℝ)+1)+1=2*j+3 by ring]
    field_simp
    ring
  simp_rw [e,sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ f l by unfold f; positivity)).trans_eq (by simp [f])

theorem correction_bound (l : ℕ) (hx : 0 ≤ x) :
    |correction l x - base/2| ≤ (|base|+1)*exp (-2*x) := by
  have b : |∑ j ∈ range l, transient j x| ≤ 1/2*exp (-2*x) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun j _ => transient_bound j hx).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (coeffK_sum l) (exp_pos _).le
  rw [correction,add_sub_right_comm,show base/2 * (1-exp (-2*x))-base/2 =
    -(base/2*exp (-2*x)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_div,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_nonneg (abs_nonneg base) (exp_pos (-2*x)).le,exp_pos (-2*x)]

end ElementaryRH.Laplace
