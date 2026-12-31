import ElementaryRH.Elementary.Deficit

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y t h d A T : ℝ} {k n : ℕ}

def balance (y : ℝ) := accum y - y - ratio y

theorem balance_bound (hy : 0 ≤ y) : |balance y| ≤ 12 := by
  rw [balance,abs_le]
  constructor <;> linarith [abs_le.mp (accum_bound hy),ratio_range y]

theorem step_estimate (x : ℝ) (hh : 0 ≤ h) :
    ratio (x+h) - exp (-h)*ratio x ≤ accum (x+h) - accum x ∧
    accum (x+h) - accum x ≤ exp h * ratio (x+h) - ratio x := by
  have he := exp_le_exp.mpr (le_add_of_nonneg_right (a:=x) hh)
  let J := Ioc ⌊exp x⌋₊ ⌊exp (x+h)⌋₊
  have e : accum (x+h) - accum x = ∑ k ∈ J, weight k := by
    rw [accum_sum,accum_sum,inds,inds,sub_eq_iff_eq_add,add_comm (∑ k ∈ J, weight k)]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono he)).symm
  have a : ψ (exp (x+h)) - ψ (exp x) = ∑ k ∈ J, Λ k := by
    rw [psi,psi,sub_eq_iff_eq_add,add_comm (∑ k ∈ J, Λ k)]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono he)).symm
  have l : ratio (x+h) - exp (-h)*ratio x = (ψ (exp (x+h)) - ψ (exp x)) / exp (x+h) := by
    rw [ratio,ratio,sub_div,exp_add,exp_neg]
    field_simp
  have u : exp h * ratio (x+h) - ratio x = (ψ (exp (x+h)) - ψ (exp x)) / exp x := by
    rw [ratio,ratio,sub_div,exp_add]
    field_simp
  rw [l,u,a,e,sum_div,sum_div]
  constructor
  · refine sum_le_sum fun k hk => ?_
    have hk' := (Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp hk).1
    exact div_le_div_of_nonneg_left vonMangoldt_nonneg ((exp_pos _).trans hk')
      ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Ioc.mp hk).2)
  · exact sum_le_sum fun k hk => div_le_div_of_nonneg_left vonMangoldt_nonneg
      (exp_pos _) ((Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp hk).1).le

def width (d : ℝ) := log (1+d/2)
def drop (d : ℝ) := d^2/6

theorem width_pos (hd : 0 < d) : 0 < width d := log_pos (by linarith)
theorem drop_pos (hd : 0 < d) : 0 < drop d := by unfold drop; positivity
theorem width_exp (hd : 0 < d) : exp (width d) = 1+d/2 := exp_log (by positivity)

theorem step_high (hd : 0 < d) (hu : d ≤ 1) (hx : d ≤ resid x) :
    drop d ≤ balance (x+width d) - balance x := by
  have hh := width_pos hd
  have he := (step_estimate x hh.le).1
  have hw : width d ≤ d/2 := by linarith [add_one_le_exp (width d),width_exp hd]
  have h : 1+d ≤ ratio x := by rw [resid] at hx; linarith
  have t : d/2 + drop d ≤ (1-exp (-width d)) * (1+d) := by
    rw [exp_neg,width_exp hd,drop]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg d)]
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)))
  unfold balance
  linarith only [hw,he,t,h₁]

theorem step_low (hd : 0 < d) (hx : resid (x+width d) ≤ -d) :
    drop d ≤ balance x - balance (x+width d) := by
  have hh := width_pos hd
  have he := (step_estimate x hh.le).2
  have hw : 1-exp (-width d) ≤ width d := by linarith [add_one_le_exp (-width d)]
  have h : ratio (x+width d) ≤ 1-d := by rw [resid] at hx; linarith
  have t : (exp (width d)-1) * (1-d) + drop d ≤ 1-exp (-width d) := by
    rw [exp_neg,width_exp hd,drop]
    field_simp
    nlinarith [pow_pos hd 3]
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (one_le_exp_iff.mpr hh.le))
  unfold balance
  linarith only [hw,he,t,h₁]

theorem step_small (hd : 0 < d) (hu : d ≤ 1)
    (hx : -d ≤ resid x) (hx' : resid (x+width d) ≤ d)
    (ht : t ∈ Set.Icc x (x+width d)) : |resid t| ≤ 2*d := by
  have hlo : ratio x ≤ exp (width d) * ratio t := by
    rw [ratio,ratio,← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (exp_pos _),
      mul_right_comm (exp _) _ (exp x), ← exp_add,add_comm (width d),mul_comm (ψ _)]
    exact mul_le_mul (exp_le_exp.mpr ht.2) (psi_mono (exp_le_exp.mpr ht.1))
      (psi_nonneg _) (exp_pos _).le
  have hhi : ratio t ≤ exp (width d)*ratio (x+width d) := by
    rw [ratio,ratio,exp_add,← div_div, mul_div_cancel₀ _ (exp_pos _).ne']
    exact div_le_div₀ (psi_nonneg _) (psi_mono (by rw [← exp_add]; exact exp_le_exp.mpr ht.2)) (exp_pos _) (exp_le_exp.mpr ht.1)
  rw [width_exp hd] at hlo hhi
  rw [resid] at hx hx'
  rw [resid,abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx' hd.le]

end ElementaryRH.Selberg
