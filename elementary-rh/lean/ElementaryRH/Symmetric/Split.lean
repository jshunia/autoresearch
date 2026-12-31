import ElementaryRH.Symmetric.RealAxis

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def tailTerm (a x : ℝ) := exp (a*halfLog x) / x

theorem tail_eq (a : ℝ) (hx : 0 < x) : tailTerm a x = x ^ (a/2-1) := by
  rw [tailTerm,real_power hx,rpow_sub hx,rpow_one]

theorem tail_int (ha : a < 0) : IntegrableOn (tailTerm a) (Set.Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : a/2-1 < -1) zero_lt_one).congr_fun
    (fun x hx => (tail_eq a (zero_lt_one.trans (show 1 < x from hx))).symm) measurableSet_Ioi

theorem tail_integral (ha : a < 0) : (∫ x in Set.Ioi 1, tailTerm a x) = -2/a := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun x hx => tail_eq a (zero_lt_one.trans (show 1 < x from hx))),
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow,sub_add_cancel]
  ring

theorem Lheat_flip (hx : 0 < x) (a : ℝ) :
    (x^2)⁻¹ * Lheat a x⁻¹ =
      Lheat (1-a) x + (1/2)*(tailTerm (1-a) x - tailTerm (-a) x) := by
  have h : heat x⁻¹ = √x * heat x + (√x-1)/2 := by
    have q := binomial_theta hx
    rw [one_div] at q
    linarith
  have e : exp ((1-a)*halfLog x) = √x * exp (-a*halfLog x) := by
    rw [sub_eq_add_neg,add_mul,exp_add,real_power hx 1,← sqrt_eq_rpow]
  have u : a*halfLog x⁻¹ = -a*halfLog x := by rw [halfLog,log_inv,halfLog]; ring
  rw [Lheat,Lheat,tailTerm,tailTerm,u,e,heatRay,heatRay,h]
  field_simp

theorem split_heat (ha : 1 < a) :
    (∫ x in Set.Ioi 0, Lheat a x) = (∫ x in Set.Ioi 1, Lheat (1-a) x) +
      (1/(a-1)-1/a) + ∫ x in Set.Ioi 1, Lheat a x := by
  have p := full_integrable ha
  have e : IntegrableOn (Lheat a) (Set.Ioc 0 1) := p.mono_set Set.Ioc_subset_Ioi_self
  have t : IntegrableOn (fun x => tailTerm (1-a) x - tailTerm (-a) x) (Set.Ioi 1) :=
    (tail_int (by linarith)).sub (tail_int (by linarith))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi e (Lheat_int _),
    integral_Ioc_eq_integral_Ioo,I_flip]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun x hx => Lheat_flip (zero_lt_one.trans (show 1 < x from hx)) a),
    integral_add (Lheat_int _) (t.const_mul _),integral_const_mul,
    integral_sub (tail_int (by linarith : 1-a < 0)) (tail_int (by linarith : -a < 0)),tail_integral,tail_integral]
  · rw [show 1/(a-1) = -(1/(1-a)) by rw [← div_neg,neg_sub]]
    ring
  all_goals linarith

theorem real_product (ha : 1 < a) :
    P a = (a:ℂ)*((a:ℂ)-1)*J a*↑(numberSum a) := by
  have p := zero_lt_one.trans ha
  have j : J a = ↑((1/π)^(a/2)*Gamma (a/2)) := by
    rw [J,moment_real,ray_integral p pi_pos]
  rw [P,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,I_real,I_real,j]
  norm_cast
  have h := split_heat ha
  rw [full_integral ha] at h
  have e : a * (a-1)*(1/(a-1)-1/a) = 1 := by
    have := sub_pos.mpr ha
    field_simp
    ring
  linear_combination -e - a * (a-1) * h

end ElementaryRH.Moments
