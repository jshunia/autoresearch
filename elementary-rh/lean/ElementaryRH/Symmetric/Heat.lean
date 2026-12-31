import ElementaryRH.Symmetric.Gamma

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def heatRay (x : ℝ) := heat x / x
def I := moment (volume.restrict (Set.Ioi 1)) heatRay halfLog
def Idot := dot (volume.restrict (Set.Ioi 1)) heatRay halfLog
def Lheat (a x : ℝ) := heatRay x * exp (a * halfLog x)

theorem heat_meas : Measurable heat := by
  unfold heat
  exact Measurable.tsum fun _ => by fun_prop

theorem heatRay_meas : Measurable heatRay := heat_meas.div measurable_id

theorem piexp : exp (-π) ≤ 0.0433 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.1415) 12
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [exp_le_exp.mpr pi_gt_d4.le]

theorem heat_geo (hx : 1 ≤ x) :
    heat x ≤ exp (-π*x) * (1 - exp (-π)^3)⁻¹ := by
  have e : exp (-π)^3 < 1 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le piexp 3) (by norm_num)
  have p := zero_lt_one.trans_le hx
  rw [← tsum_geometric_of_lt_one (by positivity) e,← tsum_mul_left]
  refine (heat_summable p).tsum_le_tsum (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) e).mul_left _)
  rw [← pow_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have a : (1:ℝ)+3*n ≤ (n+1:ℝ)^2 := by
    have g : n ≤ n^2 := Nat.le_self_pow (by decide) _
    have g' : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast g
    nlinarith
  have t := mul_le_mul_of_nonneg_left a p.le
  have u := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [mul_le_mul_of_nonneg_left (show x+3*n ≤ x*(n+1:ℝ)^2 by linarith) pi_pos.le]

theorem heat_bound (hx : 1 ≤ x) : heat x ≤ 1.001 * exp (-(π*x)) := by
  have t := pow_le_pow_left₀ (exp_pos _).le piexp 3
  have h : (1-exp (-π)^3)⁻¹ ≤ 1.001 := by
    rw [inv_le_iff_one_le_mul₀ (by norm_num at t ⊢; linarith)]
    linarith
  rw [← neg_mul,mul_comm]
  exact (heat_geo hx).trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)

theorem heat_table : Table (volume.restrict (Set.Ioi 1)) heatRay halfLog Set.univ := by
  refine ⟨heatRay_meas,halfLog_meas,isOpen_univ,fun a _ => ?_⟩
  have h := (ray_table pi_pos).int (max a 1) (show 0 < max a 1 from lt_of_lt_of_le zero_lt_one (le_max_right ..))
  have h' : IntegrableOn (fun x => ray π x * exp (max a 1 * halfLog x)) (Set.Ioi 1) :=
    IntegrableOn.mono_set h (Set.Ioi_subset_Ioi zero_le_one)
  have := heatRay_meas
  have := halfLog_meas
  refine (h'.const_mul 1.001).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have p := zero_lt_one.trans (show 1 < x from hx)
  have l := heat_pos p
  have q : 0 ≤ halfLog x := div_nonneg (log_nonneg (show 1 ≤ x from le_of_lt hx)) (by norm_num)
  rw [Real.norm_of_nonneg (show 0 ≤ heatRay x * exp (a*halfLog x) by unfold heatRay; positivity),
    ← mul_assoc,heatRay,ray,← mul_div_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right (heat_bound (le_of_lt hx)) p.le)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) q)) (exp_pos _).le (by positivity)

theorem Lheat_int (a : ℝ) : IntegrableOn (Lheat a) (Set.Ioi 1) :=
  heat_table.int a (Set.mem_univ _)

theorem I_real (a : ℝ) : I a = ↑(∫ x in Set.Ioi 1, Lheat a x) := moment_real ..

theorem I_flip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ x in Set.Ioo (0:ℝ) 1, g x) =
      ∫ x in Set.Ioi (1:ℝ), ((x^2)⁻¹:ℝ) • g x⁻¹ := by
  have e : (fun x : ℝ => x⁻¹) '' Set.Ioi 1 = Set.Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t,(ht : 1 < t),rfl⟩
      exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ ht⟩
    · intro hx
      exact ⟨x⁻¹,(one_lt_inv₀ hx.1).mpr hx.2,inv_inv _⟩
  rw [← e,integral_image_eq_integral_abs_deriv_smul (f':=fun x => -(x^2)⁻¹)
    measurableSet_Ioi (fun x hx => (hasDerivAt_inv (show x ≠ 0 from (zero_lt_one.trans hx).ne')).hasDerivWithinAt)
      inv_injective.injOn]
  simp only [abs_neg,abs_inv,abs_pow,sq_abs]

end ElementaryRH.Moments
