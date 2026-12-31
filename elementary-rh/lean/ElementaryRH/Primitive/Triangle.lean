import ElementaryRH.Primitive.Accum

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

def primitive (f : ℝ → ℝ) (v : ℝ) := ∫ u in (0:ℝ)..v, f u * exp (2*u)
def smooth (v : ℝ) := exp (-2*v) * primitive H v
def triangle (t x y : ℝ) :=
  if x ≤ y then H x * exp (2*x) * exp (-(t+2)*y) else 0

theorem H_local (a b : ℝ) : IntervalIntegrable H volume a b :=
  logAccum_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable _ _)

theorem primitive_int (a b : ℝ) : IntervalIntegrable (fun x => H x * exp (2*x)) volume a b :=
  (H_local a b).mul_continuousOn (by fun_prop)

theorem smooth_cont : Continuous smooth :=
  (show Continuous (fun x : ℝ => exp (-2*x)) by fun_prop).mul
    (intervalIntegral.continuous_primitive primitive_int 0)

theorem triangle_high (t x : ℝ) : triangle t x =
    (Set.Ici x).indicator (fun y => H x * exp (2*x) * exp (-(t+2)*y)) := by
  ext y
  simp [Set.indicator,triangle]

theorem triangle_low (t y : ℝ) : (fun x => triangle t x y) =
    (Set.Iic y).indicator (fun x => H x * exp (2*x) * exp (-(t+2)*y)) := by
  ext x
  simp [Set.indicator,triangle]

theorem triangle_left (t : ℝ) (hy : 0 ≤ y) :
    (∫ x in Set.Ici 0, triangle t x y) = smooth y * exp (-t*y) := by
  rw [triangle_low,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm,Set.Ici_inter_Iic,integral_Icc_eq_integral_Ioc,integral_mul_const,smooth,
    primitive,intervalIntegral.integral_of_le hy,mul_comm (exp (-2*y)),mul_assoc,← exp_add,
    show -2*y + -t*y = -(t+2)*y by ring]

theorem triangle_right (ht : 0 < t) (hx : 0 ≤ x) :
    (∫ y in Set.Ici 0, triangle t x y) = H x * exp (-t*x) / (t+2) := by
  have p : -(t+2)<0 := by linarith
  rw [triangle_high,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr hx),
    integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi p,
    neg_div_neg_eq,← mul_div_assoc,mul_assoc,← exp_add,show 2*x + -(t+2)*x = -t*x by ring]

theorem triangle_norm (ht : 0 < t) (hx : 0 ≤ x) :
    (∫ y in Set.Ici 0, ‖triangle t x y‖) = |H x * exp (-t*x)| / (t+2) := by
  have p : -(t+2)<0 := by linarith
  have e : (fun y => ‖triangle t x y‖) =
      (Set.Ici x).indicator (fun y => |H x| * exp (2*x) * exp (-(t+2)*y)) := by
    ext y
    by_cases h : x ≤ y <;> simp [triangle,Set.indicator,h,Real.norm_eq_abs]
  rw [e,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr hx),
    integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi p,
    neg_div_neg_eq,← mul_div_assoc,mul_assoc,← exp_add,show 2*x + -(t+2)*x = -t*x by ring,
    abs_mul,abs_of_pos (exp_pos _)]

theorem triangle_int (ht : 0 < t) :
    Integrable (Function.uncurry (triangle t))
      ((volume.restrict (Set.Ici 0)).prod (volume.restrict (Set.Ici 0))) := by
  have hm : Measurable (Function.uncurry (triangle t)) := by
    have := H_meas
    unfold Function.uncurry triangle
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) (by fun_prop) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    change Integrable (triangle t x) _
    rw [triangle_high,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
      Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr hx)]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (show -(t+2)<0 by linarith) _)).const_mul _
  · apply ((H_valid _ ht).int.abs.div_const (t+2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact (triangle_norm ht hx).symm

theorem smooth_lap (ht : 0 < t) :
    Transform t smooth ((Moments.psiMoment (t+1) - 1/t)/(t*(t+2))) := by
  have i := triangle_int ht
  constructor
  · exact i.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ici).mpr
      (Eventually.of_forall fun _ hy => triangle_left t hy))
  · rw [lap,setIntegral_congr_fun measurableSet_Ici (fun y hy => (triangle_left t hy).symm),
      ← integral_integral_swap i,
      setIntegral_congr_fun measurableSet_Ici (fun x hx => triangle_right ht hx),
      integral_div,← div_div]
    exact congrArg (· / (t+2)) (lap_H ht).eq

end ElementaryRH.Laplace
