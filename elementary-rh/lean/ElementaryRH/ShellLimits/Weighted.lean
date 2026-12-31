import ElementaryRH.ShellLimits.Powers

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

def kernel (x : ℝ) := √x / x^2
def limitK : ℝ := 2 - 2/√2
def shellPower (n : ℕ) := weighted n (2*n) - H n
def squarePrice : ℝ := 1 - 1/√2

theorem kernel_int (hx : 0 < x) (y : ℝ) : IntegrableOn kernel (Set.Icc x y) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuous_sqrt.continuousOn.div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero _ (hx.trans_le ht.1).ne')

theorem kernel_deriv (hx : 0 < x) : HasDerivAt (fun t => -2 / √t) (kernel x) x := by
  have p := sqrt_pos.mpr hx
  have h := (hasDerivAt_const x (-2:ℝ)).div (hasDerivAt_sqrt hx.ne') p.ne'
  convert h using 1
  rw [kernel,sq_sqrt hx.le]
  field_simp
  nlinarith [sq_sqrt hx.le]

theorem kernel_integral (hx : 0 < x) :
    √x * (∫ t in Set.Ioc x (2*x), kernel t) = limitK := by
  have h : x ≤ 2*x := by linarith
  have p := sqrt_pos.mpr hx
  have d : ∀ t ∈ Set.uIcc x (2*x), HasDerivAt (fun s => -2/√s) (kernel t) t := by
    rw [Set.uIcc_of_le h]
    exact fun t ht => kernel_deriv (hx.trans_le ht.1)
  rw [← intervalIntegral.integral_of_le h,intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (kernel_int hx _)),
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2),limitK]
  field_simp
  ring

theorem kernel_error (ht : 0 < t) (h : |extra t / √t - 1| ≤ ε) :
    |extra t/t^2 - kernel t| ≤ ε*kernel t := by
  have p := sqrt_pos.mpr ht
  have e : extra t/t^2 - kernel t = (extra t / √t - 1)*kernel t := by
    unfold kernel
    field_simp
  rw [e,abs_mul,abs_of_nonneg (by unfold kernel; positivity : 0 ≤ kernel t)]
  exact mul_le_mul_of_nonneg_right h (by unfold kernel; positivity)

theorem weighted_integral_limit :
    Tendsto (fun x : ℝ => √x * ∫ t in Set.Ioc x (2*x), extra t/t^2) atTop (𝓝 limitK) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have p := (Metric.tendsto_nhds.mp power_limit) (δ/3) (by positivity)
  obtain ⟨z,h⟩ := eventually_atTop.mp p
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop z] with x hx hzx
  have i : IntegrableOn kernel (Set.Ioc x (2*x)) := (kernel_int hx _).mono_set Set.Ioc_subset_Icc_self
  rw [Real.dist_eq,← kernel_integral hx,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg x),
    ← integral_sub (extra_int hx) i,← Real.norm_eq_abs]
  have e : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc x (2*x))), ‖extra t/t^2 - kernel t‖ ≤ δ/3 * kernel t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    have u := h t (hzx.trans ht.1.le)
    rw [Real.dist_eq] at u
    exact kernel_error (hx.trans ht.1) u.le
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (i.const_mul _) e) (sqrt_nonneg _)).trans_lt
  rw [integral_const_mul,mul_left_comm,kernel_integral hx,limitK]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  linarith

theorem shell_power_limit :
    Tendsto (fun n : ℕ => √(n:ℝ) * shellPower n) atTop (𝓝 squarePrice) := by
  have h : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have d := (((power_limit.comp h).const_mul (1/√2)).sub power_limit).add weighted_integral_limit
  rw [show 1/√2*1-1+limitK = squarePrice by unfold limitK squarePrice; ring] at d
  apply (d.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,shellPower,proper_eq hn,mul_add,mul_sub]
  congr 1
  have l := sqrt_pos.mpr p
  have e : (√(n:ℝ))^2 = n := sq_sqrt p.le
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring_nf
  simp [e]
  ring

end ElementaryRH.Comparison
