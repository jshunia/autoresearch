import ElementaryRH.PrimeError.Estimates

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

def extra (x : ℝ) := ψ x - θ x

def proper (n : ℕ) := if ¬n.Prime then Λ n else 0

theorem extra_sum (x : ℝ) : extra x = ∑ n ∈ Icc 0 ⌊x⌋₊, proper n := by
  rw [extra,psi_sub_theta_eq_sum_not_prime,sum_filter,Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons]
  simp [proper]

theorem ratio_psi : Tendsto (fun x : ℝ => ψ x/x) atTop (𝓝 1) :=
  (isEquivalent_iff_tendsto_one (v := fun x : ℝ => x)
    ((eventually_gt_atTop 0).mono fun _ hx => hx.ne')).mp prime_number_theorem

theorem small_power (ha : a < 1/2) :
    Tendsto (fun x : ℝ => ψ (x ^ a) / √x) atTop (𝓝 0) := by
  have l : Tendsto (fun x : ℝ => 6*x^a/√x) atTop (𝓝 0) := by
    have e := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul 6
    rw [mul_zero] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [neg_sub,rpow_sub hx,sqrt_eq_rpow,mul_div_assoc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun x => div_nonneg (psi_nonneg _) (sqrt_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact div_le_div_of_nonneg_right (Selberg.psi_six (by positivity)) (sqrt_nonneg _)

theorem power_limit : Tendsto (fun x : ℝ => extra x / √x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => ψ (√x)/√x) atTop (𝓝 1) := ratio_psi.comp tendsto_sqrt_atTop
  have g := (h.add (small_power (by norm_num : (3:ℝ)⁻¹<1/2))).add
    (small_power (by norm_num : (5:ℝ)⁻¹<1/2))
  rw [add_zero,add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h g ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have e := psi_sub_theta_ge_psi_add_psi_add_psi hx.le
    rw [sqrt_eq_rpow,one_div,extra]
    linarith [psi_nonneg (x^(3:ℝ)⁻¹),psi_nonneg (x^(7:ℝ)⁻¹)]
  · filter_upwards with x
    rw [← add_div,← add_div,sqrt_eq_rpow,one_div]
    exact div_le_div_of_nonneg_right (psi_sub_theta_le_psi_add_psi_add_psi _) (by rw [← one_div,← sqrt_eq_rpow]; positivity)

theorem inv_int (hx : 0 < x) : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y) := by
  apply ContinuousOn.integrableOn_Icc
  rw [show deriv (fun t : ℝ => t⁻¹) = fun t : ℝ => -(t^2)⁻¹ from funext fun _ => deriv_inv]
  apply ContinuousOn.neg
  exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ne_of_gt (hx.trans_le ht.1)))

theorem extra_int (hx : 0 < x) :
    IntegrableOn (fun t => extra t / t^2) (Set.Ioc x y) := by
  refine ((integrableOn_mul_sum_Icc proper (m:=0) hx.le (inv_int (y:=y) hx)).neg.mono_set
    Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro t _
  dsimp
  rw [extra_sum,deriv_inv]
  ring

theorem proper_abel (hx : 0 < x) (hy : x ≤ y) :
    (∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (k:ℝ)⁻¹ * proper k) =
      extra y / y - extra x / x + ∫ t in Set.Ioc x y, extra t/t^2 := by
  have d : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ (fun t => t⁻¹) t :=
    fun t ht => differentiableAt_inv (hx.trans_le ht.1).ne'
  rw [sum_mul_eq_sub_sub_integral_mul proper hx.le hy d (inv_int hx),← extra_sum,← extra_sum,
    sub_eq_add_neg,← integral_neg]
  have e (t : ℝ) : -(deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, proper k) = extra t/t^2 := by
    rw [deriv_inv,← extra_sum]; ring
  simp_rw [e]
  ring

theorem proper_eq (hn : 0 < n) :
    weighted n (2*n) - H n =
      extra (2*n)/(2*n) - extra n/n + ∫ t in Set.Ioc (n:ℝ) (2*n), extra t/t^2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [weighted_shell,add_sub_cancel_left,sum_filter,← proper_abel p (by linarith : (n:ℝ) ≤ 2*n),
    Nat.floor_natCast,show (2:ℝ)*n = ↑(2*n : ℕ) by norm_cast,Nat.floor_natCast]
  refine sum_congr rfl fun r _ => ?_
  unfold weight proper
  split <;> ring

end ElementaryRH.Comparison
