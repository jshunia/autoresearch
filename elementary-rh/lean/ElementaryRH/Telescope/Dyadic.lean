import ElementaryRH.Telescope.Partial

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {y z r v C : ℝ}

theorem rate_pos (hy : 0 ≤ y) : 0 < rate y := by unfold rate; positivity

theorem rate_succ (hy : 4000 ≤ y) :
    rate (y+c) ≤ exp (-c/4) * rate y := by
  have p : 0 < 1+y := by linarith
  have e : 1+(y+c) ≤ (1+y) * exp (c/(1+y)) := by
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (c/(1+y))) p.le
    rw [mul_add,mul_div_cancel₀ _ p.ne'] at t
    linarith
  have h : 810 * (c/(1+y)) ≤ c/4 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    nlinarith [c_pos]
  rw [rate,rate]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [c_pos]) e 810) (exp_pos _).le).trans
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add,mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  norm_num
  linarith

theorem average_difference (hr : 0 < r) (y z : ℝ) :
    tentAverage r y z - tentAverage r (y+c) z = ∫ u in Ioc 0 z, Utent r (y+u) := by
  have i (x : ℝ) : IntegrableOn (fun u => Vtent r (x+u)) (Ioc 0 z) :=
    ((Vtent_cont hr).comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [tentAverage,tentAverage,← integral_sub (i y) (i (y+c))]
  congr 1
  funext u
  rw [Utent,add_right_comm y u c]

theorem pass_to_limit (f : ℝ → ℝ) (t : Tendsto f atTop (𝓝 0)) (hc : 0 ≤ C)
    (hy : 4000 ≤ y)
    (h : ∀ u, y ≤ u → |f u - f (u+c)| ≤ C*rate u) :
    |f y| ≤ C/(1-exp (-c/4)) * rate y := by
  have d : 0 < 1-exp (-c/4) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [c_pos]))
  let A := C/(1-exp (-c/4))
  have a : 0 ≤ A := div_nonneg hc d.le
  have eq : A*(1-exp (-c/4)) = C := div_mul_cancel₀ C d.ne'
  have aux (n : ℕ) : |f y| - A*rate y ≤ |f (y+n*c)| - A*rate (y+n*c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : y ≤ y+n*c := le_add_of_nonneg_right (mul_nonneg (by positivity) c_pos.le)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      apply ih.trans
      have p := (abs_sub_abs_le_abs_sub _ _).trans (h _ hn)
      have q := mul_le_mul_of_nonneg_left (rate_succ (hy.trans hn)) a
      rw [← eq] at p
      linarith only [p,q]
  have b (n : ℕ) : |f y| - A*rate y ≤ |f (y+n*c)| :=
    (aux n).trans (sub_le_self _ (mul_nonneg a (rate_pos
      (by have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) c_pos.le; linarith)).le))
  have m : Tendsto (fun n : ℕ => y+n*c) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const c_pos)
  have u : |f y| - A*rate y ≤ |(0:ℝ)| := ge_of_tendsto (t.comp m).abs (Eventually.of_forall b)
  rw [abs_zero] at u
  exact sub_nonpos.mp u

theorem tent_estimate (pnt : PrimeNumberTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 4000 ≤ y → ∀ r ∈ Icc (decay y) 1, ∀ z ∈ Icc 0 c,
      |tentAverage r y z| ≤ C * rate y := by
  obtain ⟨C,hc,h⟩ := equation29 pnt
  have d : 0 < 1-exp (-c/4) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [c_pos]))
  refine ⟨C/(1-exp (-c/4)),by positivity,fun y hy r hr z hz => ?_⟩
  have hp := (decay_pos y).trans_le hr.1
  apply pass_to_limit _ (tentAverage_limit pnt hp hz) hc.le hy
  intro u hu
  rw [average_difference hp]
  exact h _ (by linarith) _ ⟨(show decay u ≤ decay y from exp_le_exp.mpr (by linarith)).trans hr.1,
    hr.2⟩ _ hz

end ElementaryRH
