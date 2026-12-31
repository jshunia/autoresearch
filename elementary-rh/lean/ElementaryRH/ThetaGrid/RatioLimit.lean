import ElementaryRH.ThetaGrid.Scaling

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

variable {r L m n k d : ℕ}

variable {a : ℝ}

theorem summable_bell (ha : 0 < a) : Summable (fun j : ℕ => exp (-a*(j+1:ℝ)^2)) := by
  have p : ‖exp (-a)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
    linarith
  apply (summable_geometric_of_norm_lt_one p).of_nonneg_of_le
  · exact fun _ => (exp_pos _).le
  intro n
  rw [← exp_nat_mul,exp_le_exp]
  simpa only [mul_comm (n:ℝ)] using
    mul_le_mul_of_nonpos_left (by nlinarith [Nat.cast_nonneg (α:=ℝ) n] : (n:ℝ) ≤ (n+1:ℝ)^2)
      (neg_nonpos.mpr ha.le)

theorem ratio_bound (ha : 0 < a) (m j : ℕ) :
    ‖ratio (lengthAt a m) (oddSize m*(j+1))‖ ≤ exp (-(1/(2*a))*(j+1:ℝ)^2) := by
  rw [Real.norm_of_nonneg (ratio_nn ..)]
  by_cases h : oddSize m*(j+1) ≤ lengthAt a m
  · have u : (↑(oddSize m*(j+1)):ℝ) ≤ lengthAt a m := by exact_mod_cast h
    have e := ratio_upper h (b:=2*a*(oddSize m:ℝ)^2) (by linarith [length_le ha m])
    have p := size_pos m
    refine e.trans_eq ?_
    push_cast
    congr 1
    field_simp
  · rw [ratio_off (lt_of_not_ge h)]
    exact (exp_pos _).le

theorem ratio_limit (ha : 0 < a) (k : ℕ) :
    Tendsto (fun m => ratio (lengthAt a m) (oddSize m*k)) atTop (𝓝 (exp (-((k:ℝ)^2)/a))) := by
  have t : Tendsto (fun m => (k:ℝ)/oddSize m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_limit
  have h1 := (mesh_limit ha).sub t
  have h2 := (mesh_limit ha).add t
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have g : ∀ᶠ m in atTop, 0 < mesh a m - (k:ℝ)/oddSize m := h1.eventually_const_lt ha
  have e (m : ℕ) (hm : 0 < mesh a m - (k:ℝ)/oddSize m) :
      0 < (lengthAt a m:ℝ) - ↑(oddSize m*k) := by
    have p := size_pos m
    rw [mesh, sub_pos,div_lt_div_iff₀ p (by positivity)] at hm
    rw [sub_pos,Nat.cast_mul]
    exact (mul_lt_mul_iff_left₀ p).mp (by linarith)
  have l := (Real.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x:=-((k:ℝ)^2))).div h1 ha.ne')
  have u := (Real.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x:=-((k:ℝ)^2))).div h2 ha.ne')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [g] with m hm
    have p := size_pos m
    refine le_trans ?_ (ratio_lower (e m hm) le_rfl)
    simp only [Function.comp_apply,Pi.div_apply,mesh,Nat.cast_mul]
    apply le_of_eq
    congr 1
    have eq : (lengthAt a m:ℝ)/(oddSize m:ℝ)^2 - k/(oddSize m:ℝ) =
        ((lengthAt a m:ℝ)-oddSize m*k)/(oddSize m:ℝ)^2 := by field_simp
    rw [eq,div_div_eq_mul_div,mul_pow]
    ring
  · filter_upwards [g] with m hm
    have p := size_pos m
    have d : oddSize m*k ≤ lengthAt a m := by exact_mod_cast (sub_pos.mp (e m hm)).le
    refine (ratio_upper d le_rfl).trans_eq ?_
    simp only [Function.comp_apply,Pi.div_apply,mesh,Nat.cast_mul]
    congr 1
    have eq : (lengthAt a m:ℝ)/(oddSize m:ℝ)^2 + k/(oddSize m:ℝ) =
        ((lengthAt a m:ℝ)+oddSize m*k)/(oddSize m:ℝ)^2 := by field_simp
    rw [eq,div_div_eq_mul_div,mul_pow]
    ring

theorem ratio_sum_limit (ha : 0 < a) :
    Tendsto (fun m => ∑' j : ℕ, ratio (lengthAt a m) (oddSize m*(j+1))) atTop
      (𝓝 (∑' j : ℕ, exp (-(1/a)*(j+1:ℝ)^2))) := by
  apply tendsto_tsum_of_dominated_convergence (summable_bell (by positivity : 0 < 1/(2*a)))
    _ (Eventually.of_forall (ratio_bound ha))
  intro j
  convert ratio_limit ha (j+1) using 2
  push_cast
  congr 1
  ring

end ElementaryRH.Binomial
