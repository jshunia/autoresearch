import ElementaryRH.ShellLimits.Blocks

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

theorem sqrt_floor_bounds (n : ℕ) :
    (n.sqrt:ℝ) ≤ √(n:ℝ) ∧ √(n:ℝ) < n.sqrt+1 := by
  rw [le_sqrt (by positivity) (by positivity),sqrt_lt (by positivity) (by positivity),sq,sq]
  exact ⟨by exact_mod_cast Nat.sqrt_le n,by exact_mod_cast Nat.lt_succ_sqrt n⟩

theorem sqrt_floor (n : ℕ) : ⌊√(n:ℝ)⌋₊ = n.sqrt :=
  (Nat.floor_eq_iff (sqrt_nonneg _)).mpr (sqrt_floor_bounds n)

theorem sqrt_floor_limit :
    Tendsto (fun n : ℕ => (n.sqrt:ℝ) / √(n:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1-1/√(n:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have p : 0 < √(n:ℝ) := by positivity
    rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    linarith [(sqrt_floor_bounds n).2]
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_one (by positivity)).mpr (sqrt_floor_bounds n).1

theorem Q_ratio :
    Tendsto (fun n : ℕ => log (Q n)/(n:ℝ)) atTop (𝓝 1) := by
  have h := theta_ratio prime_number_theorem
  have u : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have g := ((h.comp u).const_mul 2).sub (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  norm_num at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [log_Q]
  field_simp

theorem B_limit :
    Tendsto (fun N : ℕ => log (Bprod N)/(N:ℝ)^2) atTop (𝓝 (3/2)) := by
  have h := scaled_limit (w:=fun n => (n:ℝ)) (fun _ => by positivity)
    (fun _ h => by positivity) linear_limit Q_ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [log_Bprod,block]
  congr 1
  exact sum_congr rfl fun n hn =>
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hN.trans_le (mem_Ico.mp hn).1).ne')

def squares (N : ℕ) := block (fun n => n * shellPower n) N
def price := rootArea * squarePrice

theorem squares_limit :
    Tendsto (fun N : ℕ => squares N / ((N:ℝ)*√(N:ℝ))) atTop (𝓝 price) := by
  have e (n : ℕ) : √(n:ℝ)*(√(n:ℝ)*shellPower n) = n*shellPower n := by
    rw [← mul_assoc,mul_self_sqrt (by positivity)]
  have h := scaled_limit (w:=fun n => √(n:ℝ)) (fun _ => sqrt_nonneg _)
    (fun _ h => by positivity) root_limit shell_power_limit
  simp_rw [e] at h
  exact h

theorem price_limit :
    Tendsto (fun N : ℕ => (N.sqrt:ℝ)*squares N / (N:ℝ)^2) atTop (𝓝 price) := by
  have h := sqrt_floor_limit.mul squares_limit
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [div_mul_div_comm,mul_left_comm (√(N:ℝ)),mul_self_sqrt (Nat.cast_nonneg _),sq]

theorem price_bounds : 0.356 < price ∧ price < 0.358 := by
  have p : 0 < √(2:ℝ) := by positivity
  have e := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have l : 1.4142 < √(2:ℝ) := by nlinarith
  have u : √(2:ℝ) < 1.4143 := by nlinarith
  unfold price rootArea squarePrice
  constructor <;> field_simp <;> nlinarith

end ElementaryRH.Comparison
