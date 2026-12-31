import ElementaryRH.ShellLimits.Weighted

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

def block (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Ico N (2*N), f n

theorem integral_sum {g : ℝ → ℝ} (h : Monotone g) (N : ℕ) :
    let u := (∫ t in (N:ℝ)..(2*N:ℝ), g t)
    u - (g (2*N) - g N) ≤ block (fun n => g n) N ∧ block (fun n => g n) N ≤ u := by
  have e : N ≤ 2*N := by omega
  have j := h.monotoneOn (Set.Icc (N:ℝ) (↑(2*N:ℕ)))
  have l := j.sum_le_integral_Ico e
  have u := j.integral_le_sum_Ico e
  have v := sum_Ico_sub (fun n : ℕ => g n) e
  rw [sum_sub_distrib] at v
  push_cast at l u v
  dsimp [block]
  exact ⟨by linarith, l⟩

theorem linear_limit :
    Tendsto (fun N : ℕ => block (fun n => n) N / (N:ℝ)^2) atTop (𝓝 (3/2)) := by
  have h : Tendsto (fun N : ℕ => 3/2-1/(N:ℝ)) atTop (𝓝 (3/2)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_sub (3/2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have p : 0 < (N:ℝ) := by exact_mod_cast hN
    have e := (integral_sum monotone_id (N:=N)).1
    simp only [id_eq,integral_id] at e
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  filter_upwards [eventually_gt_atTop 0] with N hN
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  have e := (integral_sum monotone_id (N:=N)).2
  simp only [id_eq,integral_id] at e
  rw [div_le_iff₀ (by positivity)]
  linarith

def rootArea : ℝ := 2/3*(2*√2-1)

theorem root_integral (hx : 0 < x) :
    (∫ t in x..(2*x), √t) = rootArea*(x*√x) := by
  simp_rw [sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2)),
    rpow_add (by positivity : 0 < 2*x),rpow_add hx,rpow_one,rpow_one,
    mul_rpow (by norm_num : (0:ℝ)≤2) hx.le,rootArea,sqrt_eq_rpow]
  ring

theorem root_limit :
    Tendsto (fun N : ℕ => block (fun n => √(n:ℝ)) N / ((N:ℝ)*√(N:ℝ))) atTop (𝓝 rootArea) := by
  have h : Tendsto (fun N : ℕ => rootArea-(√2-1)/(N:ℝ)) atTop (𝓝 rootArea) := by
    simpa using ((tendsto_const_nhds (x:=√2-1)).div_atTop tendsto_natCast_atTop_atTop).const_sub rootArea
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have p : 0 < (N:ℝ) := by exact_mod_cast hN
    have e := (integral_sum sqrt_monotone N).1
    rw [root_integral p,sqrt_mul (by norm_num : (0:ℝ)≤2)] at e
    rw [le_div_iff₀ (by positivity),sub_mul,← mul_assoc ((√2-1)/(N:ℝ)),div_mul_cancel₀ _ p.ne']
    linarith
  filter_upwards [eventually_gt_atTop 0] with N hN
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  have e := (integral_sum sqrt_monotone N).2
  rw [root_integral p] at e
  exact (div_le_iff₀ (by positivity)).mpr e

theorem scaled_limit {w d f : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hd : ∀ N, 0 < N → 0 < d N)
    (h : Tendsto (fun N => block w N / d N) atTop (𝓝 t))
    (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun N => block (fun n => w n*f n) N / d N) atTop (𝓝 (t*a)) := by
  have m : Tendsto (fun N => block (fun n => w n*f n) N / d N - block w N / d N * a)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let r := δ/(|t|+1)
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨K,hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf) r hr)
    filter_upwards [eventually_ge_atTop K,eventually_gt_atTop 0,
      h.eventually (gt_mem_nhds (by linarith [le_abs_self t] : t < |t|+1))] with N hk hp he
    rw [Real.dist_eq,sub_zero,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos (hd N hp)]
    apply lt_of_le_of_lt _ (show block w N/d N*r < δ from
      (mul_lt_mul_of_pos_right he hr).trans_eq (mul_div_cancel₀ _ (by positivity)))
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (hd N hp).le
    rw [block,block,sum_mul,← sum_sub_distrib,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n hn
    have e := hK n (hk.trans (mem_Ico.mp hn).1)
    rw [Real.dist_eq] at e
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_left e.le (hw n)
  simpa only [zero_add,sub_add_cancel] using m.add (h.mul_const a)

end ElementaryRH.Comparison
