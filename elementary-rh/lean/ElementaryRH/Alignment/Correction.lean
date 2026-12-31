import ElementaryRH.Alignment.Mesh
import ElementaryRH.Alignment.Rounding

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

def logError (N m : ℕ) := log (Cprod N m) - log 2 * m * L N
def loss (N m : ℕ) :=
  roundError N m + (m:ℝ)*(mainBand N - mesh N)
def adjustment (N : ℕ) :=
  loss N N.sqrt / (N:ℝ)^2 + (N.sqrt:ℝ)*squares N / (N:ℝ)^2 + log (Bprod N)/(N:ℝ)^2 / 2

theorem row_correction (hn : 0 < n) (m : ℕ) :
    (m:ℝ)*(n*F (log n)) - m*(n*shellPower n) - log (Q n)/2 - rowRound m n =
      log (row n m) - log 2 * m * n := by
  rw [F,exp_log (by exact_mod_cast hn : 0 < (n:ℝ)),shellPower,weighted,rowRound,c]
  ring

theorem aggregate (hN : 0 < N) (m : ℕ) :
    (m:ℝ)*mesh N - m*squares N - log (Bprod N)/2 - roundError N m = logError N m := by
  rw [logError,log_Cprod,log_Bprod,L,Nat.cast_sum,mesh,squares,roundError,block,block,block,
    mul_sum,mul_sum,Finset.sum_div,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun n hn => row_correction (hN.trans_le (mem_Ico.mp hn).1) _

theorem normalized (hN : 0 < N) :
    logError N N.sqrt / (N:ℝ)^2 =
      (N.sqrt:ℝ)*mainBand N / (N:ℝ)^2 - adjustment N := by
  rw [← aggregate hN,adjustment,loss]
  ring

theorem rounding_sqrt (hN : 0 < N) : |roundError N N.sqrt| ≤ 72*(N:ℝ)*√(N:ℝ) := by
  have m := Nat.sqrt_pos.mpr hN
  have p : 1 ≤ (N.sqrt:ℝ) := by exact_mod_cast m
  have q : 0 < (N.sqrt:ℝ) := by linarith
  obtain ⟨e,g⟩ := sqrt_floor_bounds N
  have u : 4*(N:ℝ)/N.sqrt ≤ 8*√(N:ℝ) := by
    rw [div_le_iff₀ q]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left (by linarith : √(N:ℝ) ≤ 2*N.sqrt) (sqrt_nonneg (N:ℝ))]
  apply (rounding_bound m (Nat.sqrt_le_self _)).trans
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add u e) (Nat.cast_nonneg (α:=ℝ) N)]

theorem loss_sqrt (hN : 0 < N) : |loss N N.sqrt| ≤ 130*(N:ℝ)*√(N:ℝ) := by
  rw [loss]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N.sqrt)]
  exact (add_le_add (rounding_sqrt hN)
    (mul_le_mul (sqrt_floor_bounds N).1 (mesh_bound hN) (abs_nonneg _) (sqrt_nonneg _))).trans_eq
      (by ring)

theorem loss_limit :
    Tendsto (fun N : ℕ => loss N N.sqrt / (N:ℝ)^2) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 130/√(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]
  apply (div_le_div_of_nonneg_right (loss_sqrt hN) (sq_nonneg _)).trans_eq
  field_simp
  nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

theorem adjustment_limit :
    Tendsto adjustment atTop (𝓝 (price+3/4)) := by
  have h := (loss_limit.add price_limit).add (B_limit.div_const 2)
  rw [zero_add,show (3/2:ℝ)/2=3/4 by norm_num] at h
  exact h

end ElementaryRH.Comparison
