import ElementaryRH.Alignment.Correction
import ElementaryRH.Waves.Sharp

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

theorem mainBand_ratio :
    ∀ᶠ N : ℕ in atTop, |(N.sqrt:ℝ) * mainBand N / (N:ℝ)^2| ≤ 0.327 := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually Laplace.prime_power_block] with N hN h
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  change |mainBand N| < 0.327 * N * √(N:ℝ) at h
  rw [abs_div,abs_of_nonneg (sq_nonneg (N:ℝ)),abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N.sqrt),div_le_iff₀ (by positivity)]
  apply (mul_le_mul (sqrt_floor_bounds N).1 h.le (abs_nonneg _) (sqrt_nonneg _)).trans_eq
  rw [mul_left_comm,mul_self_sqrt p.le]
  ring

theorem log_range :
    ∀ᶠ N : ℕ in atTop,
      -1.44*(N:ℝ)^2 < logError N N.sqrt ∧ logError N N.sqrt < -0.775*(N:ℝ)^2 := by
  obtain ⟨l,u⟩ := price_bounds
  filter_upwards [eventually_gt_atTop 0,mainBand_ratio,adjustment_limit.eventually
      (lt_mem_nhds (by linarith : 1.105 < price+3/4)),
    adjustment_limit.eventually (gt_mem_nhds (by linarith : price+3/4 < 1.11))] with N hN h a b
  have p : 0 < (N:ℝ)^2 := by positivity
  rw [← lt_div_iff₀ p,← div_lt_iff₀ p,normalized hN]
  constructor <;> linarith [abs_le.mp h]

theorem between_logs :
    ∀ᶠ N : ℕ in atTop, -log (Bprod N) < logError N N.sqrt ∧ logError N N.sqrt < 0 := by
  filter_upwards [eventually_gt_atTop 0,log_range,B_limit.eventually
    (lt_mem_nhds (by norm_num : (1.44:ℝ) < 3/2))] with N hN h hb
  have p : 0 < (N:ℝ)^2 := by positivity
  rw [lt_div_iff₀ p] at hb
  constructor <;> linarith [h.1,h.2]

theorem log_power (N m : ℕ) : log (↑(2^(m*L N) : ℕ):ℝ) = log 2 * m * L N := by
  rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem integer_between {N m : ℕ} (h : -log (Bprod N) < logError N m ∧ logError N m < 0) :
    Cprod N m < 2^(m*L N) ∧ 2^(m*L N) < Bprod N * Cprod N m := by
  have p : 0 < (Cprod N m:ℝ) := by exact_mod_cast Cprod_pos N m
  have q : 0 < (Bprod N:ℝ) := by exact_mod_cast Bprod_pos N
  have u : 0 < (↑(2^(m*L N) : ℕ):ℝ) := by positivity
  unfold logError at h
  rw [← Nat.cast_lt (α:=ℝ),← Nat.cast_lt (α:=ℝ) (m:=2^(m*L N)),Nat.cast_mul,
    ← Real.log_lt_log_iff p u,← Real.log_lt_log_iff u (mul_pos q p),log_power,
    Real.log_mul q.ne' p.ne']
  constructor <;> linarith [h.1,h.2]

end ElementaryRH.Comparison

namespace ElementaryRH
open Comparison

theorem equation2 :
    ∀ᶠ N : ℕ in atTop,
      -1.44*(N:ℝ)^2 < log (Cprod N (Nat.sqrt N)) - log 2 * Nat.sqrt N * L N ∧
      log (Cprod N (Nat.sqrt N)) - log 2 * Nat.sqrt N * L N < -0.775*(N:ℝ)^2 :=
  log_range

theorem strict_gcd :
    ∀ᶠ N : ℕ in atTop,
      Cprod N (Nat.sqrt N) < 2^(Nat.sqrt N * L N) ∧
      2^(Nat.sqrt N * L N) < Bprod N * Cprod N (Nat.sqrt N) :=
  between_logs.mono fun _ h => integer_between h

theorem strict_floor :
    ∀ᶠ N : ℕ in atTop,
      Cprod N ⌊√(N:ℝ)⌋₊ < 2^(⌊√(N:ℝ)⌋₊ * L N) ∧
      2^(⌊√(N:ℝ)⌋₊ * L N) < Bprod N * Cprod N ⌊√(N:ℝ)⌋₊ := by
  simpa only [sqrt_floor] using strict_gcd

end ElementaryRH
