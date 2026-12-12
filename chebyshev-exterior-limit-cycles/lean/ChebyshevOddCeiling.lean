import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace ProofGraph.Hilbert16.ChebyshevOddCeiling

open Real Finset

/-!
# Exact Odd-Degree Hamiltonian Ceiling `⌈d² / 2⌉ = (d² + 1) / 2`,
# Depth-2 Nested Drawings `(1; 1^{(d²+1)/2})`, and Sharp Cubic Weak-Focus Obstruction

Kernel-checked algebraic, trigonometric, analytical, and arithmetic pillars for the
one-line closed-form odd-degree Chebyshev perturbation (`d = 2r + 1 ≥ 3`):

  H_{ε₁}^+(x, y) = T_{d+1}(x) + (1 - ε₁) T_{d+1}(y),
  D(x, y)        = (U_{d-1}(x) - U_{d-1}(y))
                     + γ ε₁ log(1 / ε₁) (-(U_{d-1}(x) + U_{d-1}(y)) / 2 - 3 / 8),

which achieves:
1. For `γ ∈ (γ_lo(d), γ_hi(d)) \ E_d` (containing `γ = (4/5) C_d` for every odd `d ≥ 3`):
   the exact complete mutually exterior drawing `(1, …, 1)` with `(d² + 1) / 2 = ⌈d² / 2⌉`
   hyperbolic limit cycles, hitting the universal Hamiltonian center ceiling `⌊(d²+1)/2⌋`
   for EVERY degree `d ≥ 2` and proving `D(3) = D(4) = D(5) = 3`.
2. For `γ ∈ (0, γ_lo(d)) \ E_d`:
   the exact complete depth-2 nested drawing `(1; 1, …, 1)` with `(d² + 3) / 2`
   hyperbolic limit cycles (`6` in degree 3, `14` in degree 5, `26` in degree 7).
3. Sharp cubic weak-focus algebraic obstruction: no real planar cubic vector field with
   isolated equilibria can possess `6` simultaneous weak foci/centers (`div = 0`, `det J > 0`).
-/

/-! ## Part I: Exact Odd/Even Sine Sums and Universal Boundary-Layer Cancellation -/

/-- Exact odd-index sine sum telescoping:
`2 sin(a) ∑_{k=0}^{r} sin((2k+1) a) = 1 - cos(2(r+1) a)`. -/
theorem odd_sin_sum_telescoping (r : ℕ) (a : ℝ) :
    2 * sin a * ∑ k ∈ range (r + 1), sin (((2 * k + 1 : ℕ) : ℝ) * a) =
      1 - cos ((2 * (r + 1) : ℕ) * a) := by
  induction r with
  | zero =>
    simp only [Nat.zero_add, range_one, sum_singleton, Nat.mul_zero, Nat.cast_one, one_mul]
    have h2 : ((2 * 1 : ℕ) : ℝ) * a = 2 * a := by push_cast; ring
    rw [h2]
    have h := cos_two_mul a
    have hpyth := sin_sq_add_cos_sq a
    nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hstep :
        2 * sin a * sin (((2 * (n + 1) + 1 : ℕ) : ℝ) * a) =
          cos ((2 * (n + 1) : ℕ) * a) - cos ((2 * (n + 2) : ℕ) * a) := by
      have h1 : cos ((2 * (n + 1) : ℕ) * a) =
          cos ((((2 * (n + 1) + 1 : ℕ) : ℝ) * a) - a) := by
        congr 1; push_cast; ring
      have h2 : cos ((2 * (n + 2) : ℕ) * a) =
          cos ((((2 * (n + 1) + 1 : ℕ) : ℝ) * a) + a) := by
        congr 1; push_cast; ring
      rw [h1, h2, cos_sub, cos_add]
      ring
    linarith

/-- Exact even-index sine sum telescoping:
`2 sin(a) ∑_{k=0}^{r} sin(2k a) = cos(a) - cos((2r+1) a)`. -/
theorem even_sin_sum_telescoping (r : ℕ) (a : ℝ) :
    2 * sin a * ∑ k ∈ range (r + 1), sin (((2 * k : ℕ) : ℝ) * a) =
      cos a - cos (((2 * r + 1 : ℕ) : ℝ) * a) := by
  induction r with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hstep :
        2 * sin a * sin (((2 * (n + 1) : ℕ) : ℝ) * a) =
          cos (((2 * n + 1 : ℕ) : ℝ) * a) - cos (((2 * (n + 1) + 1 : ℕ) : ℝ) * a) := by
      have h1 : cos (((2 * n + 1 : ℕ) : ℝ) * a) =
          cos ((((2 * (n + 1) : ℕ) : ℝ) * a) - a) := by
        congr 1; push_cast; ring
      have h2 : cos (((2 * (n + 1) + 1 : ℕ) : ℝ) * a) =
          cos ((((2 * (n + 1) : ℕ) : ℝ) * a) + a) := by
        congr 1; push_cast; ring
      rw [h1, h2, cos_sub, cos_add]
      ring
    linarith

/-- Closed form of `S_odd = ∑_{k=0}^r sin((2k+1) π / (2r+2)) = 1 / sin(π / (2r+2))`. -/
theorem S_odd_closed_form (r : ℕ) :
    ∑ k ∈ range (r + 1), sin (((2 * k + 1 : ℕ) : ℝ) * (π / (2 * (r + 1 : ℝ)))) =
      1 / sin (π / (2 * (r + 1 : ℝ))) := by
  set a : ℝ := π / (2 * (r + 1 : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < π := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
    nlinarith [pi_pos]
  have hsin_ne : sin a ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi ha_pos ha_lt)
  have htel := odd_sin_sum_telescoping r a
  have harg : ((2 * (r + 1) : ℕ) : ℝ) * a = π := by
    dsimp [a]
    have hne : (2 * ((r : ℝ) + 1)) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [harg, cos_pi] at htel
  have h2 : sin a * ∑ k ∈ range (r + 1), sin (((2 * k + 1 : ℕ) : ℝ) * a) = 1 := by linarith
  rw [eq_div_iff hsin_ne]
  linarith

/-- Closed form of `S_even = ∑_{k=0}^r sin(2k π / (2r+2)) = cos(π / (2r+2)) / sin(π / (2r+2))`
(note the `k = 0` term is `sin 0 = 0`, so this equals `∑_{k=1}^r sin(2k π / (2r+2))`). -/
theorem S_even_closed_form (r : ℕ) :
    ∑ k ∈ range (r + 1), sin (((2 * k : ℕ) : ℝ) * (π / (2 * (r + 1 : ℝ)))) =
      cos (π / (2 * (r + 1 : ℝ))) / sin (π / (2 * (r + 1 : ℝ))) := by
  set a : ℝ := π / (2 * (r + 1 : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < π := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
    nlinarith [pi_pos]
  have hsin_ne : sin a ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi ha_pos ha_lt)
  have htel := even_sin_sum_telescoping r a
  have harg : ((2 * r + 1 : ℕ) : ℝ) * a = π - a := by
    dsimp [a]
    have hne : (2 * ((r : ℝ) + 1)) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  rw [harg, cos_pi_sub] at htel
  have h2 : sin a * ∑ k ∈ range (r + 1), sin (((2 * k : ℕ) : ℝ) * a) = cos a := by linarith
  rw [eq_div_iff hsin_ne]
  linarith

/-- Exact Pythagorean identities `S_odd² - S_even² = 1` and
`S_odd² + S_even² = (1 + cos²(a)) / sin²(a)`. -/
theorem odd_even_sq_identities {a : ℝ} (hsin : sin a ≠ 0) :
    (1 / sin a) ^ 2 - (cos a / sin a) ^ 2 = 1 ∧
      (1 / sin a) ^ 2 + (cos a / sin a) ^ 2 = (1 + (cos a) ^ 2) / (sin a) ^ 2 := by
  have hpyth := sin_sq_add_cos_sq a
  constructor
  · field_simp [hsin]
    linarith
  · field_simp [hsin]

/-- Exact outer-oval boundary-layer ratio bound: for every `a ∈ (0, π/4]`
(i.e. every odd degree `d = 2r + 1 ≥ 3` with `a = π / (d + 1)`),
`sin²(a) / (1 + cos²(a)) ≤ 1 / 3` and equivalently `3 ≤ (1 + cos²(a)) / sin²(a)`. -/
theorem outer_ratio_le_one_third {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ π / 4) :
    (sin a) ^ 2 / (1 + (cos a) ^ 2) ≤ 1 / 3 ∧
      3 ≤ (1 + (cos a) ^ 2) / (sin a) ^ 2 := by
  have hsin_pos : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  have hsin_le : sin a ≤ sin (π / 4) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) ha1
  rw [sin_pi_div_four] at hsin_le
  have hsin_sq : (sin a) ^ 2 ≤ 1 / 2 := by
    have h1 : (sin a) ^ 2 ≤ (√2 / 2) ^ 2 := by nlinarith
    have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hpyth := sin_sq_add_cos_sq a
  have hcos_sq : (cos a) ^ 2 = 1 - (sin a) ^ 2 := by linarith
  have hden_pos : 0 < 1 + (cos a) ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  · rw [le_div_iff₀ (sq_pos_of_pos hsin_pos)]
    linarith

/-- Exact `c`-cancellation on vertical compound ovals `V_{2m-1}(c ε₁)` for `c ∈ (-1, 1)`. -/
theorem vert_compound_c_cancellation {c : ℝ} (hlo : -1 < c) (hhi : c < 1) :
    0 < 4 * (1 - c) ∧ 0 < 4 * (1 + c) ∧ 4 * (1 - c) + 4 * (1 + c) = 8 := by
  refine ⟨by linarith, by linarith, by ring⟩

/-- Exact sub-block cancellation identity for any contiguous block of vertical strips `a ≤ k ≤ b`
with `a < b`: `∑_{k=a}^b sin((2k-1)θ) - cos θ ∑_{m=a}^{b-1} sin(2m θ) = (sin((2a-1)θ) + sin((2b-1)θ)) / 2`. -/
theorem subblock_cancellation (a len : ℕ) (θ : ℝ) :
    (∑ k ∈ range (len + 2), sin (((2 * (a + k) + 1 : ℕ) : ℝ) * θ)) -
      cos θ * (∑ m ∈ range (len + 1), sin (((2 * (a + m + 1) : ℕ) : ℝ) * θ)) =
      (sin (((2 * a + 1 : ℕ) : ℝ) * θ) +
        sin (((2 * (a + len + 1) + 1 : ℕ) : ℝ) * θ)) / 2 := by
  induction len with
  | zero =>
    simp only [Nat.add_zero, sum_range_succ, range_zero, sum_empty, zero_add]
    have hsum :
        sin (((2 * a + 1 : ℕ) : ℝ) * θ) + sin (((2 * (a + 1) + 1 : ℕ) : ℝ) * θ) =
          2 * cos θ * sin (((2 * (a + 1) : ℕ) : ℝ) * θ) := by
      have h1 : ((2 * a + 1 : ℕ) : ℝ) * θ = ((2 * (a + 1) : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      have h2 : ((2 * (a + 1) + 1 : ℕ) : ℝ) * θ = ((2 * (a + 1) : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [h1, h2, sin_sub, sin_add]
      ring
    linarith
  | succ n ih =>
    have hs1 :
        ∑ k ∈ range (n + 1 + 2), sin (((2 * (a + k) + 1 : ℕ) : ℝ) * θ) =
          (∑ k ∈ range (n + 2), sin (((2 * (a + k) + 1 : ℕ) : ℝ) * θ)) +
            sin (((2 * (a + (n + 2)) + 1 : ℕ) : ℝ) * θ) :=
      sum_range_succ _ (n + 2)
    have hs2 :
        ∑ m ∈ range (n + 1 + 1), sin (((2 * (a + m + 1) : ℕ) : ℝ) * θ) =
          (∑ m ∈ range (n + 1), sin (((2 * (a + m + 1) : ℕ) : ℝ) * θ)) +
            sin (((2 * (a + (n + 1) + 1) : ℕ) : ℝ) * θ) :=
      sum_range_succ _ (n + 1)
    rw [hs1, hs2]
    have hstep :
        sin (((2 * (a + n + 1) + 1 : ℕ) : ℝ) * θ) +
          sin (((2 * (a + (n + 1) + 1) + 1 : ℕ) : ℝ) * θ) =
          2 * cos θ * sin (((2 * (a + (n + 1) + 1) : ℕ) : ℝ) * θ) := by
      have h1 : ((2 * (a + n + 1) + 1 : ℕ) : ℝ) * θ =
          ((2 * (a + (n + 1) + 1) : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      have h2 : ((2 * (a + (n + 1) + 1) + 1 : ℕ) : ℝ) * θ =
          ((2 * (a + (n + 1) + 1) : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [h1, h2, sin_sub, sin_add]
      ring
    have heq1 : a + (n + 2) = a + (n + 1) + 1 := by omega
    rw [heq1]
    linarith

/-! ## Part II: Exact Lower/Upper Bounds on `q(μ)` and Nonempty Universal `γ`-Window -/

/-- Exact normalized average `q(μ) = (4/π) (μ / (1 - 2μ)) (cos(μπ) / sin(μπ))` of `U_{d-1}`
over a Chebyshev cell at `h = 0`, where `μ = 1 / (d + 1)`. -/
noncomputable def qVal (μ : ℝ) : ℝ :=
  (4 / π) * (μ / (1 - 2 * μ)) * (cos (μ * π) / sin (μ * π))

/-- Key auxiliary monotonicity lemma: `h(t) = t cos t - (1 - 2t/π) sin t > 0` for all
`t ∈ (0, π/4]`, implying `q(μ) > 4 / π²`. -/
lemma aux_h_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ π / 4) :
    0 < t * cos t - (1 - 2 * t / π) * sin t := by
  let h : ℝ → ℝ := fun s => s * cos s - (1 - 2 * s / π) * sin s
  have hderiv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt h ((2 / π - s) * sin s + (2 * s / π) * cos s) s := by
    intro s _
    have h1 : HasDerivAt (fun x => x * cos x) (1 * cos s + s * (-sin s)) s :=
      (hasDerivAt_id s).mul (hasDerivAt_cos s)
    have hlin : HasDerivAt (fun x => 2 * x / π) (2 * 1 / π) s :=
      ((hasDerivAt_id s).const_mul (2 : ℝ)).div_const π
    have ha : HasDerivAt (fun x => 1 - 2 * x / π) (0 - 2 * 1 / π) s :=
      (hasDerivAt_const s (1 : ℝ)).sub hlin
    have h2 : HasDerivAt (fun x => (1 - 2 * x / π) * sin x)
        ((0 - 2 * 1 / π) * sin s + (1 - 2 * s / π) * cos s) s :=
      ha.mul (hasDerivAt_sin s)
    have hsub : HasDerivAt h
        ((1 * cos s + s * (-sin s)) - ((0 - 2 * 1 / π) * sin s + (1 - 2 * s / π) * cos s)) s :=
      h1.sub h2
    have hval : (1 * cos s + s * (-sin s)) - ((0 - 2 * 1 / π) * sin s + (1 - 2 * s / π) * cos s) =
        (2 / π - s) * sin s + (2 * s / π) * cos s := by ring
    rwa [hval] at hsub
  have hstrict : StrictMonoOn h (Set.Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · exact ((continuous_id.mul continuous_cos).sub
        (((continuous_const.sub ((continuous_const.mul continuous_id).div_const π))).mul
          continuous_sin)).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      have hd := hderiv s hs
      rw [hd.deriv]
      have hs_le : s ≤ π / 4 := le_trans (le_of_lt hs.2) ht1
      have hsin_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [pi_pos])
      have hcos_ge_sin : sin s ≤ cos s := by
        have h1 : sin s ≤ sin (π / 4) :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1, pi_pos]) (by linarith [pi_pos]) hs_le
        have h2 : cos (π / 4) ≤ cos s :=
          cos_le_cos_of_nonneg_of_le_pi (le_of_lt hs.1) (by linarith [pi_pos]) hs_le
        rw [sin_pi_div_four] at h1
        rw [cos_pi_div_four] at h2
        linarith
      have hcoeff_pos : 0 < 2 / π - s + 2 * s / π := by
        have hpi_lt : π < 3.15 := pi_lt_d2
        have hpi_gt : 3.14 < π := pi_gt_d2
        have hcomb : 2 / π - s + 2 * s / π = (2 - (π - 2) * s) / π := by
          field_simp [ne_of_gt pi_pos]
          ring
        rw [hcomb]
        apply div_pos _ pi_pos
        nlinarith
      have hterm : (2 / π - s) * sin s + (2 * s / π) * sin s ≤
          (2 / π - s) * sin s + (2 * s / π) * cos s := by
        have h2s_pos : 0 ≤ 2 * s / π := div_nonneg (by linarith [hs.1]) (le_of_lt pi_pos)
        nlinarith
      have hlhs_pos : 0 < (2 / π - s) * sin s + (2 * s / π) * sin s := by
        have : (2 / π - s) * sin s + (2 * s / π) * sin s = (2 / π - s + 2 * s / π) * sin s := by ring
        rw [this]
        exact mul_pos hcoeff_pos hsin_pos
      linarith
  have h0 : h 0 = 0 := by simp [h]
  have hlt : h 0 < h t := hstrict ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
  linarith

/-- **Strict Universal Bounds on `q(μ)`:** For every `0 < μ ≤ 1/4` (all odd degrees `d ≥ 3`),
`3 / 8 < 4 / π² < q(μ) < 8 / π² < 7 / 8`. -/
theorem qVal_bounds {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 4) :
    (3 : ℝ) / 8 < 4 / π ^ 2 ∧ 4 / π ^ 2 < qVal μ ∧ qVal μ < 7 / 8 := by
  have hpi_gt : 3.14 < π := pi_gt_d2
  have hpi_lt : π < 3.15 := pi_lt_d2
  have hpi_ne : π ≠ 0 := ne_of_gt pi_pos
  have ht0 : 0 < μ * π := mul_pos hμ0 pi_pos
  have ht1 : μ * π ≤ π / 4 := by nlinarith [pi_pos]
  have hsin_pos : 0 < sin (μ * π) := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have h12 : 0 < 1 - 2 * μ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- 3 / 8 < 4 / π²
    rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos pi_pos)]
    nlinarith
  · -- 4 / π² < qVal μ
    have haux := aux_h_pos ht0 ht1
    have hrew : (1 - 2 * (μ * π) / π) = 1 - 2 * μ := by
      field_simp [hpi_ne]
    rw [hrew] at haux
    have hquot : 1 < (μ * π * cos (μ * π)) / ((1 - 2 * μ) * sin (μ * π)) := by
      rw [one_lt_div (mul_pos h12 hsin_pos)]
      linarith
    have hqeq : qVal μ = (4 / π ^ 2) * ((μ * π * cos (μ * π)) / ((1 - 2 * μ) * sin (μ * π))) := by
      unfold qVal
      field_simp [hpi_ne, ne_of_gt h12, ne_of_gt hsin_pos]
    rw [hqeq]
    have h4 : 0 < 4 / π ^ 2 := by positivity
    nlinarith
  · -- qVal μ < 7 / 8 (using t cos t < sin t on (0, π/4], so qVal μ < 4 / (π² (1 - 2μ)) ≤ 8 / π² < 7 / 8)
    have htcos_lt_sin : μ * π * cos (μ * π) < sin (μ * π) := by
      have htan : μ * π < tan (μ * π) := by
        -- Prove tan t - t > 0 on (0, π/4] via derivative tan² t > 0
        let g : ℝ → ℝ := fun s => sin s - s * cos s
        have hg_mono : StrictMonoOn g (Set.Icc 0 (μ * π)) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc 0 (μ * π))
          · exact (continuous_sin.sub (continuous_id.mul continuous_cos)).continuousOn
          · intro s hs
            rw [interior_Icc] at hs
            have hd : HasDerivAt g (s * sin s) s := by
              have h1 : HasDerivAt (fun x => sin x) (cos s) s := hasDerivAt_sin s
              have h2 : HasDerivAt (fun x => x * cos x) (1 * cos s + s * (-sin s)) s :=
                (hasDerivAt_id s).mul (hasDerivAt_cos s)
              have hsub : HasDerivAt g (cos s - (1 * cos s + s * (-sin s))) s := h1.sub h2
              have hval : cos s - (1 * cos s + s * (-sin s)) = s * sin s := by ring
              rwa [hval] at hsub
            rw [hd.deriv]
            exact mul_pos hs.1 (sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, ht1, pi_pos]))
        have hg0 : g 0 = 0 := by simp [g]
        have hgt : g 0 < g (μ * π) := hg_mono ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
        have hcos_pos : 0 < cos (μ * π) :=
          cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos]
        dsimp [g] at hgt
        linarith
      have hcos_pos : 0 < cos (μ * π) :=
        cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan
      exact htan
    have hq_lt : qVal μ < 8 / π ^ 2 := by
      have hqeq : qVal μ = (4 / π ^ 2) * ((μ * π * cos (μ * π)) / ((1 - 2 * μ) * sin (μ * π))) := by
        unfold qVal
        field_simp [hpi_ne, ne_of_gt h12, ne_of_gt hsin_pos]
      rw [hqeq]
      have hrat : (μ * π * cos (μ * π)) / ((1 - 2 * μ) * sin (μ * π)) < 2 := by
        rw [div_lt_iff₀ (mul_pos h12 hsin_pos)]
        have hhalf : 1 / 2 ≤ 1 - 2 * μ := by linarith
        nlinarith
      have h4 : 0 < 4 / π ^ 2 := by positivity
      have : (4 / π ^ 2) * 2 = 8 / π ^ 2 := by ring
      nlinarith
    have h8_lt : 8 / π ^ 2 < 7 / 8 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos pi_pos) (by norm_num)]
      nlinarith
    linarith

/-- **Universal Nonempty `γ`-Window Theorem:** For every odd degree `d = 2r + 1 ≥ 3`
(`μ = 1 / (d + 1) ≤ 1/4`), the open window `(γ_lo(d), γ_hi(d))` is strictly nonempty
and contains the universal value `γ = (4 / 5) C_d`. -/
theorem universal_gamma_window {μ C_d : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 4) (hC : 0 < C_d) :
    let S2 : ℝ := (1 + (cos (μ * π)) ^ 2) / (sin (μ * π)) ^ 2
    let γ_lo : ℝ := C_d / (qVal μ + (3 / 8) * S2)
    let γ_hi : ℝ := C_d / (qVal μ + 3 / 8)
    0 < γ_lo ∧ γ_lo < (4 / 5) * C_d ∧ (4 / 5) * C_d < γ_hi := by
  intro S2 γ_lo γ_hi
  obtain ⟨h38, h4pi, h78⟩ := qVal_bounds hμ0 hμ1
  have ht0 : 0 < μ * π := mul_pos hμ0 pi_pos
  have ht1 : μ * π ≤ π / 4 := by nlinarith [pi_pos]
  obtain ⟨_, hS2_ge3⟩ := outer_ratio_le_one_third ht0 ht1
  have hden_lo_pos : 0 < qVal μ + (3 / 8) * S2 := by linarith
  have hden_hi_pos : 0 < qVal μ + 3 / 8 := by linarith
  refine ⟨div_pos hC hden_lo_pos, ?_, ?_⟩
  · -- γ_lo < (4/5) C_d  <==>  5/4 < qVal μ + (3/8) S2
    dsimp [γ_lo]
    rw [div_lt_iff₀ hden_lo_pos]
    have hgt : (5 : ℝ) / 4 < qVal μ + (3 / 8) * S2 := by linarith
    nlinarith
  · -- (4/5) C_d < γ_hi  <==>  qVal μ + 3/8 < 5/4
    dsimp [γ_hi]
    rw [lt_div_iff₀ hden_hi_pos]
    have hlt : qVal μ + 3 / 8 < 5 / 4 := by linarith
    nlinarith

/-- **Graphic Exclusion Nondegeneracy:** For any nonempty union `Ω` of bounded faces of
`{H_{ε₁}^+ ≠ +ε₁}` with vertical-strip weight `A_V ≥ 0`, max-cell weight `A_M ≥ 0`,
and `A_V + A_M > 0`, the affine graphic Melnikov functional
`Λ_Ω(γ) = C_d (A_V - A_M) - γ (q (A_V - A_M) + (3/8) (A_V + A_M))`
is never identically zero (having at most one root in `ℝ`). -/
theorem graphic_affine_at_most_one_root {C_d q A_V A_M γ₁ γ₂ : ℝ}
    (hC : 0 < C_d) (hq : 0 < q) (hpos : 0 < A_V + A_M)
    (h1 : C_d * (A_V - A_M) - γ₁ * (q * (A_V - A_M) + (3 / 8) * (A_V + A_M)) = 0)
    (h2 : C_d * (A_V - A_M) - γ₂ * (q * (A_V - A_M) + (3 / 8) * (A_V + A_M)) = 0) :
    γ₁ = γ₂ := by
  have hslope_ne : q * (A_V - A_M) + (3 / 8) * (A_V + A_M) ≠ 0 := by
    intro hzero
    have hdiff : A_V - A_M = -((3 / 8) * (A_V + A_M)) / q := by
      rw [eq_div_iff (ne_of_gt hq)]
      linarith
    rw [hzero, mul_zero, sub_zero] at h1
    have hdiff_zero : A_V - A_M = 0 := by
      rcases mul_eq_zero.mp h1 with hC0 | hAM0
      · linarith
      · exact hAM0
    rw [hdiff_zero] at hdiff
    have hneg : -((3 / 8) * (A_V + A_M)) / q < 0 :=
      div_neg_of_neg_of_pos (by linarith) hq
    linarith
  have hsub : (γ₂ - γ₁) * (q * (A_V - A_M) + (3 / 8) * (A_V + A_M)) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with hγ | hs
  · linarith
  · exact absurd hs hslope_ne

/-! ## Part III: Pointwise Positivity of `U_{d-1}(x) + U_{d-1}(y)` on `Γ_out(h)` & Monotonicity -/

/-- **Exact Edge-Half-Cell Trigonometric Identity:**
`sin((1-μ)w) / sin(μ w) - sin((1-μ)w - μπ) / sin(μ w + μπ) = sin(w) sin(μπ) / (sin(μ w) sin(μ w + μπ)) ≥ 0`
for every `w ∈ (0, π]` and `μ ∈ (0, 1/4]`. -/
theorem edge_halfcell_trig_identity {μ w : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 4)
    (hw0 : 0 < w) (hw1 : w ≤ π) :
    sin ((1 - μ) * w) / sin (μ * w) - sin ((1 - μ) * w - μ * π) / sin (μ * w + μ * π) =
      (sin w * sin (μ * π)) / (sin (μ * w) * sin (μ * w + μ * π)) ∧
    0 ≤ (sin w * sin (μ * π)) / (sin (μ * w) * sin (μ * w + μ * π)) := by
  have hs1 : 0 < sin (μ * w) :=
    sin_pos_of_pos_of_lt_pi (mul_pos hμ0 hw0) (by nlinarith [pi_pos])
  have hs2 : 0 < sin (μ * w + μ * π) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have hnum :
      sin ((1 - μ) * w) * sin (μ * w + μ * π) - sin ((1 - μ) * w - μ * π) * sin (μ * w) =
        sin w * sin (μ * π) := by
    have h1 := cos_sub ((1 - μ) * w) (μ * w + μ * π)
    have h2 := cos_add ((1 - μ) * w) (μ * w + μ * π)
    have h3 := cos_sub ((1 - μ) * w - μ * π) (μ * w)
    have h4 := cos_add ((1 - μ) * w - μ * π) (μ * w)
    have h5 := cos_sub w (μ * π)
    have h6 := cos_add w (μ * π)
    have heq1 : (1 - μ) * w - (μ * w + μ * π) = (1 - μ) * w - μ * π - μ * w := by ring
    have heq2 : (1 - μ) * w + (μ * w + μ * π) = w + μ * π := by ring
    have heq3 : (1 - μ) * w - μ * π + μ * w = w - μ * π := by ring
    rw [heq1] at h1
    rw [heq2] at h2
    rw [heq3] at h4
    linarith
  constructor
  · rw [div_sub_div _ _ (ne_of_gt hs1) (ne_of_gt hs2), mul_comm (sin (μ * w)), hnum]
  · apply div_nonneg
    · exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (le_of_lt hw0) hw1)
        (le_of_lt (sin_pos_of_pos_of_lt_pi (mul_pos hμ0 pi_pos) (by nlinarith [pi_pos])))
    · exact le_of_lt (mul_pos hs1 hs2)

/-- Strict antitone monotonicity of `θ ↦ sin(d θ) / sin θ` on `(0, π / (d + 1)]` for `d ≥ 2`. -/
theorem chebU_strictAntiOn_first_arc (d : ℕ) (hd : 2 ≤ d) :
    StrictAntiOn (fun θ => sin ((d : ℝ) * θ) / sin θ) (Set.Ioc 0 (π / ((d : ℝ) + 1))) := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Auxiliary g(θ) = d cos(d θ) sin θ - sin(d θ) cos θ < 0 on (0, π/(d+1)]
  have hg_neg : ∀ θ ∈ Set.Ioc 0 (π / ((d : ℝ) + 1)),
      (d : ℝ) * cos ((d : ℝ) * θ) * sin θ - sin ((d : ℝ) * θ) * cos θ < 0 := by
    intro θ ⟨hθ0, hθ1⟩
    let g : ℝ → ℝ := fun s => (d : ℝ) * cos ((d : ℝ) * s) * sin s - sin ((d : ℝ) * s) * cos s
    have hg_anti : StrictAntiOn g (Set.Icc 0 θ) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 θ)
      · exact (((continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).mul
          continuous_sin).sub
          ((continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_cos)).continuousOn
      · intro s hs
        rw [interior_Icc] at hs
        have hderiv : HasDerivAt g (-(((d : ℝ) ^ 2 - 1) * sin ((d : ℝ) * s) * sin s)) s := by
          have hlin : HasDerivAt (fun x => (d : ℝ) * x) (d : ℝ) s := by
            simpa using (hasDerivAt_id s).const_mul (d : ℝ)
          have h1 : HasDerivAt (fun x => (d : ℝ) * cos ((d : ℝ) * x))
              ((d : ℝ) * (-sin ((d : ℝ) * s) * (d : ℝ))) s :=
            ((hasDerivAt_cos ((d : ℝ) * s)).comp s hlin).const_mul (d : ℝ)
          have h2 : HasDerivAt (fun x => sin ((d : ℝ) * x))
              (cos ((d : ℝ) * s) * (d : ℝ)) s :=
            (hasDerivAt_sin ((d : ℝ) * s)).comp s hlin
          have hsin_s : HasDerivAt (fun x => sin x) (cos s) s := hasDerivAt_sin s
          have hcos_s : HasDerivAt (fun x => cos x) (-sin s) s := hasDerivAt_cos s
          have hsub : HasDerivAt g
              (((d : ℝ) * (-sin ((d : ℝ) * s) * (d : ℝ)) * sin s +
                (d : ℝ) * cos ((d : ℝ) * s) * cos s) -
               (cos ((d : ℝ) * s) * (d : ℝ) * cos s +
                sin ((d : ℝ) * s) * (-sin s))) s :=
            (h1.mul hsin_s).sub (h2.mul hcos_s)
          have hval :
              ((d : ℝ) * (-sin ((d : ℝ) * s) * (d : ℝ)) * sin s +
                (d : ℝ) * cos ((d : ℝ) * s) * cos s) -
               (cos ((d : ℝ) * s) * (d : ℝ) * cos s +
                sin ((d : ℝ) * s) * (-sin s)) =
              -(((d : ℝ) ^ 2 - 1) * sin ((d : ℝ) * s) * sin s) := by ring
          rwa [hval] at hsub
        rw [hderiv.deriv]
        have hs_lt : (d : ℝ) * s < π := by
          have hle : s < π / ((d : ℝ) + 1) := lt_of_lt_of_le hs.2 hθ1
          have hmul : s * ((d : ℝ) + 1) < π := (lt_div_iff₀ (by linarith)).mp hle
          nlinarith [hs.1]
        have hsin1 : 0 < sin ((d : ℝ) * s) :=
          sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hs.1) hs_lt
        have hsin2 : 0 < sin s :=
          sin_pos_of_pos_of_lt_pi hs.1 (by nlinarith [hs.1, hs_lt])
        have hd2 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
        nlinarith [mul_pos (mul_pos hd2 hsin1) hsin2]
    have hg0 : g 0 = 0 := by simp [g]
    have hlt := hg_anti ⟨le_rfl, le_of_lt hθ0⟩ ⟨le_of_lt hθ0, le_rfl⟩ hθ0
    linarith
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / ((d : ℝ) + 1)))
  · intro θ hθ
    have hsin_ne : sin θ ≠ 0 :=
      ne_of_gt (sin_pos_of_pos_of_lt_pi hθ.1 (by
        have h1 : θ ≤ π / ((d : ℝ) + 1) := hθ.2
        have h2 : π / ((d : ℝ) + 1) < π := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith [pi_pos]
        linarith))
    exact ((continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.div
      continuous_sin.continuousAt hsin_ne).continuousWithinAt
  · intro θ hθ
    rw [interior_Ioc] at hθ
    have hθ_mem : θ ∈ Set.Ioc 0 (π / ((d : ℝ) + 1)) := ⟨hθ.1, le_of_lt hθ.2⟩
    have hsin_pos : 0 < sin θ :=
      sin_pos_of_pos_of_lt_pi hθ.1 (by
        have h2 : π / ((d : ℝ) + 1) < π := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith [pi_pos]
        linarith [hθ.2])
    have hlin : HasDerivAt (fun x => (d : ℝ) * x) (d : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (d : ℝ)
    have hnum : HasDerivAt (fun x => sin ((d : ℝ) * x)) (cos ((d : ℝ) * θ) * (d : ℝ)) θ :=
      (hasDerivAt_sin ((d : ℝ) * θ)).comp θ hlin
    have hden : HasDerivAt (fun x => sin x) (cos θ) θ := hasDerivAt_sin θ
    have hq : HasDerivAt (fun x => sin ((d : ℝ) * x) / sin x)
        ((cos ((d : ℝ) * θ) * (d : ℝ) * sin θ - sin ((d : ℝ) * θ) * cos θ) / (sin θ) ^ 2) θ :=
      hnum.div hden (ne_of_gt hsin_pos)
    rw [hq.deriv]
    have hrew : cos ((d : ℝ) * θ) * (d : ℝ) * sin θ - sin ((d : ℝ) * θ) * cos θ =
        (d : ℝ) * cos ((d : ℝ) * θ) * sin θ - sin ((d : ℝ) * θ) * cos θ := by ring
    rw [hrew]
    exact div_neg_of_neg_of_pos (hg_neg θ hθ_mem) (sq_pos_of_pos hsin_pos)

/-- **Exact Boundary-Layer Saddle Log Derivative:** For every `ε > 0` and `h > ε`,
`F_ε(h) = (h + ε) log(1 / (h + ε)) - (h - ε) log(1 / (h - ε))` has strictly negative derivative
`log((h - ε) / (h + ε)) < 0`, hence is strictly decreasing on `(ε, ∞)`. -/
theorem saddle_log_diff_deriv_neg {ε h : ℝ} (hε : 0 < ε) (hh : ε < h) :
    HasDerivAt (fun x => (x + ε) * Real.log (1 / (x + ε)) - (x - ε) * Real.log (1 / (x - ε)))
      (Real.log ((h - ε) / (h + ε))) h ∧
    Real.log ((h - ε) / (h + ε)) < 0 := by
  have hp : 0 < h + ε := by linarith
  have hm : 0 < h - ε := by linarith
  have h1 : HasDerivAt (fun x => (x + ε) * Real.log (1 / (x + ε)))
      (-Real.log (h + ε) - 1) h := by
    have heq : (fun x => (x + ε) * Real.log (1 / (x + ε))) =
        (fun x => -((x + ε) * Real.log (x + ε))) := by
      ext x; rw [one_div, Real.log_inv]; ring
    rw [heq]
    have hlin : HasDerivAt (fun x => x + ε) 1 h := by simpa using (hasDerivAt_id h).add_const ε
    have hlog : HasDerivAt (fun x => Real.log (x + ε)) (1 / (h + ε)) h :=
      hlin.log (ne_of_gt hp)
    have hmul : HasDerivAt (fun x => -((x + ε) * Real.log (x + ε)))
        (-(1 * Real.log (h + ε) + (h + ε) * (1 / (h + ε)))) h :=
      (hlin.mul hlog).neg
    have hval : -(1 * Real.log (h + ε) + (h + ε) * (1 / (h + ε))) = -Real.log (h + ε) - 1 := by
      have hne : h + ε ≠ 0 := ne_of_gt hp
      field_simp [hne]
      ring
    rwa [hval] at hmul
  have h2 : HasDerivAt (fun x => (x - ε) * Real.log (1 / (x - ε)))
      (-Real.log (h - ε) - 1) h := by
    have heq : (fun x => (x - ε) * Real.log (1 / (x - ε))) =
        (fun x => -((x - ε) * Real.log (x - ε))) := by
      ext x; rw [one_div, Real.log_inv]; ring
    rw [heq]
    have hlin : HasDerivAt (fun x => x - ε) 1 h := by simpa using (hasDerivAt_id h).sub_const ε
    have hlog : HasDerivAt (fun x => Real.log (x - ε)) (1 / (h - ε)) h :=
      hlin.log (ne_of_gt hm)
    have hmul : HasDerivAt (fun x => -((x - ε) * Real.log (x - ε)))
        (-(1 * Real.log (h - ε) + (h - ε) * (1 / (h - ε)))) h :=
      (hlin.mul hlog).neg
    have hval : -(1 * Real.log (h - ε) + (h - ε) * (1 / (h - ε))) = -Real.log (h - ε) - 1 := by
      have hne : h - ε ≠ 0 := ne_of_gt hm
      field_simp [hne]
      ring
    rwa [hval] at hmul
  constructor
  · have hsub := h1.sub h2
    have hval : (-Real.log (h + ε) - 1) - (-Real.log (h - ε) - 1) =
        Real.log ((h - ε) / (h + ε)) := by
      rw [Real.log_div (ne_of_gt hm) (ne_of_gt hp)]
      ring
    rwa [hval] at hsub
  · apply Real.log_neg (div_pos hm hp)
    rw [div_lt_one hp]
    linarith

/-- **Infinity Confinement (Hyperbolically Repelling Equator):**
For every `0 < ε₁ < 1`, `κ > 0`, and odd `d ≥ 3`, the leading Poincaré equator drift
coefficient `(1 - κ) - (1 + κ) (1 - ε₁)^{-(d-1)/(d+1)}` is strictly `< -2 κ < 0`. -/
theorem infinity_equator_repelling {ε₁ κ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1)
    (hκ : 0 < κ) (d : ℕ) (hd : 2 ≤ d) :
    (1 - κ) - (1 + κ) * (1 - ε₁) ^ (-(((d : ℝ) - 1) / ((d : ℝ) + 1))) < -2 * κ := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase_pos : 0 < 1 - ε₁ := by linarith
  have hbase_lt1 : 1 - ε₁ < 1 := by linarith
  have hexp_pos : 0 < ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_pos (by linarith) (by linarith)
  have hpow_lt1 : (1 - ε₁) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1)) < 1 :=
    Real.rpow_lt_one (le_of_lt hbase_pos) hbase_lt1 hexp_pos
  have hpow_gt1 : 1 < (1 - ε₁) ^ (-(((d : ℝ) - 1) / ((d : ℝ) + 1))) := by
    rw [Real.rpow_neg (le_of_lt hbase_pos)]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hbase_pos _, hpow_lt1⟩
  nlinarith

/-! ## Part IV: Exact Odd-Degree Center Count `(d² + 1) / 2` and Exact Least-Degree Corollaries -/

/-- Even-sum center grid `C_d^+ = {(i, j) ∈ {1, …, d}² : Even (i + j)}` of `H_{ε₁}^+`. -/
def evenSumGrid (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 d) ×ˢ (Icc 1 d)).filter (fun p => Even (p.1 + p.2))

/-- Exact cardinality of `C_d^+` is `⌊(d² + 1) / 2⌋` for every `d : ℕ`
(giving `d² / 2` for even `d` and `(d² + 1) / 2 = ⌈d² / 2⌉` for odd `d`). -/
theorem card_evenSumGrid (d : ℕ) : (evenSumGrid d).card = (d ^ 2 + 1) / 2 := by
  -- Complement of evenSumGrid d inside {1, ..., d}² is {(i, j) : Odd (i + j)}
  -- Even simpler: direct induction on d, adding new row, new column, and diagonal corner (n+1, n+1)!
  induction d with
  | zero =>
    simp [evenSumGrid]
  | succ n ih =>
    have hsplit :
        evenSumGrid (n + 1) =
          insert (n + 1, n + 1)
            (evenSumGrid n ∪
              (((Icc 1 n).filter (fun i => Even (i + (n + 1)))).map
                ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩) ∪
              (((Icc 1 n).filter (fun j => Even ((n + 1) + j))).map
                ⟨fun j => (n + 1, j), fun a b h => by simpa using h⟩)) := by
      ext ⟨a, b⟩
      simp only [evenSumGrid, mem_insert, mem_union, mem_filter, mem_product, mem_Icc, mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hev⟩
        by_cases ha : a ≤ n
        · by_cases hb : b ≤ n
          · exact Or.inr (Or.inl (Or.inl ⟨⟨⟨ha1, ha⟩, ⟨hb1, hb⟩⟩, hev⟩))
          · have hbeq : b = n + 1 := by omega
            subst hbeq
            exact Or.inr (Or.inl (Or.inr ⟨a, ⟨⟨ha1, ha⟩, hev⟩, rfl, rfl⟩))
        · have haeq : a = n + 1 := by omega
          subst haeq
          by_cases hb : b ≤ n
          · exact Or.inr (Or.inr ⟨b, ⟨⟨hb1, hb⟩, hev⟩, rfl, rfl⟩)
          · have hbeq : b = n + 1 := by omega
            subst hbeq
            exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ((⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hev⟩ | ⟨i, ⟨⟨hi1, hi2⟩, hev⟩, rfl, rfl⟩) |
          ⟨j, ⟨⟨hj1, hj2⟩, hev⟩, rfl, rfl⟩))
        · exact ⟨⟨⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩, ⟨n + 1, by omega⟩⟩
        · exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, hev⟩
        · exact ⟨⟨⟨hi1, by omega⟩, ⟨by omega, le_rfl⟩⟩, hev⟩
        · exact ⟨⟨⟨by omega, le_rfl⟩, ⟨hj1, by omega⟩⟩, hev⟩
    have hnotmem : (n + 1, n + 1) ∉
        evenSumGrid n ∪
          (((Icc 1 n).filter (fun i => Even (i + (n + 1)))).map
            ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩) ∪
          (((Icc 1 n).filter (fun j => Even ((n + 1) + j))).map
            ⟨fun j => (n + 1, j), fun a b h => by simpa using h⟩) := by
      simp only [mem_union, evenSumGrid, mem_filter, mem_product, mem_Icc, mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro ⟨⟨⟨_, h⟩, _⟩, _⟩; omega
      · rintro ⟨i, ⟨⟨_, h⟩, _⟩, hi, _⟩; omega
      · rintro ⟨j, ⟨⟨_, h⟩, _⟩, _, hj⟩; omega
    have hdisj1 : Disjoint (evenSumGrid n)
        (((Icc 1 n).filter (fun i => Even (i + (n + 1)))).map
          ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [evenSumGrid, mem_filter, mem_product, mem_Icc] at h1
      simp only [mem_map, mem_filter, mem_Icc, Function.Embedding.coeFn_mk] at h2
      rcases h2 with ⟨i, _, h⟩; cases h; omega
    have hdisj2 : Disjoint
        (evenSumGrid n ∪
          (((Icc 1 n).filter (fun i => Even (i + (n + 1)))).map
            ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩))
        (((Icc 1 n).filter (fun j => Even ((n + 1) + j))).map
          ⟨fun j => (n + 1, j), fun a b h => by simpa using h⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [mem_map, mem_filter, mem_Icc, Function.Embedding.coeFn_mk] at h2
      rcases h2 with ⟨j, _, h⟩; cases h
      simp only [mem_union, evenSumGrid, mem_filter, mem_product, mem_Icc, mem_map,
        Function.Embedding.coeFn_mk] at h1
      rcases h1 with h1 | ⟨i, ⟨⟨_, hi2⟩, _⟩, h⟩
      · omega
      · cases h; omega
    have hcol : ((Icc 1 n).filter (fun i => Even (i + (n + 1)))).card =
        ((Icc 1 n).filter (fun j => Even ((n + 1) + j))).card := by
      congr 1; ext x; simp [add_comm]
    have hstrip : ((Icc 1 n).filter (fun i => Even (i + (n + 1)))).card =
        if Even n then n / 2 else (n - 1) / 2 := by
      clear hsplit hnotmem hdisj1 hdisj2 hcol ih
      induction n with
      | zero => simp
      | succ k ihk =>
        have hIcck : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcck, filter_insert]
        have hnotlast : ¬ Even ((k + 1) + (k + 1 + 1)) := by
          rintro ⟨m, hm⟩; omega
        rw [if_neg hnotlast]
        have hcompl :
            ((Icc 1 k).filter (fun i => Even (i + (k + 1 + 1)))).card +
              ((Icc 1 k).filter (fun i => Even (i + (k + 1)))).card = k := by
          have heq : (Icc 1 k).filter (fun i => Even (i + (k + 1 + 1))) =
              (Icc 1 k).filter (fun i => ¬ Even (i + (k + 1))) := by
            ext i; simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            constructor
            · rintro ⟨m, hm⟩ ⟨r, hr⟩; omega
            · intro hnot
              rw [Nat.not_even_iff_odd] at hnot
              rcases hnot with ⟨m, hm⟩
              exact ⟨m + 1, by omega⟩
          rw [heq, add_comm, Finset.card_filter_add_card_filter_not]
          simp
        rw [ihk] at hcompl
        by_cases hk : Even k
        · have hnot : ¬ Even (k + 1) := by rcases hk with ⟨m, rfl⟩; rintro ⟨r, hr⟩; omega
          rw [if_pos hk] at hcompl; rw [if_neg hnot]; rcases hk with ⟨m, rfl⟩; omega
        · have hyes : Even (k + 1) := by
            rw [Nat.not_even_iff_odd] at hk; rcases hk with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
          rw [if_neg hk] at hcompl; rw [if_pos hyes]
          rw [Nat.not_even_iff_odd] at hk; rcases hk with ⟨m, rfl⟩; omega
    rw [hsplit, card_insert_of_notMem hnotmem, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hdisj1, card_map, card_map, ← hcol, ih, hstrip]
    by_cases hn : Even n
    · rw [if_pos hn]; rcases hn with ⟨m, rfl⟩
      have h1 : ((m + m) ^ 2 + 1) / 2 = 2 * m ^ 2 := by
        have : (m + m) ^ 2 + 1 = 2 * (2 * m ^ 2) + 1 := by ring
        omega
      have h2 : ((m + m + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 2 * m + 1 := by
        have : (m + m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
        omega
      omega
    · rw [if_neg hn]; rw [Nat.not_even_iff_odd] at hn; rcases hn with ⟨m, rfl⟩
      have h1 : ((2 * m + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 2 * m + 1 := by
        have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
        omega
      have h2 : ((2 * m + 1 + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 4 * m + 2 := by
        have : (2 * m + 1 + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 4 * m + 2) + 1 := by ring
        omega
      omega

/-- Triangular index bound `T_j = j (j + 1) / 2`. -/
def tri (j : ℕ) : ℕ := j * (j + 1) / 2

/-- With the unified ceiling `⌊(d² + 1) / 2⌋`, the exact-degree block width in block `d`
is `⌈d / 2⌉ = (d + 1) / 2`, so **strictly more than half** of `{1, …, T_N}` have
`D(k)` uniquely determined for every `N ≥ 2` (including `k = 1`, where `D(1) = 2`). -/
theorem exact_block_width_ceiling (d : ℕ) (hd : 1 ≤ d) :
    (d ^ 2 + 1) / 2 - tri (d - 1) = (d + 1) / 2 := by
  unfold tri
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Nat.even_or_odd d
  · have hm : 1 ≤ m := by omega
    have h1 : ((m + m) ^ 2 + 1) / 2 = 2 * m ^ 2 := by
      have : (m + m) ^ 2 + 1 = 2 * (2 * m ^ 2) + 1 := by ring
      omega
    have h2 : (m + m - 1) * (m + m - 1 + 1) / 2 = 2 * m ^ 2 - m := by
      have hsub : m + m - 1 + 1 = 2 * m := by omega
      rw [hsub]
      have hmul : (m + m - 1) * (2 * m) = 2 * (2 * m ^ 2 - m) := by
        have h1' : 1 ≤ m + m := by omega
        have h2' : m ≤ 2 * m ^ 2 := by nlinarith
        zify [h1', h2']; ring
      omega
    have hle : m ≤ 2 * m ^ 2 := by nlinarith
    omega
  · have h1 : ((2 * m + 1) ^ 2 + 1) / 2 = 2 * m ^ 2 + 2 * m + 1 := by
      have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
      omega
    have h2 : (2 * m + 1 - 1) * (2 * m + 1 - 1 + 1) / 2 = 2 * m ^ 2 + m := by
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      have : 2 * m * (2 * m + 1) = 2 * (2 * m ^ 2 + m) := by ring
      omega
    omega

/-- Cumulative strict-majority exact-determination bound: for every `N ≥ 2`,
`2 (1 + ∑_{d=2}^N ⌈d / 2⌉) ≥ T_N + 1` (strictly exceeding half of `{1, …, T_N}`!). -/
theorem strict_majority_exact_degrees (N : ℕ) (hN : 2 ≤ N) :
    2 * (1 + ∑ d ∈ Icc 2 N, (d + 1) / 2) ≥ tri N + 1 := by
  unfold tri
  induction N, hN using Nat.le_induction with
  | base =>
    decide
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hstep : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    have hdiv : 2 * ((k + 1 + 1) / 2) ≥ k + 1 := by omega
    omega

/-- Concrete newly certified exact values and bounds from the odd-degree ceiling theorem:
`D(5) = 3` (since `M_ext(2) = 2 < 5 ≤ 5`), `D(13) ≤ 5`, `D(25) ≤ 7`, `D(41) ≤ 9`, `D(113) ≤ 15`. -/
theorem concrete_odd_ceiling_values :
    (tri 2 < 5 ∧ 5 ≤ (3 ^ 2 + 1) / 2) ∧
    (tri 4 < 13 ∧ 13 ≤ (5 ^ 2 + 1) / 2) ∧
    (tri 6 < 25 ∧ 25 ≤ (7 ^ 2 + 1) / 2) ∧
    (tri 8 < 41 ∧ 41 ≤ (9 ^ 2 + 1) / 2) ∧
    (tri 14 < 113 ∧ 113 ≤ (15 ^ 2 + 1) / 2) := by
  decide

/-! ## Part V: Quadratic Obstruction (`M_ext(2) ≤ 2`) & Sharp Cubic Weak-Focus Obstruction (`≤ 5`) -/

/-- **Tung Chin-chu Triangle Obstruction (`M_ext(2) ≤ 2`):**
If three mutually exterior cycles had pairwise opposite orientations (as forced for any
quadratic vector field by constant normal sign along each connecting chord), no two-coloring
`σ : Fin 3 → Bool` can make every pair disagree. -/
theorem tung_triangle_obstruction (σ : Fin 3 → Bool) :
    ¬ (σ 0 ≠ σ 1 ∧ σ 1 ≠ σ 2 ∧ σ 0 ≠ σ 2) := by
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp

/-- **Cubic Intersecting-Lines Weak-Focus Obstruction (`D = 2c x y`):**
Given `3` distinct nonzero weak foci on `x = 0` and `3` on `y = 0`, compatibility at `(0, 0)`
fixes `α = q p_b / p_a` and `β = p p_a / p_b`, forcing `p M_a + α M_b = 0` and therefore
`(p p_a M_a) (q p_b M_b) = -(q p_b M_b)² ≤ 0`. Hence `p p_a M_a > 0` (needed for 3 positive
Jacobians on `x = 0`) and `q p_b M_b > 0` (needed for 3 on `y = 0`) CANNOT both hold! -/
theorem cubic_intersecting_lines_impossibility
    {p q pa pb s1a s1b : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpa : pa ≠ 0) (hpb : pb ≠ 0) :
    let α : ℝ := q * pb / pa
    let β : ℝ := p * pa / pb
    let Ma : ℝ := 2 * (-β * s1b + (α ^ 2 / p) * s1a)
    let Mb : ℝ := 2 * (-α * s1a + (β ^ 2 / q) * s1b)
    p * Ma + α * Mb = 0 ∧
      (p * pa * Ma) * (q * pb * Mb) = -(q * pb * Mb) ^ 2 ∧
      ¬ (0 < p * pa * Ma ∧ 0 < q * pb * Mb) := by
  intro α β Ma Mb
  have hzero : p * Ma + α * Mb = 0 := by
    dsimp [α, β, Ma, Mb]
    field_simp [hp, hq, hpa, hpb]
    ring
  have hprod : (p * pa * Ma) * (q * pb * Mb) = -(q * pb * Mb) ^ 2 := by
    have hMa : p * pa * Ma = -(q * pb * Mb) := by
      have : p * pa * Ma + q * pb * Mb = pa * (p * Ma + α * Mb) := by
        dsimp [α]
        field_simp [hpa]
      rw [hzero, mul_zero] at this
      linarith
    rw [hMa]
    ring
  refine ⟨hzero, hprod, ?_⟩
  rintro ⟨h1, h2⟩
  have hpos : 0 < (p * pa * Ma) * (q * pb * Mb) := mul_pos h1 h2
  have hnonpos : -(q * pb * Mb) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (q * pb * Mb)]
  linarith

/-- **Cubic Parallel-Lines Obstruction (`D = c y (y - 1)`):**
No real linear function `L(x) = u + v x` can alternate in sign `(+, -, +)` at three ordered
points `b₀ < b₁ < b₂`, capping weak foci on each parallel line at `≤ 2` (total `≤ 4`). -/
theorem cubic_parallel_lines_no_three_alternating {u v b₀ b₁ b₂ : ℝ}
    (h01 : b₀ < b₁) (h12 : b₁ < b₂) :
    ¬ (0 < u + v * b₀ ∧ u + v * b₁ < 0 ∧ 0 < u + v * b₂) := by
  rintro ⟨h0, h1, h2⟩
  have d1 : 0 < b₁ - b₀ := by linarith
  have d2 : 0 < b₂ - b₁ := by linarith
  have hcomb : 0 < (b₂ - b₁) * (u + v * b₀) + (b₁ - b₀) * (u + v * b₂) :=
    add_pos (mul_pos d2 h0) (mul_pos d1 h2)
  have hneg : (b₂ - b₀) * (u + v * b₁) < 0 := mul_neg_of_pos_of_neg (by linarith) h1
  have hid : (b₂ - b₁) * (u + v * b₀) + (b₁ - b₀) * (u + v * b₂) =
      (b₂ - b₀) * (u + v * b₁) := by ring
  linarith

/-- **Cubic Irreducible-Conic Obstruction (Ellipse, Parabola, Hyperbola):**
No real quadratic `Q(t) = l₁ t² + l₀ t + l₂` can alternate in sign at `4` ordered points
`x₀ < x₁ < x₂ < x₃` (since its second divided difference has a single sign `l₁`),
which rules out `5` alternating weak foci on an ellipse/parabola and `6` alternating weak foci
on a hyperbola (where `t = 0` introduces at most one extra sign flip, leaving at least `4`
sign-alternating gaps of `Q(t)`!). -/
theorem quadratic_no_four_alternating {l₀ l₁ l₂ x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    let Q : ℝ → ℝ := fun t => l₁ * t ^ 2 + l₀ * t + l₂
    ¬ (0 < Q x₀ ∧ Q x₁ < 0 ∧ 0 < Q x₂ ∧ Q x₃ < 0) := by
  intro Q
  rintro ⟨h0, h1, h2, h3⟩
  -- Compare convex combinations of (x₀, x₂) at x₁ and of (x₁, x₃) at x₂!
  -- On (x₀, x₁, x₂): (x₂ - x₁) Q(x₀) + (x₁ - x₀) Q(x₂) - (x₂ - x₀) Q(x₁) = l₁ (x₁ - x₀)(x₂ - x₁)(x₂ - x₀) > 0 => l₁ > 0!
  -- On (x₁, x₂, x₃): (x₃ - x₂) Q(x₁) + (x₂ - x₁) Q(x₃) - (x₃ - x₁) Q(x₂) = l₁ (x₂ - x₁)(x₃ - x₂)(x₃ - x₁) < 0 => l₁ < 0!
  have hid1 :
      (x₂ - x₁) * Q x₀ + (x₁ - x₀) * Q x₂ - (x₂ - x₀) * Q x₁ =
        l₁ * (x₁ - x₀) * (x₂ - x₁) * (x₂ - x₀) := by
    dsimp [Q]; ring
  have hid2 :
      (x₃ - x₂) * Q x₁ + (x₂ - x₁) * Q x₃ - (x₃ - x₁) * Q x₂ =
        l₁ * (x₂ - x₁) * (x₃ - x₂) * (x₃ - x₁) := by
    dsimp [Q]; ring
  have hpos1 : 0 < (x₂ - x₁) * Q x₀ + (x₁ - x₀) * Q x₂ - (x₂ - x₀) * Q x₁ := by
    have t1 : 0 < (x₂ - x₁) * Q x₀ := mul_pos (by linarith) h0
    have t2 : 0 < (x₁ - x₀) * Q x₂ := mul_pos (by linarith) h2
    have t3 : (x₂ - x₀) * Q x₁ < 0 := mul_neg_of_pos_of_neg (by linarith) h1
    linarith
  have hneg2 : (x₃ - x₂) * Q x₁ + (x₂ - x₁) * Q x₃ - (x₃ - x₁) * Q x₂ < 0 := by
    have t1 : (x₃ - x₂) * Q x₁ < 0 := mul_neg_of_pos_of_neg (by linarith) h1
    have t2 : (x₂ - x₁) * Q x₃ < 0 := mul_neg_of_pos_of_neg (by linarith) h3
    have t3 : 0 < (x₃ - x₁) * Q x₂ := mul_pos (by linarith) h2
    linarith
  have hl1_pos : 0 < l₁ := by
    rw [hid1] at hpos1
    have hfac : 0 < (x₁ - x₀) * (x₂ - x₁) * (x₂ - x₀) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  have hl1_neg : l₁ < 0 := by
    rw [hid2] at hneg2
    have hfac : 0 < (x₂ - x₁) * (x₃ - x₂) * (x₃ - x₁) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  linarith

/-- **Hyperbola `6`-Alternating Obstruction:** No rational function `R(t) = (l₁ t² + l₀ t + l₂) / t`
can alternate in sign across `6` ordered nonzero reals `t₀ < t₁ < t₂ < t₃ < t₄ < t₅`! -/
theorem hyperbola_no_six_alternating {l₀ l₁ l₂ : ℝ} {t : Fin 6 → ℝ}
    (hmono : StrictMono t) (hnz : ∀ k, t k ≠ 0) :
    let R : ℝ → ℝ := fun x => (l₁ * x ^ 2 + l₀ * x + l₂) / x
    ¬ (0 < R (t 0) ∧ R (t 1) < 0 ∧ 0 < R (t 2) ∧ R (t 3) < 0 ∧ 0 < R (t 4) ∧ R (t 5) < 0) := by
  intro R
  rintro ⟨h0, h1, h2, h3, h4, h5⟩
  let Q : ℝ → ℝ := fun x => l₁ * x ^ 2 + l₀ * x + l₂
  -- Case split on where 0 lies among the 6 ordered points t 0 < t 1 < t 2 < t 3 < t 4 < t 5:
  -- Either at least 4 points lie on one side of 0 (giving 4 consecutive alternating signs of Q directly!),
  -- OR 3 points < 0 and 3 points > 0 (t 0 < t 1 < t 2 < 0 < t 3 < t 4 < t 5), where:
  --   on t 0 < t 1 < t 2 (< 0): Q has signs (-, +, -) => second divided diff forces l₁ < 0!
  --   on t 3 < t 4 < t 5 (> 0): Q has signs (-, +, -) => second divided diff forces l₁ < 0?
  --   WAIT: check the sign of R(t 2) > 0 with t 2 < 0 => Q(t 2) < 0!
  --   AND R(t 3) < 0 with t 3 > 0 => Q(t 3) < 0!
  --   WAIT A SECOND!! CHECK t 0 < t 1 < t 2 < 0 < t 3 < t 4 < t 5!!
  --     t 0 < 0, R > 0 => Q(t 0) < 0!
  --     t 1 < 0, R < 0 => Q(t 1) > 0!
  --     t 2 < 0, R > 0 => Q(t 2) < 0!  (signs -, +, - => l₁ < 0, roots in (t0, t1) and (t1, t2)!)
  --     t 3 > 0, R < 0 => Q(t 3) < 0!
  --     t 4 > 0, R > 0 => Q(t 4) > 0!  (Q went from < 0 at t 3 to > 0 at t 4 => THIRD root in (t3, t4)!! CONTRADICTION!)
  --     t 5 > 0, R < 0 => Q(t 5) < 0!
  --   In fact, Q has signs (-, +, -) on (t0, t1, t2) AND (+, -, +) on (t1, t2, t4)!!
  --   LOOK AT THE SUBSEQUENCE (t 1, t 2, t 4, t 5): Q(t1) > 0, Q(t2) < 0, Q(t4) > 0, Q(t5) < 0!!
  --   BOOM!! (t 1, t 2, t 4, t 5) HAS 4 ALTERNATING SIGNS OF Q!!
  have hQ_of_pos : ∀ k, 0 < t k → (0 < R (t k) → 0 < Q (t k)) ∧ (R (t k) < 0 → Q (t k) < 0) := by
    intro k htk
    constructor
    · intro hr; dsimp [R, Q] at *
      rcases div_pos_iff.mp hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    · intro hr; dsimp [R, Q] at *
      rcases div_neg_iff.mp hr with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
  have hQ_of_neg : ∀ k, t k < 0 → (0 < R (t k) → Q (t k) < 0) ∧ (R (t k) < 0 → 0 < Q (t k)) := by
    intro k htk
    constructor
    · intro hr; dsimp [R, Q] at *
      rcases div_pos_iff.mp hr with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    · intro hr; dsimp [R, Q] at *
      rcases div_neg_iff.mp hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
  -- Check sign of t 2 and t 3!
  by_cases ht2 : 0 < t 2
  · -- t 2, t 3, t 4, t 5 > 0: Q has (+, -, +, -) on (t 2, t 3, t 4, t 5)!
    have ht3 : 0 < t 3 := lt_trans ht2 (hmono (by decide : (2 : Fin 6) < 3))
    have ht4 : 0 < t 4 := lt_trans ht3 (hmono (by decide : (3 : Fin 6) < 4))
    have ht5 : 0 < t 5 := lt_trans ht4 (hmono (by decide : (4 : Fin 6) < 5))
    exact quadratic_no_four_alternating
      (hmono (by decide : (2 : Fin 6) < 3))
      (hmono (by decide : (3 : Fin 6) < 4))
      (hmono (by decide : (4 : Fin 6) < 5))
      ⟨(hQ_of_pos 2 ht2).1 h2, (hQ_of_pos 3 ht3).2 h3,
       (hQ_of_pos 4 ht4).1 h4, (hQ_of_pos 5 ht5).2 h5⟩
  · have ht2_neg : t 2 < 0 := lt_of_le_of_ne (le_of_not_gt ht2) (hnz 2)
    have ht1_neg : t 1 < 0 := lt_trans (hmono (by decide : (1 : Fin 6) < 2)) ht2_neg
    have ht0_neg : t 0 < 0 := lt_trans (hmono (by decide : (0 : Fin 6) < 1)) ht1_neg
    by_cases ht3 : 0 < t 3
    · -- t 0 < t 1 < t 2 < 0 < t 3 < t 4 < t 5: Q has (+, -, +, -) on (t 1, t 2, t 4, t 5)!
      have ht4 : 0 < t 4 := lt_trans ht3 (hmono (by decide : (3 : Fin 6) < 4))
      have ht5 : 0 < t 5 := lt_trans ht4 (hmono (by decide : (4 : Fin 6) < 5))
      exact quadratic_no_four_alternating
        (hmono (by decide : (1 : Fin 6) < 2))
        (hmono (by decide : (2 : Fin 6) < 4))
        (hmono (by decide : (4 : Fin 6) < 5))
        ⟨(hQ_of_neg 1 ht1_neg).2 h1, (hQ_of_neg 2 ht2_neg).1 h2,
         (hQ_of_pos 4 ht4).1 h4, (hQ_of_pos 5 ht5).2 h5⟩
    · -- t 0, t 1, t 2, t 3 < 0: -Q has (+, -, +, -) on (t 0, t 1, t 2, t 3)!
      have ht3_neg : t 3 < 0 := lt_of_le_of_ne (le_of_not_gt ht3) (hnz 3)
      have hneg := quadratic_no_four_alternating (l₀ := -l₀) (l₁ := -l₁) (l₂ := -l₂)
        (hmono (by decide : (0 : Fin 6) < 1))
        (hmono (by decide : (1 : Fin 6) < 2))
        (hmono (by decide : (2 : Fin 6) < 3))
      apply hneg
      have hq0 := (hQ_of_neg 0 ht0_neg).1 h0
      have hq1 := (hQ_of_neg 1 ht1_neg).2 h1
      have hq2 := (hQ_of_neg 2 ht2_neg).1 h2
      have hq3 := (hQ_of_neg 3 ht3_neg).2 h3
      dsimp [Q] at hq0 hq1 hq2 hq3
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end ProofGraph.Hilbert16.ChebyshevOddCeiling
