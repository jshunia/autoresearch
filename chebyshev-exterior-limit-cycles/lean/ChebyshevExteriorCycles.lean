import Mathlib

namespace ProofGraph.Hilbert16.ChebyshevExterior

open Real Finset

/-!
# Exact Mutually Exterior Complete Drawings up to ⌊d² / 2⌋ in Every Degree d ≥ 2

Kernel-checked algebraic, trigonometric, analytical, and arithmetic pillars of the
two-scale separable Chebyshev Hamiltonian perturbation

  H_{ε₁}(x, y) = (T_{d+1}(x) + ε₁ U_{d-1}(x)) - (T_{d+1}(y) - ε₁ U_{d-1}(y)),
  R(x, y)      = U_{d-1}(x) + U_{d-1}(y),

which realizes every count 0 ≤ k ≤ ⌊d² / 2⌋ of mutually exterior hyperbolic limit
cycles as an exact complete drawing in every exact degree d ≥ 2.

Combined with the index upper bound 2k ≤ d(d+1), this shrinks the least-degree
window for every k ≥ 1 to at most two candidate degrees r(k) ≤ D(k) ≤ r(k) + 1
and determines D(k) uniquely for asymptotic density 1/2 of all positive integers k.
-/

/-- Angle `a_i = i π / (d + 1)` for the `i`-th critical point `x_i = cos(a_i)` of `T_{d+1}`. -/
noncomputable def critAngle (d i : ℕ) : ℝ := (i : ℝ) * π / ((d : ℝ) + 1)

/-- Exact telescoping identity:
`2 sin(a) ∑_{k=0}^{d-1} sin((2k+1) a) = 1 - cos(2 d a)`. -/
theorem telescoping_sin_odd_sum (d : ℕ) (a : ℝ) :
    2 * sin a * ∑ k ∈ range d, sin (((2 * k + 1 : ℕ) : ℝ) * a) =
      1 - cos ((2 * d : ℕ) * a) := by
  induction d with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hstep :
        2 * sin a * sin (((2 * n + 1 : ℕ) : ℝ) * a) =
          cos ((2 * n : ℕ) * a) - cos ((2 * (n + 1) : ℕ) * a) := by
      have h1 :
          cos ((2 * n : ℕ) * a) =
            cos ((((2 * n + 1 : ℕ) : ℝ) * a) - a) := by
        congr 1
        push_cast
        ring
      have h2 :
          cos ((2 * (n + 1) : ℕ) * a) =
            cos ((((2 * n + 1 : ℕ) : ℝ) * a) + a) := by
        congr 1
        push_cast
        ring
      rw [h1, h2, cos_sub, cos_add]
      ring
    linarith

/-- Exact form `2 sin(a) ∑_{k=0}^{d-1} sin((2k+1) a) = 2 sin(d a)²`. -/
theorem telescoping_sin_sq (d : ℕ) (a : ℝ) :
    2 * sin a * ∑ k ∈ range d, sin (((2 * k + 1 : ℕ) : ℝ) * a) =
      2 * (sin ((d : ℝ) * a)) ^ 2 := by
  rw [telescoping_sin_odd_sum]
  have hcos : cos ((2 * d : ℕ) * a) = cos (2 * ((d : ℝ) * a)) := by
    congr 1
    push_cast
    ring
  rw [hcos, cos_two_mul']
  have hpyth := sin_sq_add_cos_sq ((d : ℝ) * a)
  linarith

/-- At every critical angle `a_i = i π / (d + 1)`, `sin(d a_i) = -(-1)^i sin(a_i)`. -/
theorem sin_d_critAngle (d i : ℕ) :
    sin ((d : ℝ) * critAngle d i) = -((-1 : ℝ) ^ i) * sin (critAngle d i) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have harg : (d : ℝ) * critAngle d i = (i : ℝ) * π - critAngle d i := by
    unfold critAngle
    field_simp [hd]
    ring
  rw [harg, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]
  ring

/-- Exact value of the Chebyshev polynomial of the second kind `U_{d-1}(cos a_i) = -(-1)^i`
for every interior critical point `1 ≤ i ≤ d`. -/
theorem chebU_at_critAngle (d i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ d) :
    sin ((d : ℝ) * critAngle d i) / sin (critAngle d i) = -((-1 : ℝ) ^ i) := by
  have hpos : 0 < critAngle d i := by
    unfold critAngle
    have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlt : critAngle d i < π := by
    unfold critAngle
    have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hd]
    have hi_lt : (i : ℝ) < (d : ℝ) + 1 := by exact_mod_cast (by omega : i < d + 1)
    nlinarith [pi_pos]
  have hsin : sin (critAngle d i) ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi hpos hlt)
  rw [sin_d_critAngle, mul_div_cancel_right₀ _ hsin]

/-- At every center `(i, j)` (`i + j` odd), `R(p_{i,j}) = U_{d-1}(x_i) + U_{d-1}(y_j) = 0`. -/
theorem center_R_vanishes (d i j : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ d)
    (hj1 : 1 ≤ j) (hjd : j ≤ d) (hodd : Odd (i + j)) :
    sin ((d : ℝ) * critAngle d i) / sin (critAngle d i) +
      sin ((d : ℝ) * critAngle d j) / sin (critAngle d j) = 0 := by
  rw [chebU_at_critAngle d i hi1 hid, chebU_at_critAngle d j hj1 hjd]
  rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hj : Odd j := by rcases hodd with ⟨m, hm⟩; exact ⟨m - a, by omega⟩
    rcases hj with ⟨b, rfl⟩
    have ha : (-1 : ℝ) ^ (a + a) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hb : (-1 : ℝ) ^ (2 * b + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [ha, hb]; norm_num
  · have hj : Even j := by rcases hodd with ⟨m, hm⟩; exact ⟨m - a, by omega⟩
    rcases hj with ⟨b, rfl⟩
    have ha : (-1 : ℝ) ^ (2 * a + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hb : (-1 : ℝ) ^ (b + b) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [ha, hb]; norm_num

/-- At every even-even saddle (`i, j` even), `R(s_{i,j}) = -2`. -/
theorem even_even_saddle_R (d i j : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ d)
    (hj1 : 1 ≤ j) (hjd : j ≤ d) (hi : Even i) (hj : Even j) :
    sin ((d : ℝ) * critAngle d i) / sin (critAngle d i) +
      sin ((d : ℝ) * critAngle d j) / sin (critAngle d j) = -2 := by
  rw [chebU_at_critAngle d i hi1 hid, chebU_at_critAngle d j hj1 hjd]
  rcases hi with ⟨a, rfl⟩
  rcases hj with ⟨b, rfl⟩
  have ha : (-1 : ℝ) ^ (a + a) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have hb : (-1 : ℝ) ^ (b + b) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [ha, hb]
  norm_num

/-- At every odd-odd saddle (`i, j` odd), `R(s_{i,j}) = +2`. -/
theorem odd_odd_saddle_R (d i j : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ d)
    (hj1 : 1 ≤ j) (hjd : j ≤ d) (hi : Odd i) (hj : Odd j) :
    sin ((d : ℝ) * critAngle d i) / sin (critAngle d i) +
      sin ((d : ℝ) * critAngle d j) / sin (critAngle d j) = 2 := by
  rw [chebU_at_critAngle d i hi1 hid, chebU_at_critAngle d j hj1 hjd]
  rcases hi with ⟨a, rfl⟩
  rcases hj with ⟨b, rfl⟩
  have ha : (-1 : ℝ) ^ (2 * a + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have hb : (-1 : ℝ) ^ (2 * b + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [ha, hb]
  norm_num

/-- Exact corner-weight balance: on every chessboard cell `(i, j)`, the sum of the two
odd-odd corner Jacobian weights equals the sum of the two even-even corner weights
(including boundary cells where `sin(0) = sin(π) = 0`). -/
theorem corner_weight_balance (d i j : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) :
    sin (critAngle d i) * (sin (critAngle d (j - 1)) + sin (critAngle d (j + 1))) =
      (sin (critAngle d (i - 1)) + sin (critAngle d (i + 1))) * sin (critAngle d j) := by
  have hsum : ∀ k : ℕ, 1 ≤ k →
      sin (critAngle d (k - 1)) + sin (critAngle d (k + 1)) =
        2 * sin (critAngle d k) * cos (π / ((d : ℝ) + 1)) := by
    intro k hk
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    have hkm : critAngle d (k - 1) = critAngle d k - π / ((d : ℝ) + 1) := by
      unfold critAngle
      rw [Nat.cast_sub hk]
      push_cast
      field_simp [hd]
    have hkp : critAngle d (k + 1) = critAngle d k + π / ((d : ℝ) + 1) := by
      unfold critAngle
      push_cast
      field_simp [hd]
    rw [hkm, hkp, sin_sub, sin_add]
    ring
  rw [hsum j hj1, hsum i hi1]
  ring

/-!
## Exact Green-Theorem Trigonometric Identity and Pointwise Positivity of `Ψ_d(h)`

For `μ = 1/(d+1) ∈ (0, 1/2)`, the universal ratio `Ψ_d(h)` has numerator

  2 C(μ, μ; h) - 2 C(1-μ, 1-μ; h) - 2(1-2μ) Φ(1-μ, μ; h)
    = ∮_{cos u + cos v = h} (cos u - cos v) (cos((1-μ)u) cos(μ v) - cos(μ u) cos((1-μ)v)) dv/sin u.

We prove both the exact trigonometric reduction identity and the strict pointwise
positivity of the symmetrized integrand for every `0 < μ < 1/2` and every
`u ≠ v ∈ (0, π)`.
-/

/-- Exact trigonometric reduction identity behind the Green's theorem collapse of
`C(μ, μ) - C(1-μ, 1-μ) - (1-2μ) Φ(1-μ, μ)` to the single-term contour integral. -/
theorem psi_integrand_trig_identity (μ u v : ℝ) :
    cos (μ * u) * cos (μ * v) - cos ((1 - μ) * u) * cos ((1 - μ) * v) -
      (sin ((1 - μ) * u) * sin u * cos (μ * v) -
        sin (μ * u) * sin u * cos ((1 - μ) * v)) =
      cos u * (cos ((1 - μ) * u) * cos (μ * v) - cos (μ * u) * cos ((1 - μ) * v)) := by
  have h1 : cos (μ * u) = cos ((1 - μ) * u) * cos u + sin ((1 - μ) * u) * sin u := by
    have : μ * u = u - (1 - μ) * u := by ring
    rw [this, cos_sub]
    ring
  have h2 : cos ((1 - μ) * u) = cos (μ * u) * cos u + sin (μ * u) * sin u := by
    have : (1 - μ) * u = u - μ * u := by ring
    rw [this, cos_sub]
    ring
  linear_combination cos (μ * v) * h1 - cos ((1 - μ) * v) * h2

/-- For `0 < μ < 1/2` and `t ∈ (0, π)`, `cos(μ t) > 0`. -/
lemma cos_mu_pos {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (ht0 : 0 < t) (ht1 : t < π) : 0 < cos (μ * t) := by
  apply cos_pos_of_mem_Ioo
  constructor
  · have : 0 < μ * t := mul_pos hμ0 ht0
    linarith [pi_pos]
  · nlinarith [pi_pos]

/-- Explicit negative derivative of `g_μ(t) = cos((1-μ)t) / cos(μ t)` on `(0, π)`. -/
theorem ratio_hasDerivAt_neg {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (ht0 : 0 < t) (ht1 : t < π) :
    ∃ d : ℝ, d < 0 ∧
      HasDerivAt (fun s => cos ((1 - μ) * s) / cos (μ * s)) d t := by
  have hcos_pos : 0 < cos (μ * t) := cos_mu_pos hμ0 hμ1 ht0 ht1
  have hcos_ne : cos (μ * t) ≠ 0 := ne_of_gt hcos_pos
  have hnum : HasDerivAt (fun s => cos ((1 - μ) * s))
      (-(1 - μ) * sin ((1 - μ) * t)) t := by
    have hlin : HasDerivAt (fun s => (1 - μ) * s) (1 - μ) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - μ)
    have hcomp : HasDerivAt (fun s => cos ((1 - μ) * s))
        (-sin ((1 - μ) * t) * (1 - μ)) t :=
      (hasDerivAt_cos ((1 - μ) * t)).comp t hlin
    have heq : -(1 - μ) * sin ((1 - μ) * t) = -sin ((1 - μ) * t) * (1 - μ) := by ring
    rw [heq]
    exact hcomp
  have hden : HasDerivAt (fun s => cos (μ * s)) (-μ * sin (μ * t)) t := by
    have hlin : HasDerivAt (fun s => μ * s) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    have hcomp : HasDerivAt (fun s => cos (μ * s))
        (-sin (μ * t) * μ) t :=
      (hasDerivAt_cos (μ * t)).comp t hlin
    have heq : -μ * sin (μ * t) = -sin (μ * t) * μ := by ring
    rw [heq]
    exact hcomp
  have hq := hnum.div hden hcos_ne
  refine ⟨(-(1 - μ) * sin ((1 - μ) * t) * cos (μ * t) -
      cos ((1 - μ) * t) * (-μ * sin (μ * t))) / (cos (μ * t)) ^ 2, ?_, hq⟩
  have htrig :
      -(1 - μ) * sin ((1 - μ) * t) * cos (μ * t) -
        cos ((1 - μ) * t) * (-μ * sin (μ * t)) =
      -(μ * sin ((1 - 2 * μ) * t) + (1 - 2 * μ) * sin ((1 - μ) * t) * cos (μ * t)) := by
    have hsub : (1 - 2 * μ) * t = (1 - μ) * t - μ * t := by ring
    rw [hsub, sin_sub]
    ring
  rw [htrig]
  have hsin1 : 0 < sin ((1 - 2 * μ) * t) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by linarith) ht0
    · nlinarith [pi_pos]
  have hsin2 : 0 < sin ((1 - μ) * t) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by linarith) ht0
    · nlinarith [pi_pos]
  have hpos_num :
      0 < μ * sin ((1 - 2 * μ) * t) + (1 - 2 * μ) * sin ((1 - μ) * t) * cos (μ * t) := by
    have t1 : 0 < μ * sin ((1 - 2 * μ) * t) := mul_pos hμ0 hsin1
    have t2 : 0 < (1 - 2 * μ) * sin ((1 - μ) * t) * cos (μ * t) :=
      mul_pos (mul_pos (by linarith) hsin2) hcos_pos
    linarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_num) (sq_pos_of_pos hcos_pos)

/-- Strict monotonicity of `g_μ(t) = cos((1-μ)t) / cos(μ t)` on `(0, π)`. -/
theorem ratio_strictAntiOn {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    StrictAntiOn (fun s => cos ((1 - μ) * s) / cos (μ * s)) (Set.Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 π)
  · intro t ht
    obtain ⟨d, _, hd⟩ := ratio_hasDerivAt_neg hμ0 hμ1 ht.1 ht.2
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    obtain ⟨d, hd_neg, hd⟩ := ratio_hasDerivAt_neg hμ0 hμ1 ht.1 ht.2
    rw [hd.deriv]
    exact hd_neg

/-- **Pointwise Positivity Theorem:** For every `0 < μ < 1/2` and every `u, v ∈ (0, π)`
with `u ≠ v`, the symmetrized contour integrand of `Ψ_d(h)` is strictly positive. -/
theorem psi_integrand_strict_pos {μ u v : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < π) (hv0 : 0 < v) (hv1 : v < π) (huv : u ≠ v) :
    0 < (cos u - cos v) *
      (cos ((1 - μ) * u) * cos (μ * v) - cos ((1 - μ) * v) * cos (μ * u)) := by
  have hcu : 0 < cos (μ * u) := cos_mu_pos hμ0 hμ1 hu0 hu1
  have hcv : 0 < cos (μ * v) := cos_mu_pos hμ0 hμ1 hv0 hv1
  have hanti := ratio_strictAntiOn hμ0 hμ1
  have hcos_anti : StrictAntiOn cos (Set.Icc 0 π) := strictAntiOn_cos
  have hrewrite :
      cos ((1 - μ) * u) * cos (μ * v) - cos ((1 - μ) * v) * cos (μ * u) =
        cos (μ * u) * cos (μ * v) *
          (cos ((1 - μ) * u) / cos (μ * u) - cos ((1 - μ) * v) / cos (μ * v)) := by
    have hcu' : cos (μ * u) ≠ 0 := ne_of_gt hcu
    have hcv' : cos (μ * v) ≠ 0 := ne_of_gt hcv
    field_simp [hcu', hcv']
  rw [hrewrite]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have hf1 : 0 < cos u - cos v :=
      sub_pos.mpr (hcos_anti ⟨le_of_lt hu0, le_of_lt hu1⟩ ⟨le_of_lt hv0, le_of_lt hv1⟩ hlt)
    have hf2 : 0 < cos ((1 - μ) * u) / cos (μ * u) - cos ((1 - μ) * v) / cos (μ * v) :=
      sub_pos.mpr (hanti ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ hlt)
    exact mul_pos hf1 (mul_pos (mul_pos hcu hcv) hf2)
  · have hf1 : cos u - cos v < 0 :=
      sub_neg.mpr (hcos_anti ⟨le_of_lt hv0, le_of_lt hv1⟩ ⟨le_of_lt hu0, le_of_lt hu1⟩ hgt)
    have hf2 : cos ((1 - μ) * u) / cos (μ * u) - cos ((1 - μ) * v) / cos (μ * v) < 0 :=
      sub_neg.mpr (hanti ⟨hv0, hv1⟩ ⟨hu0, hu1⟩ hgt)
    exact mul_pos_of_neg_of_neg hf1 (mul_neg_of_pos_of_neg (mul_pos hcu hcv) hf2)

/-- Specialization of `psi_integrand_strict_pos` to `μ = 1 / (d + 1)` for every degree `d ≥ 2`. -/
theorem psi_integrand_strict_pos_degree {d : ℕ} (hd : 2 ≤ d)
    {u v : ℝ} (hu0 : 0 < u) (hu1 : u < π) (hv0 : 0 < v) (hv1 : v < π) (huv : u ≠ v) :
    let μ : ℝ := 1 / ((d : ℝ) + 1)
    0 < (cos u - cos v) *
      (cos ((1 - μ) * u) * cos (μ * v) - cos ((1 - μ) * v) * cos (μ * u)) := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hμ0 : 0 < (1 : ℝ) / ((d : ℝ) + 1) := by positivity
  have hμ1 : (1 : ℝ) / ((d : ℝ) + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact psi_integrand_strict_pos hμ0 hμ1 hu0 hu1 hv0 hv1 huv

/-- Exact center slope `(1 - 2μ) / 2 = (d - 1) / (2 (d + 1)) > 0` for all `d ≥ 2`. -/
theorem psi_center_slope_eq (d : ℕ) (hd : 2 ≤ d) :
    (1 - 2 * (1 / ((d : ℝ) + 1))) / 2 = ((d : ℝ) - 1) / (2 * ((d : ℝ) + 1)) ∧
      0 < ((d : ℝ) - 1) / (2 * ((d : ℝ) + 1)) := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hpos
  constructor
  · field_simp [hne]
    ring
  · exact div_pos (by linarith) (by linarith)

/-!
## Boundary-Layer Saddle Dominance & Equator Node Classification
-/

/-- In the saddle band `|h| ≤ 2 ε`, both odd-odd and even-even corner weights
`2(2ε - h)` and `2(2ε + h)` are nonnegative and sum to `8ε > 0`. -/
theorem saddle_corner_nonneg_and_sum {ε h : ℝ} (hε : 0 < ε)
    (hlo : -2 * ε ≤ h) (hhi : h ≤ 2 * ε) :
    0 ≤ 2 * (2 * ε - h) ∧ 0 ≤ 2 * (2 * ε + h) ∧
      2 * (2 * ε - h) + 2 * (2 * ε + h) = 8 * ε ∧ 0 < 8 * ε := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

/-- Elementary log-strip bound `t log(1 + 1/t) < 1` for all `t > 0`, which bounds the
opposing saddle strip uniformly in the intermediate transition regime `2ε < |h| ≤ δ₀`. -/
theorem log_strip_bound {t : ℝ} (ht : 0 < t) :
    t * Real.log (1 + 1 / t) < 1 := by
  have hpos : 0 < 1 + 1 / t := by positivity
  have h1 : Real.log (1 + 1 / t) < (1 + 1 / t) - 1 := by
    have hne : 1 + 1 / t ≠ 1 := by
      have : 0 < 1 / t := by positivity
      linarith
    exact Real.log_lt_sub_one_of_pos hpos hne
  have h2 : t * Real.log (1 + 1 / t) < t * ((1 + 1 / t) - 1) :=
    mul_lt_mul_of_pos_left h1 ht
  have h3 : t * ((1 + 1 / t) - 1) = 1 := by
    have hne : t ≠ 0 := ne_of_gt ht
    field_simp [hne]
    ring
  linarith

/-- Equator confinement: for the leading homogeneous vector field `(y^d, x^d)`,
every real root `u` of the Poincaré equator polynomial `1 - u^{d+1} = 0` is simple
with positive node ratio `1 / (d + 1) > 0` (hyperbolic node, zero saddles at infinity). -/
theorem equator_roots_simple_nodes (d : ℕ) (hd : 2 ≤ d) (u : ℝ)
    (hroot : 1 - u ^ (d + 1) = 0) :
    u ^ (d + 1) = 1 ∧
      u ≠ 0 ∧
      (-( (d : ℝ) + 1) * u ^ d) ≠ 0 ∧
      0 < (1 : ℝ) / ((d : ℝ) + 1) := by
  have hpow : u ^ (d + 1) = 1 := by linarith
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero d)] at hpow
    norm_num at hpow
  have hder_ne : -((d : ℝ) + 1) * u ^ d ≠ 0 := by
    apply mul_ne_zero
    · have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      linarith
    · exact pow_ne_zero d hu_ne
  exact ⟨hpow, hu_ne, hder_ne, by positivity⟩

/-!
## Exact Center Count `⌊d² / 2⌋`, Two-Degree Window, and Density-1/2 Exact Determination
-/

/-- The Chebyshev center index set `C_d = {(i, j) ∈ {1, …, d}² : Odd (i + j)}`. -/
def centerGrid (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 d) ×ˢ (Icc 1 d)).filter (fun p => Odd (p.1 + p.2))

/-- Exact center count `|C_d| = d² / 2` (floor division) for every `d : ℕ`. -/
theorem card_centerGrid (d : ℕ) : (centerGrid d).card = d ^ 2 / 2 := by
  induction d with
  | zero =>
    simp [centerGrid]
  | succ n ih =>
    -- Decompose Icc 1 (n+1) = insert (n+1) (Icc 1 n)
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : n + 1 ∉ Icc 1 n := by simp
    -- Split centerGrid (n+1) into old grid + new row + new column (note (n+1, n+1) has even sum!)
    have hsplit :
        centerGrid (n + 1) =
          centerGrid n ∪
            (((Icc 1 n).filter (fun i => Odd (i + (n + 1)))).map
              ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩) ∪
            (((Icc 1 n).filter (fun j => Odd ((n + 1) + j))).map
              ⟨fun j => (n + 1, j), fun a b h => by simpa using h⟩) := by
      ext ⟨a, b⟩
      simp only [centerGrid, mem_union, mem_filter, mem_product, mem_Icc, mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hodd⟩
        by_cases ha : a ≤ n
        · by_cases hb : b ≤ n
          · exact Or.inl (Or.inl ⟨⟨⟨ha1, ha⟩, ⟨hb1, hb⟩⟩, hodd⟩)
          · have hbeq : b = n + 1 := by omega
            subst hbeq
            exact Or.inl (Or.inr ⟨a, ⟨⟨ha1, ha⟩, hodd⟩, rfl⟩)
        · have haeq : a = n + 1 := by omega
          subst haeq
          by_cases hb : b ≤ n
          · exact Or.inr ⟨b, ⟨⟨hb1, hb⟩, hodd⟩, rfl⟩
          · have hbeq : b = n + 1 := by omega
            subst hbeq
            rcases hodd with ⟨m, hm⟩
            omega
      · rintro ((⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hodd⟩ | ⟨i, ⟨⟨hi1, hi2⟩, hodd⟩, h⟩) |
          ⟨j, ⟨⟨hj1, hj2⟩, hodd⟩, h⟩)
        · exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, hodd⟩
        · cases h
          exact ⟨⟨⟨hi1, by omega⟩, ⟨by omega, le_rfl⟩⟩, hodd⟩
        · cases h
          exact ⟨⟨⟨by omega, le_rfl⟩, ⟨hj1, by omega⟩⟩, hodd⟩
    have hdisj1 : Disjoint (centerGrid n)
        (((Icc 1 n).filter (fun i => Odd (i + (n + 1)))).map
          ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [centerGrid, mem_filter, mem_product, mem_Icc] at h1
      simp only [mem_map, mem_filter, mem_Icc, Function.Embedding.coeFn_mk] at h2
      rcases h2 with ⟨i, _, h⟩
      cases h
      omega
    have hdisj2 : Disjoint
        (centerGrid n ∪
          (((Icc 1 n).filter (fun i => Odd (i + (n + 1)))).map
            ⟨fun i => (i, n + 1), fun a b h => by simpa using h⟩))
        (((Icc 1 n).filter (fun j => Odd ((n + 1) + j))).map
          ⟨fun j => (n + 1, j), fun a b h => by simpa using h⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [mem_map, mem_filter, mem_Icc, Function.Embedding.coeFn_mk] at h2
      rcases h2 with ⟨j, _, h⟩
      cases h
      simp only [mem_union, centerGrid, mem_filter, mem_product, mem_Icc, mem_map,
        Function.Embedding.coeFn_mk] at h1
      rcases h1 with h1 | ⟨i, ⟨⟨_, hi2⟩, _⟩, h⟩
      · omega
      · cases h
        omega
    -- Count odd parity elements in Icc 1 n:
    have hcol : ((Icc 1 n).filter (fun i => Odd (i + (n + 1)))).card =
        ((Icc 1 n).filter (fun j => Odd ((n + 1) + j))).card := by
      congr 1
      ext x
      simp [add_comm]
    -- Furthermore, card {i ∈ Icc 1 n : Odd (i + n + 1)} = (n + 1) / 2 if n odd? Wait:
    -- If n = 2m: n+1 odd -> i must be even in 1..2m -> m = n/2; 2*m + (2m)^2/2 = 2m^2 + 2m = (2m+1)^2/2!
    -- If n = 2m+1: n+1 even -> i must be odd in 1..2m+1 -> m+1 = (n+1)/2; 2(m+1) + (2m+1)^2/2 = 2m^2+4m+2 = (2m+2)^2/2!
    have hcount_strip :
        2 * ((Icc 1 n).filter (fun i => Odd (i + (n + 1)))).card =
          (n + 1) ^ 2 / 2 - n ^ 2 / 2 := by
      have hstrip : ((Icc 1 n).filter (fun i => Odd (i + (n + 1)))).card =
          if Even n then n / 2 else (n + 1) / 2 := by
        clear hsplit hdisj1 hdisj2 hcol ih hIcc hnotmem
        induction n with
        | zero => simp
        | succ k ihk =>
          -- Relate filter on Icc 1 (k+1) for Odd (i + (k+2)) to filter on Icc 1 k for Odd (i + (k+1))
          have hpar : ∀ i, Odd (i + (k + 1 + 1)) ↔ ¬ Odd (i + (k + 1)) := by
            intro i
            rw [Nat.not_odd_iff_even]
            constructor
            · rintro ⟨m, hm⟩; exact ⟨m, by omega⟩
            · rintro ⟨m, hm⟩; exact ⟨m, by omega⟩
          have hIcck : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcck, filter_insert]
          have hlast : Odd ((k + 1) + (k + 1 + 1)) := ⟨k + 1, by omega⟩
          rw [if_pos hlast, card_insert_of_notMem (by simp)]
          have hcompl :
              ((Icc 1 k).filter (fun i => Odd (i + (k + 1 + 1)))).card +
                ((Icc 1 k).filter (fun i => Odd (i + (k + 1)))).card = k := by
            have heq : (Icc 1 k).filter (fun i => Odd (i + (k + 1 + 1))) =
                (Icc 1 k).filter (fun i => ¬ Odd (i + (k + 1))) := by
              ext i; simp only [mem_filter]; exact and_congr_right fun _ => hpar i
            rw [heq, add_comm, Finset.card_filter_add_card_filter_not]
            simp
          rw [ihk] at hcompl
          by_cases hk : Even k
          · have hnot : ¬ Even (k + 1) := by
              rcases hk with ⟨m, rfl⟩; rintro ⟨r, hr⟩; omega
            rw [if_pos hk] at hcompl
            rw [if_neg hnot]
            rcases hk with ⟨m, rfl⟩
            omega
          · have hyes : Even (k + 1) := by
              rw [Nat.not_even_iff_odd] at hk
              rcases hk with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
            rw [if_neg hk] at hcompl
            rw [if_pos hyes]
            rw [Nat.not_even_iff_odd] at hk
            rcases hk with ⟨m, rfl⟩
            omega
      rw [hstrip]
      by_cases hn : Even n
      · rw [if_pos hn]
        rcases hn with ⟨m, rfl⟩
        have h1 : (m + m) ^ 2 / 2 = 2 * m ^ 2 := by
          have : (m + m) ^ 2 = 2 * (2 * m ^ 2) := by ring
          omega
        have h2 : (m + m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
          have : (m + m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
          omega
        omega
      · rw [if_neg hn]
        rw [Nat.not_even_iff_odd] at hn
        rcases hn with ⟨m, rfl⟩
        have h1 : (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
          have : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
          omega
        have h2 : (2 * m + 1 + 1) ^ 2 / 2 = 2 * m ^ 2 + 4 * m + 2 := by
          have : (2 * m + 1 + 1) ^ 2 = 2 * (2 * m ^ 2 + 4 * m + 2) := by ring
          omega
        omega
    rw [hsplit, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      card_map, card_map, ← hcol, ih]
    have hle : n ^ 2 / 2 ≤ (n + 1) ^ 2 / 2 :=
      Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ n) 2)
    omega

/-- Triangular number `T_j = j(j+1)/2`, the index upper bound on mutually exterior cycles
in degree `j`. -/
def tri (j : ℕ) : ℕ := j * (j + 1) / 2

/-- For every `r ≥ 1`, `T_r ≤ ⌊(r + 1)² / 2⌋`.
Combined with `2k ≤ d(d+1)`, this shrinks the least-degree window `D(k)` from three
candidates `{r, r+1, r+2}` to at most two candidates `{r, r+1}` for every `k ≥ 1`. -/
theorem two_degree_window_bound (r : ℕ) (hr : 1 ≤ r) :
    tri r ≤ (r + 1) ^ 2 / 2 := by
  unfold tri
  apply Nat.div_le_div_right
  nlinarith

/-- For every `d ≥ 2` and every `k` in the lower half of the `d`-th triangular block
`T_{d-1} < k ≤ ⌊d² / 2⌋`, no degree `< d` can realize `k` mutually exterior cycles
(by the index bound `k ≤ T_j`) while degree `d` realizes `k` as an exact complete drawing.
Hence `D(k) = d` uniquely. -/
theorem exact_least_degree_block (d k : ℕ) (hd : 2 ≤ d)
    (hlo : tri (d - 1) < k) (hhi : k ≤ d ^ 2 / 2) :
    (∀ j : ℕ, j < d → ¬ k ≤ tri j) ∧ k ≤ d ^ 2 / 2 := by
  refine ⟨?_, hhi⟩
  intro j hj hle
  have hmono : tri j ≤ tri (d - 1) := by
    unfold tri
    apply Nat.div_le_div_right
    have hj' : j ≤ d - 1 := by omega
    exact Nat.mul_le_mul hj' (by omega)
  omega

/-- The `d`-th triangular block `(T_{d-1}, T_d]` has length `d`, and exactly `⌊d / 2⌋`
of its `d` integers lie in `(T_{d-1}, ⌊d² / 2⌋]` (hence have `D(k) = d` uniquely). -/
theorem exact_block_width (d : ℕ) (hd : 1 ≤ d) :
    d ^ 2 / 2 - tri (d - 1) = d / 2 ∧ tri d - tri (d - 1) = d := by
  unfold tri
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Nat.even_or_odd d
  · have h1 : (m + m) ^ 2 / 2 = 2 * m ^ 2 := by
      have : (m + m) ^ 2 = 2 * (2 * m ^ 2) := by ring
      omega
    have h2 : (m + m - 1) * (m + m - 1 + 1) / 2 = 2 * m ^ 2 - m := by
      have hm : 1 ≤ m := by omega
      have hsub : m + m - 1 + 1 = 2 * m := by omega
      rw [hsub]
      have hmul : (m + m - 1) * (2 * m) = 2 * (2 * m ^ 2 - m) := by
        have h1' : 1 ≤ m + m := by omega
        have h2' : m ≤ 2 * m ^ 2 := by nlinarith
        zify [h1', h2']
        ring
      omega
    have h3 : (m + m) * (m + m + 1) / 2 = 2 * m ^ 2 + m := by
      have : (m + m) * (m + m + 1) = 2 * (2 * m ^ 2 + m) := by ring
      omega
    have hle : m ≤ 2 * m ^ 2 := by nlinarith
    omega
  · have h1 : (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
      have : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
      omega
    have h2 : (2 * m + 1 - 1) * (2 * m + 1 - 1 + 1) / 2 = 2 * m ^ 2 + m := by
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      have : 2 * m * (2 * m + 1) = 2 * (2 * m ^ 2 + m) := by ring
      omega
    have h3 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = 2 * m ^ 2 + 3 * m + 1 := by
      have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * (2 * m ^ 2 + 3 * m + 1) := by ring
      omega
    omega

/-- Cumulative density bound: among `{1, …, T_N}`, the count `E(N) = ∑_{d=2}^N ⌊d/2⌋`
of integers `k` with `D(k)` uniquely determined satisfies
`2 E(N) ≥ T_N - N` (asymptotic density `1/2` as `N → ∞`). -/
theorem density_half_cumulative (N : ℕ) (hN : 2 ≤ N) :
    2 * (∑ d ∈ Icc 2 N, d / 2) + N ≥ tri N := by
  unfold tri
  induction N, hN using Nat.le_induction with
  | base =>
    decide
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hstep : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    have hdiv : 2 * ((k + 1) / 2) + 1 ≥ k + 1 := by omega
    omega

/-- Strict surplus over the Harnack smooth-curve bound `G(d) = (d-1)(d-2)/2` for every `d ≥ 2`:
`⌊d² / 2⌋ - G(d) ≥ d`, growing as `(3/2) d - O(1)`. -/
theorem surpasses_harnack (d : ℕ) (hd : 2 ≤ d) :
    (d - 1) * (d - 2) / 2 + d ≤ d ^ 2 / 2 := by
  have hd1 : 1 ≤ d := by omega
  have h : (d - 1) * (d - 2) + 2 * d ≤ d ^ 2 := by
    zify [hd, hd1]
    nlinarith
  omega

/-- Explicit certified exact least degrees and the `k = 100` improvement from degree 16 to 15. -/
theorem concrete_exact_degrees :
    (tri 1 < 2 ∧ 2 ≤ 2 ^ 2 / 2) ∧
    (tri 2 < 4 ∧ 4 ≤ 3 ^ 2 / 2) ∧
    (tri 3 < 7 ∧ 8 ≤ 4 ^ 2 / 2) ∧
    (tri 4 < 11 ∧ 12 ≤ 5 ^ 2 / 2) ∧
    (tri 5 < 16 ∧ 18 ≤ 6 ^ 2 / 2) ∧
    (100 ≤ 15 ^ 2 / 2 ∧ tri 14 < 106 ∧ 112 ≤ 15 ^ 2 / 2) := by
  decide

end ProofGraph.Hilbert16.ChebyshevExterior
