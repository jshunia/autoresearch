# Exact least degrees for mutually exterior limit cycles up to the Hamiltonian center ceiling

This directory contains the Lean 4 formalizations accompanying *Exact Least Degrees for Mutually Exterior Limit Cycles up to the Hamiltonian Center Ceiling*: [Hyperbolic exterior pillars](ChebyshevExteriorCycles.lean) · [Odd-degree ceiling, nested switch, and cubic obstruction pillars](ChebyshevOddCeiling.lean).

## What Lean verifies (43 kernel-checked theorems)

### `ChebyshevExteriorCycles.lean` (19 theorems for Theorem 1.1)

* **Trigonometric and Chebyshev identities:** `telescoping_sin_sq` (eq. (3.6)), `center_R_vanishes`, `even_even_saddle_R`, `odd_odd_saddle_R` (eq. (2.3)), and `corner_weight_balance`.
* **Universal positivity of $\Psi_d(h)$:** `psi_integrand_trig_identity`, `psi_integrand_strict_pos`, `psi_integrand_strict_pos_degree` (pointwise positivity of the symmetrized contour integrand (4.1) for every degree $d \ge 2$), and `psi_center_slope_eq` (center derivative $(d-1)/(2(d+1)) > 0$, eq. (4.2)).
* **Boundary-layer and infinity criteria:** `saddle_corner_nonneg_and_sum`, `log_strip_bound` ($t\log(1+1/t) < 1$ for $t > 0$), and `equator_roots_simple_nodes` (simple equator roots of $1 - u^{d+1} = 0$ with positive node ratio $1/(d+1)$).
* **Exact counting and least-degree arithmetic:** `card_centerGrid` ($|\mathcal{C}_d| = \lfloor d^2/2 \rfloor$), `two_degree_window_bound` ($T_r \le \lfloor (r+1)^2/2 \rfloor$), `exact_least_degree_block`, `exact_block_width`, `density_half_cumulative`, `surpasses_harnack`, and `concrete_exact_degrees`.

### `ChebyshevOddCeiling.lean` (24 theorems for Theorems 1.2, 1.4, and Corollary 1.3)

* **Exact sine sums and sub-block cancellation:** `odd_sin_sum_telescoping`, `even_sin_sum_telescoping`, `S_odd_closed_form`, `S_even_closed_form`, `odd_even_sq_identities` ($S_{\mathrm{odd}}^2 - S_{\mathrm{even}}^2 = 1$), `outer_ratio_le_one_third` ($\sin^2(\mu\pi)/(1+\cos^2(\mu\pi)) \le 1/3$), `vert_compound_c_cancellation` ($4(1-c)+4(1+c)=8$), and `subblock_cancellation`.
* **Universal $\gamma$-window and graphic nondegeneracy:** `qVal_bounds` ($3/8 < 4/\pi^2 < q(\mu) < 8/\pi^2 < 7/8$), `universal_gamma_window` ($0 < \gamma_{\mathrm{lo}}(d) < \frac{4}{5} C_d < \gamma_{\mathrm{hi}}(d)$), and `graphic_affine_at_most_one_root` (every face union on $\{H_{\varepsilon_1}^+ \neq +\varepsilon_1\}$ has at most one root $\gamma_*(\Omega)$).
* **Pointwise outer-oval positivity, boundary layer, and infinity confinement:** `edge_halfcell_trig_identity`, `chebU_strictAntiOn_first_arc`, `saddle_log_diff_deriv_neg` ($F'_{\varepsilon_1}(h) = \log((h-\varepsilon_1)/(h+\varepsilon_1)) < 0$), and `infinity_equator_repelling` ($(1-\kappa)-(1+\kappa)(1-\varepsilon_1)^{-(d-1)/(d+1)} < -2\kappa$).
* **Unified ceiling and strict-majority arithmetic:** `card_evenSumGrid` ($|\mathcal{C}_d^+| = \lfloor (d^2+1)/2 \rfloor$), `exact_block_width_ceiling` ($\lceil d/2 \rceil$ per block), `strict_majority_exact_degrees` ($2(1 + \sum_{d=2}^N \lceil d/2 \rceil) \ge T_N + 1$), and `concrete_odd_ceiling_values` ($D(5)=3$, $D(13)=5$, $D(25)=7$, $D(41)=9$, $D(113)=15$).
* **Quadratic and sharp cubic weak-focus obstructions:** `tung_triangle_obstruction` ($M_{\mathrm{ext}}(2) \le 2$), `cubic_intersecting_lines_impossibility` ($(p p_a M_a)(q p_b M_b) = -(q p_b M_b)^2 \le 0$), `cubic_parallel_lines_no_three_alternating`, `quadratic_no_four_alternating`, and `hyperbola_no_six_alternating`.

The analytic ODE steps (Hadamard's lemma, Reynolds transport, parametric Morse coordinates, Pontryagin–Melnikov persistence, and the Hausdorff-limit Green's-theorem global exclusions) are supplied by the written proof in the accompanying manuscript.

## Build and audit

From this directory with Elan and Git installed, run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker ChebyshevExteriorCycles
lake env leanchecker ChebyshevOddCeiling
```

The build uses Lean 4.32.2, mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`, and the exact package revisions pinned in the Lake manifest. The axiom audit verifies all 43 advertised declarations against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [Dependency lock](lake-manifest.json) · [Axiom audit](Audit.lean)
