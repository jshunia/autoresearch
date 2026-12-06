# Exact least degrees for mutually exterior limit cycles

This directory contains the Lean 4 formalization accompanying *Exact Least Degrees for Mutually Exterior Limit Cycles via Two-Scale Chebyshev Perturbations*. [Chebyshev exterior pillars](ChebyshevExteriorCycles.lean)

## What Lean verifies

`ChebyshevExteriorCycles.lean` kernel-checks 19 algebraic, trigonometric, analytical-positivity, boundary-layer, equator-node, and arithmetic pillars of the proof:

* **Trigonometric and Chebyshev identities:** `telescoping_sin_sq` (eq. (3.6)), `center_R_vanishes`, `even_even_saddle_R`, `odd_odd_saddle_R` (eq. (2.3)), and `corner_weight_balance`.
* **Universal positivity of $\Psi_d(h)$:** `psi_integrand_trig_identity`, `psi_integrand_strict_pos`, `psi_integrand_strict_pos_degree` (pointwise positivity of the symmetrized contour integrand (4.1) for every degree $d \ge 2$), and `psi_center_slope_eq` (center derivative $(d-1)/(2(d+1)) > 0$, eq. (4.2)).
* **Boundary-layer and infinity criteria:** `saddle_corner_nonneg_and_sum`, `log_strip_bound` ($t\log(1+1/t) < 1$ for $t > 0$), and `equator_roots_simple_nodes` (simple equator roots of $1 - u^{d+1} = 0$ with positive node ratio $1/(d+1)$).
* **Exact counting and least-degree arithmetic:** `card_centerGrid` ($|\mathcal{C}_d| = \lfloor d^2/2 \rfloor$), `two_degree_window_bound` ($T_r \le \lfloor (r+1)^2/2 \rfloor$), `exact_least_degree_block`, `exact_block_width`, `density_half_cumulative`, `surpasses_harnack`, and `concrete_exact_degrees`.

The analytic ODE steps (Hadamard's lemma, Reynolds transport, parametric Morse coordinates, Pontryagin–Melnikov persistence, and the Hausdorff-limit Green's-theorem global exclusion) are supplied by the written proof in the accompanying manuscript.

## Build and audit

From this directory with Elan and Git installed, run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker ChebyshevExteriorCycles
```

The build uses Lean 4.32.2, mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`, and the exact package revisions pinned in the Lake manifest. The axiom audit verifies all 19 advertised declarations against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [Dependency lock](lake-manifest.json) · [Axiom audit](Audit.lean)
