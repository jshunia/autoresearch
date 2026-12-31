# ElementaryRH

Lean 4 formalization of the central-binomial GCD bounds and the Riemann hypothesis via `ElementaryRH.riemann_hypothesis := riemann_hypothesis_of_gcd log_central_gcd`.

## Build and verify

Requires `elan` / Lean `v4.34.1` (pinned in [`lean/lean-toolchain`](lean/lean-toolchain)).

```bash
cd lean
lake exe cache get
lake build
```

Verify the main declarations and confirm that only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used, with zero `sorry`:

```bash
cd lean
lake env lean --stdin <<'EOF'
import ElementaryRH
#check @ElementaryRH.riemann_hypothesis
#print axioms ElementaryRH.riemann_hypothesis
#check @ElementaryRH.riemann_hypothesis_of_gcd
#print axioms ElementaryRH.riemann_hypothesis_of_gcd
#check @ElementaryRH.Moments.value_critical_line
#print axioms ElementaryRH.Moments.value_critical_line
#check @ElementaryRH.psi_estimate
#print axioms ElementaryRH.psi_estimate
#check @ElementaryRH.log_central_gcd
#print axioms ElementaryRH.log_central_gcd
#check @ElementaryRH.equation2
#print axioms ElementaryRH.equation2
#check @ElementaryRH.strict_gcd
#print axioms ElementaryRH.strict_gcd
EOF
```

## Main verified declarations

All declarations use only `[propext, Classical.choice, Quot.sound]` with `autoImplicit := false` and zero `sorry`.

| Declaration | Module | Summary | Upstream `RH` modules | `LSeries` modules |
|---|---|---|---|---|
| `ElementaryRH.psi_of_gcd` | [`GcdRoute/Halving.lean`](lean/ElementaryRH/GcdRoute/Halving.lean) | `CentralBound → (ψ x - x) = O(√x (1 + log x)^810)` | `0` | `0` |
| `ElementaryRH.Moments.value_critical_line` | [`Regularized/Zeros.lean`](lean/ElementaryRH/Regularized/Zeros.lean) | `CentralBound` implies all nontrivial zeros of `value s` have `Re s = 1/2` | `0` | `0` |
| `ElementaryRH.riemann_hypothesis_of_gcd` | [`Identification/Riemann.lean`](lean/ElementaryRH/Identification/Riemann.lean) | `CentralBound → RiemannHypothesis` (Mathlib) | `0` | `7` (via Mathlib `riemannZeta` definition) |
| `ElementaryRH.log_central_gcd` | [`PrimeError/Estimates.lean`](lean/ElementaryRH/PrimeError/Estimates.lean) | `log G_n - (log 4 - 1)n = O(√n (1 + log n)^810)` | `1300` | `0` |
| `ElementaryRH.log_collective_gcd` | [`PrimeError/Estimates.lean`](lean/ElementaryRH/PrimeError/Estimates.lean) | `log C_N(⌊√N⌋) - (log 2)⌊√N⌋ L_N = O(N^2 (1 + log N)^810)` | `1300` | `0` |
| `ElementaryRH.psi_estimate` | [`PrimeError/Estimates.lean`](lean/ElementaryRH/PrimeError/Estimates.lean) | `ψ x - x = O(√x (1 + log x)^810)` | `1300` | `0` |
| `ElementaryRH.equation2` | [`Alignment/Strict.lean`](lean/ElementaryRH/Alignment/Strict.lean) | Eventually `-1.44 N^2 < log C_N(⌊√N⌋) - (log 2)⌊√N⌋ L_N < -0.775 N^2` | `1300` | `0` |
| `ElementaryRH.strict_gcd` / `strict_floor` | [`Alignment/Strict.lean`](lean/ElementaryRH/Alignment/Strict.lean) | Eventually `C_N(⌊√N⌋) < 2^(⌊√N⌋ L_N) < B_N C_N(⌊√N⌋)` | `1300` | `0` |
| `ElementaryRH.riemann_hypothesis` | [`ElementaryRH.lean`](lean/ElementaryRH.lean) | Unconditional Mathlib `RiemannHypothesis` | `1300` | `7` (via Mathlib `riemannZeta` definition) |

## Pinned dependencies and attribution

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **`mathlib4`:** commit `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **`ordinaryRH` ([`suquark/understanding-rh`](https://github.com/suquark/understanding-rh)):** commit `72c2dc697f14dfe27c7b143597ef5023dd65a527` (S. Zhuang's Lean 4 adaptation of OpenAI's ERH formalization), used solely via `equation6_of_pnt` without `RH/Analysis/*` prime-analysis or `LSeries` modules.
