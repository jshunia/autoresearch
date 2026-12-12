# Rational menus and optimal policies for Witsenhausen’s counterexample

Joseph M. Shunia · December 12, 2026

The [ProofAtlas question](https://www.proofatlas.ai/open-problems/#problem-witsenhausen-counterexample-optimal-strategy-and-cost) asks for two controls and their minimum expected cost. The coefficient in front of the squared first action is $k$ itself. With independent standard Gaussian observation noise, the [specification](ProofAtlasControlAndEnergies.lean#L24-L37) quantifies over all $k>0$ and all source standard deviations $\sigma\ge 0$. It tests measurability, nonnegativity, attainment and comparison with every measurable competing pair. Competitors may have infinite cost.

## The checked formula

[The expanded answer](WitsenhausenCertificate.lean#L9) displays both policies and the value in one expression. [The main proof](WitsenhausenOptimal.lean#L75) verifies it. For a nondegenerate source the first controller chooses a limiting signal $T(x)$ and applies $T(x)-x$. The second applies the negative of the conditional mean given the noisy observation. For zero variance both actions and the value vanish.

- [Gaussian posteriors](WitsenhausenBayes.lean) and [squared loss](WitsenhausenRisk.lean) give the decoder, continuity under limits and the risk comparison.
- [Rational menus](WitsenhausenMenu.lean), [conditional costs](WitsenhausenConditional.lean) and [truncation](WitsenhausenTruncation.lean) give the [lower bound against all pairs](WitsenhausenValue.lean#L86) for any square-integrable source.
- [Rational cuts](WitsenhausenCuts.lean) preserve the infimum. [Pointwise bounds](WitsenhausenBounds.lean) and [monotone convergence off a countable set](WitsenhausenHelly.lean) give [attainment](WitsenhausenOptimal.lean#L50) for atomless sources of full support.
- [PGAtlasAnswer](PGAtlasAnswer.lean) identifies the answer predicate with the original statement by definition. The certificate uses the same enumeration of menus and tests as the main proof. Exact comparisons can quantify over infinitely many scores.

For the separate finite search, [CertifiedPrefixSelection](CertifiedPrefixSelection.lean#L98) proves that the first surviving prefixes converge under the stated compactness, refinement and score hypotheses. The Gaussian coefficient estimates, finite quadrature, application of this abstract lemma and error bounds for actual controls are proved in the paper.

## Rebuild and inspect

Use Elan and Git. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker ProofAtlasControlAndEnergies PGAtlasAnswer WitsenhausenBayes WitsenhausenBounds WitsenhausenCertificate WitsenhausenConditional WitsenhausenCuts WitsenhausenHelly WitsenhausenMenu WitsenhausenOptimal WitsenhausenRisk WitsenhausenTruncation WitsenhausenValue CertifiedPrefixSelection
```

The [toolchain](lean-toolchain) pins Lean 4.32.2 and the [manifest](lake-manifest.json) pins mathlib at [905b958](https://github.com/leanprover-community/mathlib4/commit/905b95818eb32af7874a58b427f50c1711a5e96c) and its dependencies. [Audit.lean](Audit.lean) prints the objective, the expanded answer and axiom reports. The six audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
