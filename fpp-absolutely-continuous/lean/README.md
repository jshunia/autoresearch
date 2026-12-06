# Strict convexity of planar first-passage shapes

Give each undirected nearest-neighbor edge of the square lattice an independent nonnegative weight with common law ν. If ν is absolutely continuous with respect to Lebesgue measure and has a finite exponential moment of some positive order, the limiting unit ball has no nontrivial boundary segment. Lean proves both existence of a time-constant norm and strict convexity of every norm describing the almost-sure passage-time limit. [Main theorem and no-segment corollary](PlanarFPP.lean)

## What the proofs use

* `PlanarFPP.strictConvex_limitShape` uses the independent product law. The version `strictConvex_limitShape_of_iid` accepts any independent edge configuration with the specified common marginal. The proofs establish atomlessness and a finite second moment, then apply Armstrong and Bou-Rabee’s checked strict-convexity theorem for atomless laws. [Edge-law estimates](PlanarFPP/EdgeLaw.lean) · [Armstrong and Bou-Rabee’s Lean theorem](https://github.com/nitromannitol/FPP-Geodesics/blob/9e730be7ed4d18f8fbc5b5d78447c65f77e258cd/AhlbergHoffman/Strict/Statements/Main/StrictConvexShapeNormOfNoAtoms.lean)
* `PlanarFPP.passageTime_eq` identifies the two libraries’ infima over walks by proving equality of every walk cost. `HasShapeNorm` expresses almost-sure sublinear error between OpenAI’s passage time and the norm at distant lattice points. The geometric conclusion uses the original `OAI.CompanionFPP.StrictlyConvexLimitShape` and also mathlib’s `StrictConvex`. [Passage times and coordinates](PlanarFPP/Passage.lean) · [Boundary geometry](PlanarFPP/Geometry.lean)
* The manuscript’s bounded tilt has density $1+δ(1−2F)$ with respect to ν. Lean proves that it is a probability law, computes its CDF $F+δF(1−F)$, constructs the downward quantile coupling, and bounds the one-edge relative entropy by $δ²/3$. On a single closed set of any prescribed mass below one, the weight drop is at least $gδ$ simultaneously for all $0<δ≤1/2$, for a law-dependent $g>0$. The manuscript supplies the finite-product comparisons, path-counting estimates and road contraction in its alternative proof of strict convexity. [Tilt and entropy](PlanarFPP/Tilt.lean) · [Uniform displacement](PlanarFPP/Displacement.lean)

## Build and audit

From this directory with Elan and Git installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker PlanarFPP OAI.Probability.LatticePassage
```

The build uses Lean 4.35.0-rc2, mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`, and the exact package revisions in the Lake manifest. The axiom audit checks the advertised declarations against Lean’s three standard axioms. [Dependency lock](lake-manifest.json) · [Axiom audit](Audit.lean)

The OpenAI files `Paths.lean` and `Model.lean` are copied verbatim from `openai/math` at `4eaee87548250b2682affda7d05d947c05554bae`. They retain the upstream license. OpenAI’s exponential and Gamma differentiability proofs use Lean 4.34.1. To reproduce those proofs at their native pin, check out that commit, enter `lean/`, run `lake exe cache get`, then run `lake build +OAI.Probability.FirstPassage.MainTheorem +OAI.Probability.GammaPassage.Differentiability`. The two endpoints can be inspected in separate Lean files. [OpenAI’s account of the formalized results](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/212.md) · [Original lattice modules](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Probability/LatticePassage) · [License](OAI/LICENSE)
