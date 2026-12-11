# A number-field counterexample to the Ghioca–Tucker formulation of dynamical Manin–Mumford

These files verify three supporting results for the [paper](../dynamical-special-preimage.pdf).
The complete counterexample in Theorem 1.1 and the classification of all 125 components in
Proposition 5.1 are written proofs.

## What Lean verifies

- **Lemma 3.1.** [DynamicalSpecialPowerFixed.lean](DynamicalSpecialPowerFixed.lean) proves
  that the derivative of $z \mapsto z^{k+1}$ at any nonzero complex fixed point is $k+1$.
  The paper takes $k+1=5^M$ on the fiber over the origin.
- **Lemma 3.2.** [DynamicalSpecialMultiplier.lean](DynamicalSpecialMultiplier.lean) proves
  the multiplier identity $\nu=\mu^e$ for some positive integer $e$. In local coordinates,
  the two differentiable maps fix zero and a nonconstant analytic germ fixing zero intertwines them.
  The paper applies this identity to the return maps in equation (3.1).
- **A related finite-fiber argument for Proposition 4.1.**
  [DynamicalSpecialPeriodicFiber.lean](DynamicalSpecialPeriodicFiber.lean) treats an affine map
  $G(x)=H(x)+q$ commuting with a map $F$ that fixes zero. Suppose $G^{-1}(0)$ is finite and
  nonempty. If the kernel of $H$ contains a nonzero $F$-periodic point, then so does $G^{-1}(0)$.
  The paper instead studies all cycles in this fiber directly to obtain (4.2).

## Build and check

The project uses Lean 4.32.2 and a [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/905b95818eb32af7874a58b427f50c1711a5e96c).
With Elan installed, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker DynamicalSpecialMultiplier
lake env leanchecker DynamicalSpecialPowerFixed
lake env leanchecker DynamicalSpecialPeriodicFiber
```

[Audit.lean](Audit.lean) lists the axioms of each result and fails if it finds any beyond
`propext`, `Classical.choice` and `Quot.sound`. The final three commands replay the compiled
modules through the Lean kernel.
