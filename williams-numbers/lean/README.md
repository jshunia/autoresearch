# Lean proofs for *Infinitely many Williams numbers*

This directory accompanies [the paper](../williams-numbers.pdf) by Joseph M. Shunia.
The full formalization is forthcoming. This edition contains 44 supporting results.
The existence and counting theorem has a written proof. Its analytic estimates,
parameter choices and construction of the inputs to the finite theorems have yet
to be formalized here.

## What each module proves

- [AstraWilliamsSwitch.lean](AstraWilliamsSwitch.lean) proves the disjoint
  product construction, the successive choice of switches and the final
  arithmetic. Given the initial congruence, pairwise disjoint prime supports,
  one-row coverage and preservation of earlier rows, `williams_switch_assembly`
  constructs a product satisfying `FullWilliams`. This includes compositeness,
  squarefreeness, odd factor count, both divisibilities, and the stronger
  congruence at every prime factor.
- [AstraWilliamsCorrection.lean](AstraWilliamsCorrection.lean) proves that
  deleting fewer labels than the order of a finite abelian quotient suffices
  to make the product trivial in that quotient.
- [AstraWilliamsFourier.lean](AstraWilliamsFourier.lean) proves subset-product
  coverage from character bounds. In the cyclic case
  `coverage_of_collision_and_nonpowers` deduces coverage after deletions from
  two numerical hypotheses. The bounds on exceptions over varying primes
  are proved in the paper.
- [AstraWilliamsSieve.lean](AstraWilliamsSieve.lean) proves the finite sieve
  inequality `sieve_transfer_upper` from joint-hit estimates, including the
  effect of setting selected indicators equal to zero. The module also proves
  the estimate from random flagging. The paper supplies the number-theoretic
  joint-hit estimates.
- [AstraWilliams.lean](AstraWilliams.lean) proves the parity criterion for the
  last factor of two in the full congruence.
- [AstraNeighborCoupling.lean](AstraNeighborCoupling.lean) proves the bilinear
  deletion identity, its vanishing criterion and a comparison lemma used in
  the appendix on random partitions. The point-process calculations and
  polynomial certificates are separate.

## Reproduce the checks

The package pins Lean 4.32.2 and [Mathlib at revision 905b958](https://github.com/leanprover-community/mathlib4/tree/905b95818eb32af7874a58b427f50c1711a5e96c).
With Elan installed, run these commands here.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
for module in AstraWilliams AstraWilliamsCorrection AstraWilliamsSieve AstraWilliamsFourier AstraWilliamsSwitch AstraNeighborCoupling; do
  lake env leanchecker "$module" || exit 1
done
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of all 44
theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
The last loop replays all six compiled modules through the Lean kernel.
