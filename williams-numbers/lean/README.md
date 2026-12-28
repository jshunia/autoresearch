# Lean proofs for *Infinitely many Williams numbers*

This project checks parts of Joseph M. Shunia’s manuscript, revised
28 December 2026. Its 18 modules share the same Lean and Mathlib versions.
[Audit.lean](Audit.lean) checks 108 declarations. The main existence and
counting arguments still require the analytic work in the paper.

## December 28 revision

| Passage | Lean statements and assumptions |
| --- | --- |
| Sections 1–2, necessary conditions | In [WilliamsLocal.lean](WilliamsLocal.lean), `full_odd` proves odd cardinality using the gcd of the numbers $p^2-1$. The structure `Ordinary` assumes a product of more than one distinct odd prime and the two Williams divisibilities. Its theorems exclude 3, give the common class modulo 12, give the even restrictions modulo 24 and 5, treat the cofactor at 5, and prove the even common-class obstruction. |
| Lemma 4.2 | In [WilliamsReserve.lean](WilliamsReserve.lean), `Williams.Reserve.label_bound` uses a common lower bound $b$ on $\min(y,\ell_i)$. `large_reserve` proves $\lvert S\rvert A b^K\le \lvert F\rvert 2^K X H_X^{K+1}$, where $H_X$ is a harmonic sum and $F$ has one cofactor and one tuple of interval indices. `common_multiple` and `common_multiple_size` give divisibility and a bound $X^{Ky}$ for a product of whole intervals with endpoints at most $X$. In the paper one may take an integer upper bound for $2x$ here. |
| Lemma 5.4 | In [AstraWilliamsCorrection.lean](AstraWilliamsCorrection.lean), `AstraShunia.retain_identity_coset` gives the retained set and the strict deletion bound. |
| Proposition 7.1 | In [WilliamsLength.lean](WilliamsLength.lean), `Williams.Length.pick_in_coset` chooses one entry per pair. `rows` corrects successive coordinates by disjoint choices. `assemble` combines deletion, the coset condition, and successive changes with a conserved weight in an abelian group. In the application take the quotient of $G_t$ by the ratio subgroup and use a length coordinate in the multiplicative version of the integers. The targets for the new coordinates absorb the fixed factor $n_0$. |
| §7.1 | `Williams.Length.multiplicity` bounds the number of inputs by the size of the image times $\sum_{i=0}^m\binom{\lvert B\rvert}{i}$. It assumes that an output determines surviving members of the input with at most $m$ members missing. |

The group proof assumes the stated coverage after deletions, the
congruences on earlier coordinates, and equality of the relevant weights.
Disjointness of the actual prime supports and the interpretation of their
weights as lengths are supplied by the article. The proof of multiplicity
takes the recovery map and loss bound as inputs. These files do not prove
the analytic estimates, the supply of primes, the Galois selection, or
the complete existence and asymptotic counting theorems.

[WilliamsRows.lean](WilliamsRows.lean) treats the product replacements
with actual finite sets of primes. In the namespace `AstraShunia.Growth`,
`ready_singleton` turns coverage after deletions and disjointness into the
one-modulus construction. `Ready.insert` combines disjoint rows without
changing the previously fixed residues. The equal-weight argument for
the prescribed number of factors is in [WilliamsLength.lean](WilliamsLength.lean).

For the applications in Sections 10 and 11, the earlier files below
include the prime-modulus polynomial congruence, the strong and enhanced
Baillie–PSW conclusions of Lemma 10.3, the local criterion of Proposition
11.3, and the Fibonacci and quadratic Frobenius deductions. They assume
the corresponding conditions on the factors. They do not construct the
families counted by Theorems 1.5 and 1.6.

## December 23 version

The following table uses the earlier numbering, also retained in the
module comments. The two [Prove2Me records](Prove2Me/README.md) are
documented separately. This project uses their statements as propositions.
Their solution proofs are not dependencies of the build.

| Paper | Lean source and scope |
| --- | --- |
| Theorems 1.1 and 1.5 | [Goals.lean](Prove2Me/Goals.lean) describes the two prior counting statements. In [WilliamsResults.lean](WilliamsResults.lean), `both_goals_of_second` proves the implication from the second count to both conclusions, preserving the exponent. The explicit numerical value of the exponent is outside the result. |
| Corollary 1.7 | In [WilliamsResults.lean](WilliamsResults.lean), `fibonacci_mr_of_83` proves the last-digit restriction, the strong base-2 condition and divisibility of `Nat.fib (n + 1)` from (1.2) and the prime classes modulo 240. It uses the Fibonacci doubling identity and the Lucas witness from Lemma 6.4. The theorem `fibonacci_mr_count` deduces the power lower bound for these Williams numbers from the second count with the empty set of additional primes. |
| Corollary 1.8 | [WilliamsFrobenius.lean](WilliamsFrobenius.lean) proves conjugation in a quadratic extension from (1.2) and the local nonsquare condition. It verifies both tests at their first parameters, including the gcd and nonsquare checks and the base-5 Fermat screen used in Underwood’s computations. The power lower bound follows from the first count. For the class 83 modulo 240 it also verifies the earlier Khashin rule with parameter 5. |
| Lemma 6.4 | [WilliamsTests.lean](WilliamsTests.lean) proves the equivalence of the two forms of condition (1.2). It gives explicit witnesses for the strong base-2 and strong Lucas tests with both parameter pairs and proves the enhanced congruences. |
| Proposition 6.5 and Proposition 9.1 | [WilliamsCongruences.lean](WilliamsCongruences.lean) proves the prime-modulus case for X − 1 used in Section 8, the local order criterion with signed quotient for X + 2, the upper bound on the order and two further sufficient conditions for the second congruence. |
| Proposition 7.1 and Lemma 7.2 | [WilliamsConditioning.lean](WilliamsConditioning.lean) proves the weighted selection of a modulus and a root at the end of Proposition 7.1 and the two bounds in the Bernoulli model for families closed under removing the prescribed coordinates. |
| Lemma 8.1 | [WilliamsMoments.lean](WilliamsMoments.lean) proves the even moment identity for collisions of ordered tuples, the lower bound from a character of large order up to a constant depending on the fixed moment, and coverage after deletions under the numerical collision and nonpower bounds. The estimates for the number of primes failing those bounds remain outside the proof. |
| Proposition 8.2, equation (8.6) | [WilliamsPrefixes.lean](WilliamsPrefixes.lean) proves the simultaneous residue count and bounds the number of bad draws using the reciprocal sum of each exceptional set. This allows the exceptional set to depend on the preceding prime factors. |
| Theorem 1.6 | [WilliamsResults.lean](WilliamsResults.lean) derives the infinite family, tests, polynomial congruence and one-sided limiting ratio from `AssemblySequence`. The sequence supplies the prime classes, (1.2), an unbounded modulus tending to infinity and the size estimates. |

The analytic estimates and prime selection in Sections 7–8, including Proposition
7.1, Lemma 8.1 and Proposition 8.2, have no complete local proof. The project
also leaves the new fourth-power range in Proposition 4.1 outside the finite
results below.

## Other supporting results for the earlier version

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
bash check.sh
```

[check.sh](check.sh) runs `lake build`, executes [Audit.lean](Audit.lean) and
replays all 18 compiled modules individually with `lake env leanchecker`.
The audit traverses axiom dependencies of all 108 listed results and permits
only `propext`, `Classical.choice` and `Quot.sound`. A proof of an implication
passes this audit while still requiring its stated hypotheses.

For an offline check with previously built dependencies, run
`bash check.sh /path/to/packages`. This directory must contain a Git
checkout of Mathlib and of each dependency named in `lake-manifest.json`,
with the compiled files under each package’s `.lake/build/lib/lean`.
The script checks all revision IDs, compiles the local sources in a
temporary directory and runs the same audit and kernel replays.
