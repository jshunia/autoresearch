# Lean proofs for *Infinitely many Williams numbers*

This project formalizes Joseph M. Shunia’s December 28, 2026 manuscript
*Infinitely many Williams numbers* across 35 Lean 4 modules sharing the same
Lean and Mathlib versions. [Audit.lean](Audit.lean) checks 235 declarations
(permitting only `propext`, `Classical.choice`, and `Quot.sound` — zero custom
`axiom`s, zero `sorry`s, and zero `native_decide`s).

All algebraic, combinatorial, sieve, Fourier, Kummer-theoretic, exact-length,
Frobenius-class, and primality-test arguments of Sections 1–11 are proved
completely in Lean; the six cited external analytic number theory results
(ERH Dirichlet character sum bound, Dickman smooth-number mass and character
sums, Hughes’s single-shift comparison theorem, Grenié–Molteni + ERH prime
ideal theorem, Kronecker–Weber/Serre/Bach–Sorenson Chebotarev bound, and
classical Mertens/PNT estimates) are packaged explicitly as the pure-`Prop`
hypothesis structure `Williams.Analytic.AnalyticInputs` in
[WilliamsAnalyticInputs.lean](WilliamsAnalyticInputs.lean). Every main theorem,
proposition, and corollary of the December 28 manuscript is exported end-to-end
conditional solely on `AnalyticInputs` in
[WilliamsMainTheorems.lean](WilliamsMainTheorems.lean).

## December 28 revision — End-to-End Main Theorems and Sections 3–9

| Passage | Lean statements and modules |
| --- | --- |
| **End-to-End Main Theorems** (Theorems 1.1, 1.4, 1.5, 1.6, 2.3, 2.5; Corollaries 1.2, 1.3, 2.6, 10.2, 11.2, 11.5; Proposition 11.4; Perrin Q-signature (11.7); Prove2Me Goals 1 & 2) | In [WilliamsMainTheorems.lean](WilliamsMainTheorems.lean), conditional solely on `Williams.Analytic.AnalyticInputs`: `thm_common_of_analytic` (Thm 2.3), `thm_1_1_of_analytic` (Thm 1.1), `cor_1_2_of_analytic` (Cor 1.2), `cor_1_3_of_analytic` (Cor 1.3), `thm_nonunits_of_analytic` (Thm 2.5), `thm_classification_of_analytic` (Thm 1.6), `cor_minimum_v2_of_analytic_even` & `cor_minimum_v2_of_analytic_odd` (Cor 2.6), `thm_simultaneous_of_analytic` & `prove2me_goals_of_analytic` (Thm 1.4, Cor 10.2, Perrin (11.7), Fibonacci–MR, Prove2Me Goals 1 & 2), `thm_growing_of_analytic` & `thm_growing_sequence_of_analytic` (Thm 1.5), `cor_missing_fixed_of_analytic` & `cor_missing_subset_of_analytic` (Cor 11.2), `prop_cubics_of_analytic` (Prop 11.4), and `cor_strong_frobenius_of_analytic` (Cor 11.5, bridging `IsArithFrobAt` on splitting fields over $\mathbb{Q}$ to simultaneous Miller–Rabin and strong Lucas tests). |
| **Section 3** (Analytic interface, Lemmas 3.1–3.4, Proposition 3.5) | [WilliamsAnalyticInputs.lean](WilliamsAnalyticInputs.lean) defines `AnalyticInputs` and `frobClass` and proves unconditional Euler products (`prod_one_sub_inv_sq_ge`, `prod_prime_presieve_ge`, `prod_cost_euler_le`), Selberg/Bonferroni bounds (`selberg_prod_log_bound`, `sieve_conditioned_two_sided`, `bonferroni_alternating_error`), and multiplicative expansion of union-of-lifts sets (`global_allowed_mult_expansion`). [WilliamsSmooth.lean](WilliamsSmooth.lean) proves Lemma 3.2 (`smooth_ap_equidistribution`), Hughes transfer (`weighted_hughes_transfer`, `union_of_lifts_hughes_transfer`), Lemma 3.3 (`presieve_progression_lower`), Lemma 3.4 (`divisor_cost_sum_bound`, `selberg_sieve_constant_4000`), and Proposition 3.5 (`single_shift_lower_bound`). [WilliamsSieveBound.lean](WilliamsSieveBound.lean) proves the full multi-scale Selberg sieve upper bound (`lem_sieve_upper_bound`, Lemma 3.6). |
| **Section 4** (Propositions 4.1(i)–(ii), Lemma 4.2) | [WilliamsWindows.lean](WilliamsWindows.lean) proves the 8th-moment polynomial certificate (`eighthCoeff_cert_217_218`), `gamma0_log_bounds`, both window supply propositions `prop_windows_i` (Prop 4.1(i)) and `prop_windows_ii` (Prop 4.1(ii)), sign/modulus selection (`sign_selection_exists`, `select_common_A0`), and the full Section 4.3 reserve construction (`lem_reserve`, Lemma 4.2). |
| **Section 5** (Lemmas 5.1–5.4) | [WilliamsProductGroup.lean](WilliamsProductGroup.lean) proves Dirichlet-character extension and index identities (`exists_addChar_extension`, `card_addChar_trivial_on_eq_index`), second-moment mean bounds (`lem_means_second_moment`, Lemma 5.1), ratio-subgroup pruning (`lem_prune_ratio_group`, Lemma 5.2), Fourier subset-product coverage (`subset_products_of_fourier_lt_one`, `lem_sample_pair_coverage`, Lemma 5.3), and deletion (`lem_delete_sublist`, Lemma 5.4). |
| **Section 6** (Lemma 6.1, Proposition 6.2, Corollary 6.3) | [WilliamsKummer.lean](WilliamsKummer.lean) proves Kummer degree (`kummer_degree`), root discriminant (`kummer_root_discriminant`), complete splitting criterion (`kummer_splits_completely_iff`), and the prime-splitting estimate (`lem_kummer_split_estimate`, Lemma 6.1). [WilliamsNewPrime.lean](WilliamsNewPrime.lean) proves the collision moment (`lem_collision_moment`), exceptional-residue bound (`prop_residue_exceptions`, Prop 6.2), and short-interval exception bound (`cor_short_exceptions`, Cor 6.3). |
| **Section 7** (Proposition 7.1, §7.1 multiplicity) | [WilliamsAssemblyBridge.lean](WilliamsAssemblyBridge.lean) proves dyadic exceptional reciprocal sums (`dyadic_bad_reciprocal_sum`), good pair-draw existence (`exists_good_pair_draws`), the full prime-row assembly (`prop_assembly`, Prop 7.1), and reference-choice counting (`count_reference_choices`, §7.1). |
| **Section 8** (Lemmas 8.1–8.2, Proposition 2.2) | [WilliamsExactLength.lean](WilliamsExactLength.lean) connects `LocalPrescription` to Section 4 windows (`localPrescription_window_i`, `localPrescription_window_ii`), builds the pre-modulus character group (`preModulus_group`, `coset_of_preModulus`), proves the extra-factor and auxiliary-prime lemmas (`lem_extras`, `choose_auxiliary_prime`, Lemmas 8.1–8.2), and proves **Proposition 2.2** (`prop_local_main`). |
| **Section 9** (Theorems 9.1(i)–(ii)) | [WilliamsFrobeniusClass.lean](WilliamsFrobeniusClass.lean) proves the local-lift bounds (`common_local_lift_bounds`), Frobenius-class retention + Chebotarev auxiliary congruence + assembly, and both parts of **Theorem 9.1**: fixed-modulus/varying-field (`thm_frob_i`) and growing-modulus (`thm_frob_ii`). |

## December 28 revision — Algebraic and local core (Sections 1–2, 10–11)

| Passage | Lean statements and assumptions |
| --- | --- |
| Corollaries 1.2 and 1.3 | In [WilliamsAlgebra.lean](WilliamsAlgebra.lean), `IsWilliams`, `IsFullWilliams`, and `InW` formalize $\mathcal{W}$, $\mathcal{W}^*$, and $\mathcal{W}_\nu$. `corollary_1_2` proves Williams’s Lucas property for $\Delta = -4$ (and general `IsWilliams.lucasU_dvd`). `isFullWilliams_component_frobenius`, `isFullWilliams_carmichael_order_two`, and `howe_criterion_order_two` prove the prime-component Frobenius action on all 2-generated commutative $\mathbb{Z}/n\mathbb{Z}$-algebras (including nilpotents) and Howe’s order-two Carmichael property (with the idempotent component decomposition adapted from V. Mele’s Apache-2.0 Prove2Me formalization). |
| Sections 1–2, necessary conditions | In [WilliamsLocal.lean](WilliamsLocal.lean), `full_odd` proves odd cardinality using the gcd of the numbers $p^2-1$. The structure `Ordinary` assumes a product of more than one distinct odd prime and the two Williams divisibilities. Its theorems exclude 3, give the common class modulo 12, give the even restrictions modulo 24 and 5, treat the cofactor at 5, and prove the even common-class obstruction. |
| Section 2, local prescriptions, Theorems 1.1, 1.6, 2.3, 2.5, Lemma 2.4, Corollary 2.6 | [WilliamsProgressions.lean](WilliamsProgressions.lean) defines `sPart`, `LocalPrescription`, and the CRT assembler `crt_assemble`, and proves the even common-class obstruction, odd-power remarks, valuation criterion (2.11), and all $\varphi(n) \mid (n-1)^2$ bounds (`totient_dvd_sq_bounds`). [WilliamsCommon.lean](WilliamsCommon.lean) proves the local lift of Theorem 2.3 (`common_local_lift`) and deduces Theorem 1.1 (`theorem_1_1_of_common_count`) from the fixed-length count. [WilliamsLifts.lean](WilliamsLifts.lean) proves Lemma 2.4 (`lemma_2_4`), the complete necessity/sufficiency finite congruence criterion of Theorem 2.5 (`nonunits_necessity`, `nonunits_sufficiency`, `nonunits_mod25_examples`, `prime_divisor_criterion`), the even-length classification of Theorem 1.6 (`classification_even_iff`), and the local constructions and full-congruence obstruction of Corollary 2.6 (`cor_minimum_local_even`, `cor_minimum_local_odd`, `cor_minimum_no_full_of_ge4`). |
| Lemma 4.2 | In [WilliamsReserve.lean](WilliamsReserve.lean), `Williams.Reserve.label_bound` uses a common lower bound $b$ on $\min(y,\ell_i)$. `large_reserve` proves $\lvert S\rvert A b^K\le \lvert F\rvert 2^K X H_X^{K+1}$, where $H_X$ is a harmonic sum and $F$ has one cofactor and one tuple of interval indices. `common_multiple` and `common_multiple_size` give divisibility and a bound $X^{Ky}$ for a product of whole intervals with endpoints at most $X$. In the paper one may take an integer upper bound for $2x$ here. |
| Lemma 5.4 | In [AstraWilliamsCorrection.lean](AstraWilliamsCorrection.lean), `AstraShunia.retain_identity_coset` gives the retained set and the strict deletion bound. |
| Proposition 7.1 | In [WilliamsLength.lean](WilliamsLength.lean), `Williams.Length.pick_in_coset` chooses one entry per pair. `rows` corrects successive coordinates by disjoint choices. `assemble` combines deletion, the coset condition, and successive changes with a conserved weight in an abelian group. In the application take the quotient of $G_t$ by the ratio subgroup and use a length coordinate in the multiplicative version of the integers. The targets for the new coordinates absorb the fixed factor $n_0$. |
| §7.1 | `Williams.Length.multiplicity` bounds the number of inputs by the size of the image times $\sum_{i=0}^m\binom{\lvert B\rvert}{i}$. It assumes that an output determines surviving members of the input with at most $m$ members missing. |
| Sections 10–11.2, Proposition 10.1, Corollary 10.2, Theorem 1.5, Lemma 11.1, Corollary 11.2, Proposition 11.3 | [WilliamsReciprocal.lean](WilliamsReciprocal.lean) proves Proposition 10.1 (`prop_reciprocal`, with `GaloisField p 4` Frobenius patching adapted from V. Mele’s Apache-2.0 Prove2Me formalization), Corollary 10.2 (`cor_fixedagrawal_local`), the growing-modulus deduction of Theorem 1.5 (`thm_growing_from_frob`), Lemma 11.1 (`lem_universal`), Corollary 11.2 for fixed $r$, $r=4$, $r=3$, and general nonempty prime subsets $R \subseteq (y/2, y]$ (`cor_missing_fixed_odd_prime`, `cor_missing_four`, `cor_missing_three`, `cor_missing_local_lift`), and kernel-verifies $\tau_{83,5} = 689$ (`tau_83_5_eq_689`, without `native_decide`). |
| Sections 11.3–11.6, Proposition 11.4, Perrin Q-signature (11.7), Corollary 11.5 | [WilliamsCubics.lean](WilliamsCubics.lean) proves arbitrary finite Miller–Rabin base refinement (`miller_rabin_bases_of_class`, `refine_class_fixing_bases`), necessity and sufficiency of the no-odd-square-product discriminant criterion in Proposition 11.4 (`prop_cubics_necessity`, `exists_class_jacobi_eq_neg_one`, `typeQ_frobenius_of_fullWilliams`, `prop_cubics_sufficiency`, `prop_cubics_iff`), all six bilateral Perrin Q-signature entries of (11.7) (`perrin_q_signature`, `perrin_of_cor_fixedagrawal`), and the algebraic core of Corollary 11.5 (`v2_sq_sub_one_of_fullWilliams`, `cyclic_two_pow_root_iff_order_v2`, `strong_linear_of_common_v2`, `strong_lucas_of_common_v2`, `strong_frobenius_partition`). |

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
replays all 35 compiled modules individually with `lake env leanchecker`.
The audit traverses axiom dependencies of all 235 listed results and permits
only `propext`, `Classical.choice` and `Quot.sound`. A proof of an implication
passes this audit while still requiring its stated hypotheses.

For an offline check with previously built dependencies, run
`bash check.sh /path/to/packages`. This directory must contain a Git
checkout of Mathlib and of each dependency named in `lake-manifest.json`,
with the compiled files under each package’s `.lake/build/lib/lean`.
The script checks all revision IDs, compiles the local sources in a
temporary directory and runs the same audit and kernel replays.
