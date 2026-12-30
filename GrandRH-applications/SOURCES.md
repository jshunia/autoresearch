# Source guide and proof dependencies

All links point to [constantterm/gln, revision 9924a353b78b](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). The [challenge](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) supplies the definitions and target statements. Its placeholder proofs are part of the specification. The [results file](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean) supplies the corresponding assembled theorems. The notes take their explicitly stated conventional hypotheses as assumptions. Source matching cannot decide whether the formal definitions have the intended mathematical meaning.

## What is used where

| Deduction in the notes | Inputs in addition to classical machinery |
| --- | --- |
| Hecke Theorems 1.2, 1.3 and 6.1 | Temperedness and RH for $\zeta$, $L(s,\pi_i)$ and $L(s,\pi_i\times\widetilde\pi_i)$, with the stated pole orders and factors. No joint independence between $\pi_1$ and $\pi_2$ is needed. |
| Hecke Theorem 7.2 | Each fixed irreducible character of each compact group has the specified analytic theory. There is no uniformity assumption in the character degree here. |
| Hecke Corollary 7.3 | Uses the uniform box theorem of the joint Sato–Tate note by way of Hecke Proposition 4.1. |
| Joint Sato–Tate Theorems 1.1, 1.2 and 7.1 | Hypothesis 2.1 for all characters, including conductor and gamma shift bounds. A product law for the concrete examples additionally uses identification of the joint group. Corollary 6.1 also uses primitive Dirichlet twists. |
| Nagao rank formula and Theorem 1.2 | Only the untwisted part of Hypothesis 3.1, together with the classical divisor Tate theorem and semisimplicity for K3 surfaces over number fields. |
| Nagao Theorem 1.1 for a specified splitting field | Hypothesis 3.1 for its finite character twists. |
| Nagao Theorem 6.2 without a specified splitting field | Hypothesis 3.1 for finite-image rational twists of dimension up to $h=18-b$ unramified off the excluded set. The Kummer example needs only two one-dimensional tests. |

## Hecke signs

- [`Results.ramanujan_selberg`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L127-L130) and [`Model.Ramanujan`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23632) give the intended tempered local parameters.
- [`Results.riemann_hypothesis_standard_and_pairs`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L132-L136) includes the [standard and pair clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22046-L22073). The tensor with the dual gives the square of a real trace at every good prime power.

**Proof checks.** The quadratic polynomial is a signed lower bound. The argument never multiplies two signed lower bounds. It uses the second one only after restricting to actual eligible first primes. Section 4 integrates the second prime count against the first over a free real variable, then decomposes a sharp interval into triangles and two end strips. The Selberg sieve controls how many ordered pairs can contribute to any one sum.

## Joint Sato–Tate

- [`Results.cusp_forms_equiv_irreducible_representations`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L157-L163) includes the global correspondence. See [`Param.IsParameter` and `Bijection`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23065-L23089), [`Param.OverField`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23120-L23133) and the [Weil–Deligne description](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23206-L23218).
- [`Results.riemann_hypothesis_automorphic_and_sato_tate`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L178-L187) includes [`Name.OverField`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25540-L25545), the [untwisted criterion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25415-L25425) and the [joint and product clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25450-L25464). For elliptic curves, the identification also uses automorphy of $H^1$ and Faltings' theorem.
- [`PrimeSum`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19933-L19934) is a fixed-function estimate. The uniform dependence on the degree and frequency in Lemma 3.1 is derived separately, using the conductor and gamma bounds in Hypothesis 2.1.

**Proof checks.** Inertia has finite image in the fixed compact Lie group, so the highest wild break stays bounded as the character varies. At infinity the Casimir bound controls the shifts. In Section 5 the omitted products of cutoffs are covered by positive tail majorants, including the cases of endpoints. Coefficient bounds are common to all boxes in Theorem 1.1, so the supremum can precede the mean square. In the relative estimate of Theorem 1.2 the box is fixed during integration in the starting point.

## Nagao averages

- [`Results.purity_and_riemann_hypothesis`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L146-L150) includes [`Field.PureRepresentations`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24284-L24285). This is a different entry point from the standard automorphic RH assertion.
- [`IsLFunction`, `IsCompatible` and `IsGaloisSide`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24241-L24267) connect the local factors, purity, pole and [Artin conductor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L19619-L19623). The [archimedean and completion clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24120-L24162) determine the shifts and pole clearing.
- [`IsTateMultiplicity`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24169-L24181) uses [`Occurs`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21822-L21825), which counts composition factors. Semisimplicity allows the use of invariant subspaces in the proof.

**Proof checks.** A geometrically reducible fibre contributes its Frobenius-fixed components to the surface count. Dropping the singular fibres changes the exact finite statistic. After removing the zero section, fibre class and nonidentity components, the transcendental summand contributes no invariants even after a finite extension. The explicit formula uses the full local factors before removing the excluded places and higher powers. The sufficient cutoff uses natural logarithms and the discriminant factor in the conductor.

## Independent supplement

The [two-prime supplement](output/pdf/legendre.pdf) uses no analytic conjecture in Sections 1–4. The classical inputs are the [Ahlgren–Ono–Penniston character sum](https://uva.theopenscholar.com/files/ken-ono/files/065.pdf) (Theorem 2.1), the [rational singular moduli list](https://arxiv.org/abs/1410.1806) (Table 1), the characteristic-zero Tate theorem for K3 surfaces, Faltings' theorem, modularity of rational elliptic curves and the [Liu–Ye prime number theorem](https://doi.org/10.4310/PAMQ.2007.v3.n2.a4) (Theorem 2.3). For comparison with the method of two reductions see [van Luijk](https://arxiv.org/abs/math/0506416) and [Charles](https://arxiv.org/abs/1111.4117) (Proposition 18).

Section 5 checks the finite method of the Nagao paper under its additional analytic hypothesis. The unconditional classification is consulted after the finite character estimates. An error radius of 0.799 exceeds one half. The calculation must also bound the distance to the closest integer, which it does by 0.036 in every case. The two bounds sum to less than one, so the next nearest integer is excluded. A second AI agent reviewed the two-prime argument and the small-prime table. This is a limited check and the work remains open to human review.

## Scope of the computational checks

The checks described in the [README](README.md) use the exact revision above. They do not invoke `lake`, Lean, a kernel checker, or any remote service. The file hashes and checked source ranges are recorded in [checks/lean_sources.py](checks/lean_sources.py). The script checks the named source ranges, all direct declaration links in the source guide and TeX files, and the pinned revision in each manuscript. The revised Nagao and joint Sato–Tate preprints cite the pinned repository in their bibliographies and use this guide for the line-by-line references. It does not attempt a proof dependency graph or an audit of the Lean solution.

