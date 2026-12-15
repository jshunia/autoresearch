# Beal’s conjecture: handoff for Codex

Research snapshot: December 14, 2026, Eastern time. **No unconditional proof.** The goal is a proof independent of Zhou I–II and IUT, including any indirect use through a classification. Keep work private; do not publish or push it without an explicit request.

## Start here

Use Joseph M. Shunia’s [BealConjecture directory](https://github.com/jshunia/autoresearch/tree/main/BealConjecture), its [replay guide](https://raw.githubusercontent.com/jshunia/autoresearch/main/BealConjecture/README.md), and its [dependency table](https://raw.githubusercontent.com/jshunia/autoresearch/main/BealConjecture/ASSUMPTIONS.md). Pin the repository commit before using it. The repo points to the corrected **beal-conditional-master.pdf** and source; [beal_conditional_preprint.pdf](https://github.com/jshunia/autoresearch/blob/main/BealConjecture/beal_conditional_preprint.pdf) is a companion link. This bundle records the separate effort to remove those dependencies. It does not supersede the conditional manuscript or independently certify every cited theorem.

**Codex assignment:** Choose the blocker with the best chance of removing an unbounded portion of the kill list. Start with D, the remaining repeated-prime branch, or A, uniform nonvanishing of the cubic–quartic obstruction. Prove one precise claim, or give an exact obstruction and a next claim that survives it. Do not extend a list of tested exponents merely to increase the count. Use experiments to distinguish structural hypotheses, produce finite base cases after a proved cutoff, or replay a required arithmetic certificate.

## What the conditional proof does and does not cover

The repository reports a complete **conditional** computer-assisted reduction to four signatures: (3,4,p), (3,5,p), (3,7,p), (4,5,p), plus imported small-exponent classifications. Zhou I and II are used for the signature reduction and for logarithmic-height, odd-part-height and valuation inequalities **inside** the finite replays. Replacing the first occurrence of a height bound does not remove these later uses. Some imported results have separate dependencies, notably the cited (2,5,7) classification through Putz. The corrected companion removes a general weak Serre modularity input from the quartic–quintic proof by a separate modularity argument; that does not remove Zhou.

- The repo’s frontier archive covers (3,4,p), (3,5,p), and upper tails of (3,7,p), (4,5,p), under the stated inputs.
- For (4,5,p), p=11 through 31 is covered by the dedicated quartic–quintic replay; p≥37 by the frontier archive under the conditional bounds.
- For (3,7,p), use the frontier archive for p≥43, the dedicated 29–41 and 23 replays, and the corrected two-stage cubic–seventh note for p=11,13,17,19. The auxiliary q=p entry at p=13 is skipped, not tested.
- A successful replay certifies the advertised arithmetic given its inputs. It does not prove the imported inequalities, modularity or local types. Keep assertions enabled.

## Kill list independent of the Zhou reduction

For a primitive positive counterexample A^x+B^y=C^z with all exponents at least 3, pick an odd prime dividing each exponent when one exists; otherwise mark it 4. Absorb the remaining factors of the exponent into its base. Treat bases equal to 1 separately (elementary cases and Catalan–Mihăilescu); track signs when permuting terms, especially fourth powers. Equal marks give FLT; the other standard reductions involving two fourth powers or a repeated odd exponent and a 3 or 4 must be recorded with their exact sign conventions and sources. The working list has five residual buckets, plus an external audit:

| ID | Signature | Checked progress | What remains |
|---|---|---|---|
| A | (3,4,p) | CM/Hecke exclusions in several fixed Chebotarev sets; an exact prime-level Hecke criterion on p≡17 mod 24; sparse-support constraints on divisibility by p. | Prove a uniform nonzero witness or handle every vanishing case; cover prime classes outside the current theorem. |
| B | (4,p,q), p≠q≥5 | Most work is on (4,5,p); several whole local branches and squareclasses excluded. | For (4,5,p), the three branches below; for two distinct primes ≥7, no general exclusion. |
| C | (3,p,q), p≠q≥5 | The repo has conditional (3,5,p)/(3,7,p) replays and relevant modular inputs. | Audit the standalone modular inputs, then remove all uses of conditional bounds; the higher distinct-prime part remains. |
| D | (p,p,q), p≠q≥5 | Class-independent congruences for fixed q, plus a projective descent for arbitrary p,q under stated local and class-group conditions. | Remove class-group conditions or attack their complement; cover q∤X+Y and p-divisible branches uniformly. |
| E | (p,q,r), distinct primes ≥5 | No general exclusion established in this work. | Rebuild a reduction or obtain a uniform constraint on the large exponents. |
| F | (3,3,e), e=4 or prime ≥5 | Jaswal’s Theorem A claims the general two-cube result. | Independently audit the claimed theorem and its dependencies before deleting this bucket. |

An exclusion under a condition on p, a base residue, or a squareclass removes only that subset. A density bound removes an infinite set, but it does not remove its exceptions. Do not combine the finite conditional and unconditional coverage tables.

## A. Cubic–quartic: Hecke nonvanishing, not a larger sweep

Use the Frey point on the j=0 comparison and level lowering to force opposite-index correlations of CM digit and slope arrays to vanish. The CM-digit construction has exact divided-by-13 normalization; it is not the reduction of an uncorrected classical trace. Fix L=13 as the auxiliary prime, weight 182, and use the 61-entry triangular level-3 evaluation at (x₀,Δ,t)=(-8,-1728,-243). The wide scalar tests use (T_r−r−1)Θ_R, r∈{2,3,5,7}, on rank-four level-p even Gram forms, and include p≡1 mod 13. A nonzero test excludes the relevant p and any exponent m divisible by p in the same Frey setup. Read the exact hypotheses in **technical/A-hecke.md**. The fixed-auxiliary-prime work also gives independent Chebotarev subsets; anchor examples include 521, 593, 1553, 233. A fixed nonzero Frobenius value does not imply that all possible Frobenius values are nonzero.

Reproducibility checkpoints, **not an exponent cutoff**: for eligible p≥41, p≡17 mod 24, all 103 through 6,500 were certified, and 13 more through 7,500. The one uncompleted test in the latter interval, 7,481, hit a resource guard rather than giving a zero. The r=2 zero cases include 2729, 2801, 4049, 4937, 6113 and 6833; all are rescued by r=3 in the replay. Include these as negative controls for a single-tester assertion. The supplied wider C++ code is a high-memory exact replay, not a suggested next sweep. See **technical/A-structure.md** and **technical/A-frey-support.md** for geometric and arithmetic constraints.

Three possible next steps, in order:

1. Prove at least one of the testers is nonzero, or prove the full Hecke element is nonzero without using that finite test set. Use the all-shifts statement, the geometric jet-rank lower bound and the half-turn Fricke injectivity, rather than assuming generic independence. In the special p+1=6r case the known sufficient residual-degree criterion is r>2040(D+B+2); D is not controlled uniformly.
2. For the fixed weight-182, level-3 progression p≡17 mod 24, p≡1 mod 13, isolate an actual independent residual SL₂(F₁₃) factor or a top congruence layer on which the functional is nonzero. Conditional on an independent determinant fibre, any specified trace has probability at most 1/12: for each diagonal entry a the equation for the off-diagonal pair is bc=a(t−a)−δ. A full additive trace-zero layer gives 1/13 if the trace pairing is nontrivial. **The required image, independence and nonzero coefficient are not proved.** Even a successful density upgrade will not kill the exceptions.
3. Exploit the comparison elliptic curves 27a and the fixed non-CM curve y²=x³−32x+64 using the division-polynomial support constraints. They force many disjoint prime packets and a lower height bound but no contradiction to date.

**Do not repeat:** fixed-angle CM tests do not bound all projective rotations; the two determinant-coset permutation spans can coincide in characteristic 13; the rank-five theta-neighbour expression is ramified at the variable p. Its quadratic space has local Witt index 1 at p, unlike any fixed finite list of rational quinary spaces at almost all p. That rules out the naive unramified fixed-lattice identification, not every mod-13 approach.

## B. Quartic–quintic, both orientations

Write X⁴−τ z^p=V⁵, τ=±1, for the primitive signed cases considered, with p≥7. The surviving partitions in this work are:

- **B1: 30p|z.** The audited v30 result is 5|z ⇒ 30p|z. In particular 5|z but 30∤z, and 30|z but p∤z, are excluded. The second CM specialization is at the sextic parameter 243X⁴−242V⁵. Earlier genus-two and isogeny calculations give forced prime support and log z≫p³; these are lower bounds, not a height cap.
- **B2: 2|z, 5∤z.** Excluded, both signs, p≥7 by the audited v21–v22 local irreducibility and exact Hecke comparisons. Do not conflate irreducibility modulo the prime over 5 with irreducibility modulo p.
- **B3a: gcd(z,10)=1, V odd.** One CM comparator survives. For p≥11 the branch forces 2·3·7·11·31·191|X and z≡±1 mod 5, with further restrictions in the proof.
- **B3b: gcd(z,10)=1, V even.** Forces 348|V, and 11|V for p≥11; two comparison types survive. The reciprocity and fifth-power restrictions are useful necessary conditions, not an exclusion. Fixed finite local tests can be met simultaneously by suitable control primes.

Classical reductions kill the squareclasses +s², −s², and −2s² of the base raised to the odd exponent in the quartic situations covered by Bennett–Skinner and Bennett–Ellenberg–Ng (check signs and exponent hypotheses). The additional +2s² result has specific scope: V=2s², B3b, p≡1 or 3 mod 8 with p=11 or p>13. The independent negative-three result in **technical/B-negative-three.md** gives the primitive nontrivial equation X⁴+3B²=z^p no solutions for p≥7; it covers both parities of B and uses Dieulefait–Jiménez Urroz for p>131. The small-prime proof uses a 3-division resolvent, the precise conductor and Cartan alternatives, and exact modular-symbol checks. Audit priority separately before making novelty claims; it is not a closure of the general quartic family.

Next: either exploit the surviving comparator globally (especially B1 after p|z) or derive a usable upper height bound strong enough to contradict the existing support lower bound. In B3, keep the signed cases and prime 5 local types separate. See **technical/B-quintic-reciprocity.md** and the cumulative v30 manuscript and replay. The cumulative manuscript includes earlier exploratory arguments; use the audited branch statements and confirm the predicates they actually require.

## D. Repeated-prime signature: two independent ways in

Set S=X+Y, H=(X^p+Y^p)/S and δ=[p|Z]. For X^p+Y^p=Z^q with distinct primes p,q≥5 and coprime X,Y, the signed normalization is
S=p^{δ(q−1)}s^q, H=p^δt^q, Z=p^δst,
with primes of t congruent to 1 modulo 2p. Handle nonzero variables throughout.

**Class-independent local route.** The periodic Stickelberger method uses a normalized local logarithm, additive period q(q−1), and the anti-principal Stickelberger annihilator. The exact table excludes q∈{5,7,11,13,17,19,23}, p>q, p≢±1 mod q, q∤XYZ and p∤Z. When p|Z the same branch gives X≡Y mod q² and a prescribed lift of p to mod q²; when q|XY, it forces q²|XY in the stated range rather than excluding it. For p≡−1 mod q there are separate outcomes, not the same table. See **technical/D-local-stickelberger.md** for the exact statements and replay. A circulated stronger Mihăilescu argument ([arXiv:2509.18275](https://arxiv.org/abs/2509.18275)) is not an input: the claimed splitting inference fails in the r=2, p=13, q=5 control, and the product-divisibility step needs coprimality.

**Projective descent.** For q|S, and either p∤Z or −1∈⟨p mod q⟩, construct qth roots of carefully chosen real ratios. The first Kummer obstruction is only a specified cyclotomic class-group component, not the full class number. The descent then strictly decreases the number of primes outside pq in the positive support of 1+u^q, without enlarging the field. If p≡1 mod 4, an extra involution makes the start and the terminal descent use opposite p-signs of the class group. If q≡1 mod 4 only the terminal q-characters e≡3 mod 4 occur; otherwise impose the odd-character terminal tests. See **technical/D-projective-descent.md** for the general criterion, local checks, and exact annihilator code. For q=5 it certifies 106 of 124 eligible primes 13≤p<1000, only for 5|Z. The substantive gain is the uniform rule with explicitly named class conditions; the finite count is a replay. The (p,q)=(73,13) and (29,17) controls pass the paired test even though the standard terminal test fails. Do not pair the anti start with the restricted terminal test unless you prove the extra involution property.

**Best immediate D task: the complement 10p|XY in (p,p,5).** The following is the working reduction, not an exclusion. Under the relevant local hypotheses with q²|XY, p|XY and p≢1 mod q, we have S=s^q. If the anti and real initial class tests pass, the ratio (X+ζ_p Y)/S is a qth power: use the real norm, which is 1 modulo sufficiently high q-adic precision, and the anti ratio, then use gcd(2,q)=1. The integral qth root of X+ζ_p Y has the same residue as s at 1−ζ_p, since qth powering is injective on F_p. Thus it glues with s in Z[C_p] ≅ Z ×_{F_p} Z[ζ_p], producing B^q=X+Yg for g of order p. The real class test alone yields a reciprocal group-ring root of (X+Yg)(X+Yg⁻¹).

Try to prove a genuine upper bound or impossibility from this extra structure. A checked necessary condition for the first group-ring root: every prime ℓ≡1 mod pq with ℓ<(p−1)² divides XY. Otherwise X+Yu is a qth power or zero for all u in the subgroup H⊂F_ℓ× of order p; a nontrivial order-q character has sum ≥p−1 over these values, but expanding 1_H in multiplicative characters bounds the same sum by √ℓ via Jacobi sums. This gives compulsory support only. A reciprocal-circulant Fourier/resolvent argument may also give a large lower height bound via denominators and a nonzero opposite coefficient. **That argument is a candidate until its nonvanishing, local series uniqueness and valuation estimates are checked.** Neither support nor a lower height bound kills the branch by itself.

If attacking the omitted p-residue cases in the projective descent: when p|Z, the initial exponent M at p is −p modulo q in the anti start and −2p in the real start. If μ_q survives in the real residue field, merely changing which cyclotomic factor is selected does not make all radicand valuations multiples of q. Either construct a correction preserving q-adic improvement and prime-support decrease or attack that branch independently.

## ABC replacement: what would be sufficient

[OpenAI’s abc manuscript](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf) and its [effective Vojta companion](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) are a distinct route, not a proved drop-in replacement for Zhou. Their release includes an explicit bound, but the bound explored in this project did not yield an exhaustible range or the fine local inequalities the existing replay uses. Do not claim ineffectivity just because a bound is too large to run.

For a nontrivial primitive solution let H be the largest absolute powered term after moving the signs to get positive a+b=c. Then rad(abc)≤H^s where s=1/x+1/y+1/z. If an accepted theorem gives H≤Kε·rad(abc)^{1+ε}, and (1+ε)s<1, it yields log H≤log Kε/[1−(1+ε)s], hence each exponent ≤log H/log 2 for bases at least 2. This gives a formal bound when there is a uniform gap and an explicit Kε. It does not give the **usable** cutoff or an odd-part/valuation inequality. A much stronger target is an explicit height inequality tailored to these marked Frey families or a direct local inequality with the same left-hand side and numeric margin as the Zhou input. Compare against every downstream call site in ASSUMPTIONS.md, not only the initial signature reduction. There is **no usable finite cutoff established for the remaining IUT-free kill list**.

## Sources to have open

- Zhou: [Part I, arXiv:2503.14510](https://arxiv.org/abs/2503.14510) and [Part II, arXiv:2510.05448v2](https://arxiv.org/abs/2510.05448v2). Dependency references only on the unconditional track.
- [Darmon–Merel, Winding quotients and some variants of Fermat’s Last Theorem](https://perso.imj-prg.fr/loic-merel/wp-content/uploads/merel-pub/winding.pdf); [Siksek’s generalized Fermat survey](https://samirsiksek.github.io/siksek.github.io/papers/bealconj.pdf) is a navigation and attribution aid. Check the original source for each dependency claimed in a proof.
- [Cazorla García–Koutsianas–Villagra Torcomian, arXiv:2605.02632](https://arxiv.org/abs/2605.02632), especially Theorems 3.3 and 4.1 as used in the repo; follow the repository’s separate quartic–quintic modularity supplement and dependency table.
- [Bennett–Skinner, Ternary Diophantine Equations via Galois Representations and Modular Forms](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/ternary-diophantine-equations-via-galois-representations-and-modular-forms/EE8F7CB50159F52DE5CCA7350CD8936C); [Bennett–Ellenberg–Ng, A⁴+2^δB²=C^n](https://people.math.wisc.edu/~ellenberg/BeElNgdraftFINAL.pdf).
- [Dieulefait–Jiménez Urroz, modular Q-curves](https://arxiv.org/abs/math/0611663), Theorem 1; [Ellenberg, Q-curves and A⁴+B²=C^p](https://arxiv.org/abs/math/0311497); [Le Fourn, quadratic Q-curve surjectivity](https://arxiv.org/abs/1212.4713). Use exact field, isogeny degree, reduction type and prime ranges, not a generic Cartan assertion.
- [Jaswal, x^p+y^p=z^5 with class numbers](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf), Theorems 4.5–4.6 and §§10–11; [Jaswal, x^5+y^3=z^p](https://manvirjaswal.github.io/papers/x5-y3-zp/); [Jaswal, two cubes](https://manvirjaswal.github.io/papers/x3-y3-zn/jaswal-x3y3zn.pdf), Theorem A, audit outstanding. For D, also Washington, *Introduction to Cyclotomic Fields*, Thm. 6.10 (integral Stickelberger annihilator).

## Acceptance checklist for the next run

1. Give the exact statement first: signature, sign convention, prime range, hypotheses on bases and class groups, and which part of the kill list changes.
2. Separate **proved uniformly**, **conditional on named input**, **finite arithmetic certificate**, **necessary condition**, and **not established**.
3. Save an inspectable proof and deterministic replay where needed. Include controls that fail, including previously false assumptions. Seed random exploration but use exact certificates for theorem claims.
4. If using an exponent cutoff, give its numerical value, mathematically justified coverage, and realistic enumeration cost. Otherwise work on a uniform theorem.
5. If an entire bucket is closed, reconcile coverage including unit bases, permuted signs and the small prime exceptions against the original problem. Do not label a partial exclusion a proof of Beal.

## Bundle map

The main handoff is this README. The technical appendix contains the mathematical derivations needed to restart A, B and D. In each appendix, statements explicitly marked conditional or pending are not results. The replay folder includes selected exact arithmetic checks, not a replacement for the proof or for the repo’s separate conditional replays. See **REPLAY.md** for commands and expected outputs.

See **IN-PROGRESS.md** for the proposed quantitative Chebotarev improvement and the reciprocal-circulant size and support bounds. They are not counted as completed exclusions at this snapshot.
