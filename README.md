# autoresearch

Mathematical preprints by Joseph M. Shunia, with LaTeX sources and accompanying Lean proofs where available.

## Infinitely many Williams numbers

In 1977 H. C. Williams asked whether a Carmichael number could also satisfy a universal Lucas congruence.
Theorem 1.1 gives at least $T^c$ examples up to every sufficiently large $T$ for an absolute $c>0$.
Every prime factor $p$ of each constructed $n$ satisfies $p^2-1\mid n-p$, so both $p-1\mid n-1$
and $p+1\mid n+1$ hold. The proof gives an asymptotic count without exhibiting an individual example.
Lean verifies 44 supporting results, including the final assembly under its stated hypotheses.
The full formalization is forthcoming.

[Paper (PDF)](williams-numbers/williams-numbers.pdf) · [LaTeX source](williams-numbers/williams-numbers.tex) · [arXiv source bundle](williams-numbers/williams-numbers-arxiv.tar.gz) · [Lean proofs and build instructions](williams-numbers/lean/README.md) · [Computational checks](williams-numbers/checks/README.md)

## ProofAtlas 413

### A number-field counterexample to the Ghioca–Tucker formulation of dynamical Manin–Mumford

Ghioca and Tucker asked whether a curve with a dense set of preperiodic points must itself have finite orbit
under a compatible polarized map. [Adam Henriksson’s earlier preprint](https://doi.org/10.5281/zenodo.24961306)
proposes a counterexample on complex projective three-space using algebraically independent coefficients.
Theorem 1.1 gives a counterexample over $\mathbb{Q}(i,\sqrt[3]{2})$. One iteration maps the curve isomorphically
onto a dynamically special elliptic curve. Proposition 5.1 classifies all 125 components of its inverse image.
All have dense preperiodic points, yet only 25 are dynamically special.

[ProofAtlas problem 413, ranked 372nd on December 5, 2026](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.dynamical-manin-mumford-special-subvarieties) · [Paper (PDF)](ProofAtlas-413/dynamical-special-preimage.pdf) · [LaTeX source](ProofAtlas-413/dynamical-special-preimage.tex) · [Three supporting lemmas in Lean and build instructions](ProofAtlas-413/lean/README.md)

## ProofAtlas 418

### The entropy photon-number inequality without an energy assumption

Guha, Erkmen and Shapiro conjectured that, among pairs of independent light beams with prescribed entropies,
thermal beams give the least output entropy at a beam splitter. The October 2026 ProofAtlas status note credits
OpenAI with the finite-energy case. Theorem 1.1 removes the energy assumption for any finite number of modes,
resolving problem 418 even when both inputs have finite entropy and infinite mean photon number. The same bound
gives the minimum output entropy of an optical channel that mixes its input with a thermal bath.

[ProofAtlas problem 418](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-entropy-photon-number-inequality) · [Paper (PDF)](ProofAtlas-418/entropy-photon-number.pdf) · [LaTeX source](ProofAtlas-418/entropy-photon-number.tex) · [Lean proof of Theorem 1.1](ProofAtlas-418/lean/FiniteEntropyEPnI.lean)

## ProofAtlas 422

### Rational menus and optimal policies for Witsenhausen’s counterexample

Two signals can beat every affine first controller in Witsenhausen’s example. How much do we lose by using
only $N$ signals? For each positive effort weight and source variance, the excess cost is of order $N^{-2}$.
Theorem 1.1 selects an optimal pair by comparing rational menus and gives a finite search with two-sided
cost bounds. Lean verifies the exact pair and value, including the zero-variance case. The estimates have
written proofs. The introduction credits He’s benchmark solution and the concurrent construction by Li and ChatGPT.

[ProofAtlas problem 422, ranked 380th on December 5, 2026](https://www.proofatlas.ai/open-problems/#problem-witsenhausen-counterexample-optimal-strategy-and-cost) · [Paper (PDF)](ProofAtlas-422/witsenhausen-rational-menus.pdf) · [LaTeX source](ProofAtlas-422/witsenhausen-rational-menus.tex) · [Lean proofs and build instructions](ProofAtlas-422/lean/README.md)

## ProofAtlas 465

### Nested masks for Kazhdan–Lusztig polynomials

In the reduced word $12321$ for the permutation $4231$, two masks with product the identity have one defect.
The polynomial $1+q$ calls for just one of them. Section 8 shows why the rule keeps $10001$ and discards $01010$.
For any Coxeter system, Theorem 1.1 selects masks directly from a reduced word and counts them by defects to
obtain the ordinary Kazhdan–Lusztig polynomial. As the endpoint moves down in Bruhat order, every selected
defect set persists. The theorem has a written proof, with supporting lemmas checked in Lean.

[ProofAtlas problem 465, ranked 421st on December 5, 2026](https://www.proofatlas.ai/open-problems/#problem-nonrecursive-combinatorial-interpretation-of-kazhdan-lusztig-polynomials) · [Paper (PDF)](ProofAtlas-465/nested-kl-masks.pdf) · [LaTeX source](ProofAtlas-465/nested-kl-masks.tex) · [26 supporting results in Lean and build instructions](ProofAtlas-465/lean/README.md)

## Research preprints

### Minimum support of Boolean functions on a slice

How few $k$-element subsets of an $n$-element set can a nonzero Boolean function of degree at most $d$ select?
The paper proves the minimum conjectured by Kiermaier, Mannaert and Wassermann for $d=2$, for all layers of width
$\min(k,n-k)\le 6$, and for every fixed $d$ once $n$ is sufficiently large. It also classifies the smallest
families one and two degrees below the width. The same counting method gives exact row-deletion thresholds.
For the matrix recording which 7-element subsets lie in which 10-element subsets of a 24-element set, at least
680 rows must be deleted to lower the rank over any field, and 680 suffice.

[Conjecture 7 in the original paper](https://arxiv.org/html/2510.02804v1#Thmtheorem7) · [Paper (PDF)](Boolean-Slice-Minimum-Support/boolean-slice-minimum-support.pdf) · [LaTeX source](Boolean-Slice-Minimum-Support/boolean-slice-minimum-support.tex) · [Weighted incidence and alternating moments (Lean)](Boolean-Slice-Minimum-Support/lean/JohnsonMatchingCubes.lean)

### Optimal pooled measurements with unknown values over abelian groups

A pooled test reports the sum of a chosen subset of entries in an unknown vector. For any fixed error fraction
below one quarter, a single test sequence per dimension works over every nontrivial abelian group. Its initial
segments use the optimal number of tests, up to constants, for each sparsity level and number of distinct nonzero
values. For example, if $n$ real entries take at most two distinct nonzero values, the optimal test count grows
as $n/\log n$, even when both values are unknown and that fraction of answers is corrupted.

[Paper (PDF)](Abelian-Pooled-Measurements/abelian-pooled-measurements.pdf) · [LaTeX source](Abelian-Pooled-Measurements/abelian-pooled-measurements.tex) · Lean formalization pending

### Universal fundamental groups in carry-free multiplication and cyclic tile packings

For a fixed binary multiplier, the sets of digit positions that can be used together without creating a carry
form a simplicial complex. The paper constructs one odd multiplier for which the fundamental group of a component
contains every finitely presented group. It also constructs a single tile on a cycle of prime length whose
packing complex has the same property. In each example, no algorithm can decide for every loop whether it
contracts to a point.

[Paper (PDF)](Carry-Free-Topology/carry-free-topology.pdf) · [LaTeX source](Carry-Free-Topology/carry-free-topology.tex) · [Chart lemmas and the homotopy consequence of a covering and retraction (Lean)](Carry-Free-Topology/lean/CarryFreeTopology.lean)

### Detecting signed powers over fields, with an application to hidden binary wirings

Suppose each unknown entry is zero or a signed power of a known field element. The paper determines how many
signed sums are needed for recovery, up to constants. In characteristic two all signs coincide, so swapping two
entries leaves every answer unchanged. Integer sums of powers of two encode a hidden wiring that permutes and
flips $n$ bits. Each query counts how many pairs of inputs reverse order after applying a chosen output mask.
The optimal number of counts is $\Theta(n\log\log n/\log n)$, even when a fixed fraction below one quarter of the
answers is corrupted.

[Paper (PDF)](Signed-Power-Measurements/signed-power-measurements.pdf) · [LaTeX source](Signed-Power-Measurements/signed-power-measurements.tex) · [Noiseless wiring reconstruction, Proposition 7.1 (Lean)](Signed-Power-Measurements/lean/Wiring.lean) · [Integer-base lemmas (Lean)](Signed-Power-Measurements/lean/SignedPowerMeasurements.lean) · [Field lemmas (Lean)](Signed-Power-Measurements/lean/RadixMeasurements.lean)

### Finite-energy momentum tails obstructing classical Vlasov–Maxwell continuation

For the paper’s focusing packets, any proposed classical evolution through time one would give a nonintegrable momentum slice at the origin. Lean verifies this implication from the initial packet bounds and the complementary charge estimate for integrable momentum envelopes. The construction of smooth compatible finite-energy data and short-time existence remain written proofs.

[Paper (PDF)](rvm-focusing-tails/focusing-tails.pdf) · [LaTeX source](rvm-focusing-tails/focusing-tails.tex) · [Lean proofs and build instructions](rvm-focusing-tails/lean/README.md)

### Strict convexity of planar first-passage shapes

Assign independent nonnegative travel times to the edges of the square lattice. For every absolutely continuous edge law with a finite positive exponential moment, the limiting shape has no straight boundary segment. Lean proves the theorem in OpenAI’s lattice model using Armstrong and Bou-Rabee’s strict-convexity theorem. It also verifies the manuscript’s bounded density tilt and its uniform downward displacement.

[ProofAtlas problem, ranked 439th on December 5, 2026](https://www.proofatlas.ai/open-problems/#problem-strict-convexity-planar-fpp-limit-shape) · [Paper (PDF)](fpp-absolutely-continuous/strict-convexity.pdf) · [LaTeX source](fpp-absolutely-continuous/strict-convexity.tex) · [Lean proofs and build instructions](fpp-absolutely-continuous/lean/README.md)

### Exact least degrees for mutually exterior limit cycles up to the Hamiltonian center ceiling

How small can the degree $d$ of a planar polynomial vector field be when its entire limit-cycle set in $\mathbb{R}^2$ consists of precisely $k$ hyperbolic, mutually exterior limit cycles with no nested or extraneous cycles anywhere in the plane? Combining a two-scale hyperbolic Chebyshev perturbation of $T_{d+1}(x) - T_{d+1}(y)$ (realizing every subset of its $\lfloor d^2/2 \rfloor$ centers in every degree $d \ge 2$) with an explicit one-line anisotropic elliptic perturbation of $T_{d+1}(x) + (1-\varepsilon_1)T_{d+1}(y)$ for odd $d \ge 3$, the paper achieves the exact universal planar Hamiltonian center ceiling $\lfloor (d^2+1)/2 \rfloor = \lceil d^2/2 \rceil$ in every degree $d \ge 2$. Dialing a single parameter $\gamma$ across $\gamma_{\mathrm{lo}}(d)$ turns on a unique hyperbolic outer cycle, realizing the exact complete depth-2 nested drawing $(1; 1^{(d^2+1)/2})$ with $(d^2+3)/2$ cycles ($6$ in degree $3$, $14$ in degree $5$, $26$ in degree $7$). Combined with the Bézout–Poincaré index bound $k \le d(d+1)/2$ and Tung's quadratic bound $M_{\mathrm{ext}}(2) = 2$, this proves $D(k) \le \max(2, \lceil \sqrt{2k-1}\rceil)$, fixes $D(1)=D(2)=2$ and $D(3)=D(4)=D(5)=3$, and uniquely determines $D(k) = d$ for strictly more than half of $\{1, \dots, T_N\}$ for every $N \ge 2$ (including $D(13)=5$, $D(25)=7$, and $D(106)=\dots=D(113)=15$). The paper also proves that no real planar cubic vector field with finitely many equilibria can possess $6$ simultaneous centers or weak foci ($\operatorname{div}=0, \det DX>0$). Lean verifies 43 algebraic, trigonometric, analytical, boundary-layer, arithmetic, and cubic-obstruction pillars across two modules.

[Paper (PDF)](chebyshev-exterior-limit-cycles/chebyshev-exterior-limit-cycles.pdf) · [LaTeX source](chebyshev-exterior-limit-cycles/chebyshev-exterior-limit-cycles.tex) · [Lean proofs and build instructions](chebyshev-exterior-limit-cycles/lean/README.md)

## Lean versions

The planar first-passage project uses Lean 4.35.0-rc2 and mathlib revision
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.

The ProofAtlas 418 and Vlasov–Maxwell proofs use Lean 4.34.1 and mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The Boolean-slice, carry-free, signed-power, and Chebyshev exterior limit-cycle projects use Lean 4.32.2 and mathlib revision
`905b95818eb32af7874a58b427f50c1711a5e96c`. In each of these four projects, run
`lake exe cache get` from the paper’s `lean/` directory, then `lake build` to check its modules.
