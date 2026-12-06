# Planar first-passage shapes are strictly convex for every absolutely continuous law

A uniform travel time on [1,2] is outside the exponential theorem’s scope. A small monotone perturbation sends a time 1.5 to about 1.475062 when its parameter is 0.1. Applied with parameter ε/n to O(n²) edges, the perturbation keeps the joint probability law close while saving a fixed positive amount along every relevant path of length proportional to n. That supplies the positive-defect bound needed by the existing local-road contraction. The argument also covers densities on disconnected supports. Strict convexity follows for the entire stated class; differentiability and quantitative curvature remain separate questions.

Assign iid nonnegative travel times to the square lattice and minimize their sum along each route. The deterministic large-scale unit ball is the first-passage limit shape. This article proves that its boundary has no flat segment for every absolutely continuous travel-time law with a finite exponential moment, including the uniform distribution on [1,2] and densities supported on several disjoint intervals.

ProofAtlas ranks this question 439th among 500 open problems by LLM-assessed mathematical importance in its December 5, 2026 edition. Its original rank was 485. [Strict Convexity of the Planar First-Passage Percolation Limit Shape](https://www.proofatlas.ai/open-problems/#problem-strict-convexity-planar-fpp-limit-shape) · [December 5 ranking data](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json).

The proof extends the September 2026 OpenAI exponential-law argument. Its geometric road construction is retained; a general monotone perturbation replaces its exponential scaling. Dembin, Elboim, and Peled already supplied a general quantile perturbation principle in 2024. The contribution here is the checked distribution transfer through the entire strict-convexity argument. Lean verifies that the limit norm exists and that its unit ball has no nontrivial boundary segment. It also verifies the bounded density tilt used in the manuscript.

**Evidence:** [Complete written proof](strict-convexity.pdf); [catalogued problem statement](https://www.proofatlas.ai/open-problems/#problem-strict-convexity-planar-fpp-limit-shape).

## The question and the advance

Put independent nonnegative travel times on the undirected nearest-neighbor edges
of the square lattice. The passage time between two vertices is the smallest sum
of times along a connecting path. At large distances these passage times have a
deterministic norm, whose unit ball is the limit shape. The question asks whether
that shape has a flat boundary segment for any absolutely continuous edge law
with a finite exponential moment.

The September 2026 OpenAI manuscript [1] claims strict convexity for exponential
weights. Its separate differentiability theorem covers every Gamma law. Neither
statement supplies strict convexity for arbitrary densities. For example, the
uniform law on [1,2], and the law with density one on [1,3/2] and [3,7/2], are
covered by the target and omitted from its strict-convexity theorem.

The transfer replaces the scaling of exponential weights in [1,
Proposition 9.5] by a monotone perturbation available for every absolutely
continuous law. Small perturbations of O(n²) edges change the joint law by a
bounded amount, yet save a fixed positive cost on every relevant path of length
at least a constant times n. Sections 4 and 5 check the remaining Part II inputs
for the same law. This is not an inference from the exponential theorem alone, and strict
convexity does not follow simply by approximating distributions.

The general perturbation principle is already present in Dembin–Elboim–Peled
[2, Lemma 2.12 and Claim 2.14]. The bounded density tilt below is an elementary
alternative implementation, not a claim to have originated quantile
perturbation or the high-probability linear displacement property. The
contribution is the full distribution transfer of [1]'s road contraction.

## Precise theorem

Let ν be a probability measure on [0,∞), absolutely continuous with respect to
Lebesgue measure, and suppose ∫exp(at)ν(dt)<∞ for some a>0. Give the undirected
nearest-neighbor edges of Z² independent weights with law ν. Let μν be the time
constant norm and Bν={x: μν(x)≤1}. Then ∂Bν contains no nontrivial line segment.

All constants in this note may depend on the fixed law ν. No bound uniform over
the class of laws is asserted. No claim of differentiability, positive curvature,
an explicit shape, or a quantitative curvature bound is included.

## 1. A bounded density tilt with uniform downward displacement

Write F for the continuous distribution function of ν, extended by zero to
negative arguments, and f for a density. For 0<δ≤1/2 define νδ by

    dνδ/dν(t) = 1 + δ(1−2F(t)).                                      (1)

Since F(X) is uniform on (0,1) for X∼ν, this is a probability density between
1−δ and 1+δ. Its distribution function is

    Fδ(t) = F(t) + δF(t)(1−F(t)).                                    (2)

In particular Fδ≥F. Define Tδ(t)=Fδ⁻¹(F(t)) using the left quantile on (0,1).
It is a Borel map, Tδ(X) has law νδ, and Tδ(t)≤t for ν-almost every t. Values
on the null set where the quantile convention is immaterial may be fixed
arbitrarily. The construction uses ν, not a density bounded away from zero.

**Lemma 1.** There are a Borel set G with ν(G)≥1−1/576 and a number g>0
such that, simultaneously for all 0<δ≤1/2 and t∈G,

    t−Tδ(t) ≥ gδ.                                                   (3)

Moreover D_KL(νδ‖ν)≤δ²/3. Consequently, perturbing m independent coordinates
by Tδ, and leaving all other independent inputs unchanged, gives laws P,Q with

    D_KL(Q‖P) ≤ mδ²/3,       ‖Q−P‖TV ≤ δ√(m/6).                    (4)

**Proof.** Define the one-sided maximal average

    M⁻f(t) = sup_{h>0} [F(t)−F(t−h)]/h.

It is finite at every point where the left derivative of F is finite. Indeed,
small-h quotients are bounded by differentiability and large-h quotients by
1/h₀ for any fixed cutoff h₀>0. Lebesgue differentiation gives this property
Lebesgue-almost everywhere, hence ν-almost everywhere. The supremum is
measurable, for example by taking positive rational h and using continuity.

Choose η∈(0,1/4) sufficiently small and M>0 sufficiently large that

    G={t: η≤F(t)≤1−η and M⁻f(t)≤M}

has ν-measure at least 1−1/576. This is possible because the loss from the
quantile restriction is 2η and ν(M⁻f>M) tends to zero.

For t∈G put p=F(t) and q=F(Tδ(t)). Continuity of Fδ, its full range on its
support, and (2) give p=q+δq(1−q). Thus q≤p,
q≥p/(1+δ)≥η/2, and 1−q≥1−p≥η. Therefore

    δη²/2 ≤ p−q ≤ M(t−Tδ(t)).

Take g=η²/(2M). This proof also permits gaps, zeros, and unbounded values of
the density.

For the entropy bound put H=1−2F(X), so EH=0, EH²=1/3, and |H|≤1. The
function ψ(u)=(1+u)log(1+u)−u has ψ(0)=ψ′(0)=0 and ψ″(u)=1/(1+u)≤2
on [−1/2,1/2]. Hence ψ(u)≤u² there, and

    D_KL(νδ‖ν)=Eψ(δH)≤δ²/3.

Finite-product additivity and Pinsker's inequality give (4), including any
untouched infinite product of independent edge or private inputs. ∎

**A checkable example.** For ν uniform on [1,2], F(t)=t−1 on the support.
Take δ=1/10 and t=3/2. The equation p=q+δq(1−q), with p=1/2, gives
q=(11−√101)/2, and

    Tδ(3/2)=(13−√101)/2 ≈1.47506219.

Thus this weight decreases by (√101−10)/2≈0.02493781. No information about a
geodesic or the limit shape was used. For a general law the uniform displacement
is asserted on G, not at every value of the weight.

**Independent check using prior work.** Alternatively write X=h(Z), where Z
is standard Gaussian and h is the increasing quantile map to ν. By [2, Claim
2.14], for arbitrarily high-probability sets of X there is c>0 such that
h(Z)−h(Z−δ)≥cδ for every δ∈[0,1]. Conjugating a Gaussian shift by h gives
a monotone downward perturbation. The Gaussian relative entropy is δ²/2 per
coordinate and cannot increase under the measurable map h. This independently
supplies all the properties needed below. The credit for this quantile method
belongs to Dembin, Elboim, and Peled and the earlier work they cite.

## 2. Simultaneous savings on long paths

**Lemma 2.** Give every edge its original independent ν-weight. For a finite
vertex set V and integer R≥1, except on an event of probability at most

    (16/9)|V|4^(−R),                                                (5)

every self-avoiding path starting in V with at least R edges has at least half
its edges weighted in G. Consequently, if every edge of such a path belongs to
a perturbed region, its total weight decreases by at least gδR/2.

**Proof.** There are at most 4·3^(m−1) self-avoiding paths of length m from one
vertex. For a specified path, the event that at least half its edges lie outside
G has probability at most 2^m(1/576)^(m/2). Independence is applicable because
the edges are distinct. The product of these bounds is at most (4/3)4^(−m).
Sum over m≥R and over V. Integer rounding can only strengthen the estimate.
The saving follows from Lemma 1 and nonnegativity of every other edge's drop. ∎

This estimate is uniform over paths selected after seeing all weights and over
all road rules and their private randomness. Loop erasure is permitted: an old
walk saves at least as much as a simple subpath obtained by deleting loops,
because every individual edge drop is nonnegative, with occurrences counted.

## 3. The positive-defect bound for every density

Assume for contradiction that Bν has a nontrivial maximal face, with extreme
endpoints a,b and supporting functional h normalized to one on that face.
The Damron–Hanson construction [3, Section 3, Propositions 3.2, 3.4 and Theorem
3.5] supplies a stationary dominated additive cocycle with mean h. Its moment
and subcritical-zero-mass assumptions hold here. Conditioning on the full edge
environment makes the cocycle edge-measurable while preserving those properties;
countability gives a common translation-covariant version.

At spatial scale n, positions are in n⁻¹Z² and edge costs are not divided by n.
Use the road class of [1, Definition 9.1]: choose rational v,w near a,b inside
the face cone, set A=v+sw, B=w+sv and r=s/1000, require tracking within r in
the [v w] maximum norm, and dependence within distance 10 of the nominal road.
Roads are stationary two-sided locally finite walks with nondecreasing nominal
parameter, integrable period cost, and independent private product inputs.
Restrict n so that all the fixed rational meshes lie in n⁻¹Z².

For a path γ from x to y let D(γ)=τ(γ)−B_n(x,y)≥0. Let b(n) be the infimum
over admissible A,B-road pairs of the larger expected period defect. The
random-cut identity [1, Lemma 9.2] equates this to expected period excess
τ(γ)−nh(y−x); it uses stationarity and integrability, not a density formula.

**Proposition 3.** There are c₀>0 and n₀ such that b(n)≥c₀ for all
admissible n≥n₀. The constants are uniform over road rules and over sufficiently
small s and rational directions in fixed neighborhoods of the two face ends.

**Proof.** Use the four-road square construction in [1, Proposition 9.5,
pp. 33–35]. For clarity, the geometric facts needed from that construction are
listed explicitly. Four translated copies around a square of side L=200 in
(A,B) coordinates give routes R₁ (bottom then right) and R₂ (left then top)
with identical locally selected endpoints. For a common period bound β,

    ED(R_j)≤C_Rβ  (j=1,2),    |τ(R₁)−τ(R₂)|≤D(R₁)+D(R₂),           (6)

where C_R=2(L+2). A parallelogram S centered at (L/2)A, with each half-width
two in these coordinates, contains a central portion of R₁. The entire input
support of R₂, including both endpoints, is outside S: the radius-ten
neighborhood of its top and left sides stays more than ten from S. There are
at most C_Vn² lattice vertices in S and C_En² edges with both endpoints in S.
After deleting at most two partial edges, the R₁ portion has endpoint
separation at least one in these coordinates. Each microscopic edge has length
at most 2K_lat/n, with K_lat fixed uniformly in the allowed directions. Its
loop erasure therefore has at least R=⌊n/(2K_lat)⌋ edges, all in S.

For sufficiently large n, R≥n/(4K_lat). Perturb just the edges with both
endpoints in S using Tδ, with δ=ε/n. Leave every private input fixed. Lemma 2
shows that, outside an event of probability q_n≤Cn²exp(−cn), the old R₁
loses at least

    (gε/n)·n/(8K_lat)=κε,       κ=g/(8K_lat)>0.                    (7)

No other part of its cost increases. The route R₂ and its endpoints remain
unchanged even when its defining rule is recomputed. By (4), the perturbed
joint law Q and original law P satisfy

    ‖Q−P‖TV≤ε√(C_E/6)=C_TV ε.                                    (8)

Set λ=κε/2. Let E be the event that the current cost of R₂ exceeds the current
passage time between its endpoints by at least λ. This event refers only to
the current configuration and the same fixed road rule. If (7) holds and
D(R₁)+D(R₂)≤λ in the old configuration, the old R₁ is, after perturbation,
a physical competitor cheaper than R₂ by at least λ. Thus

    Q(E)≥1−q_n−2C_Rβ/λ,
    P(E)≥1−q_n−C_TV ε−2C_Rβ/λ.                                    (9)

Under P, calibration domination gives D(R₂)≥λ on E. Combining this with (6)
and (9) yields

    3C_Rβ≥λ(1−q_n−C_TV ε).                                       (10)

Fix ε∈(0,1/2] with C_TV ε≤1/4, and then take n large so q_n≤1/4.
It follows that β≥κε/(12C_R)>0. Take the infimum over the original road
class. All constants used in the square geometry were chosen uniformly in
small s and the direction neighborhoods. The law-dependent constants g,ε
are fixed before choosing a road. This proves the proposition. ∎

The argument never compares calibrations from different laws, never uses a
recomputed R₁ as the competitor, and never assumes a selected path is independent
of the weights. These three points are needed for (9).

## 4. Inputs to the geometric contraction

The only other distribution-sensitive estimates in Part II of [1] have the
following general replacements.

* **Metric estimates (Lemma 8.1).** Damron–Kubota [4, Proposition 1.1] gives
  0≤ET(0,x)−μν(x)≤C√(|x|log(2+|x|)). Damron–Hanson–Sosoe [5, Theorem
  1.1] gives two-sided exponential concentration at the stronger scale
  √(|x|/log|x|), under a positive exponential moment and ν({0})<p_c. Here
  ν({0})=0 and both moment assumptions hold. At bounded lattice distance,
  the needed tail follows instead from a fixed coordinate path. Union bounds
  cover polynomially many pairs, and exponential moments give an O(log n)
  expected maximum among polynomially many edge weights. These are exactly
  the metric-graph endpoint and local-deficit bounds used in Lemmas 8.1, 10.5
  and Proposition 14.3.
* **Cheap paths (Lemma 9.3).** Since τ>0 almost surely, choose λ₀ with
  3Eexp(−λ₀τ)≤1/2. Counting paths bounds the probability of a simple path
  starting in V with at least R edges and cost at most t by
  (8/3)|V|exp(λ₀t)2^(−R). A coordinate path of ℓ edges has exponential
  moment (Eexp(θτ))^ℓ for some θ>0. Taking t=cR sufficiently small and
  R≥Cℓ gives the same exponential geodesic-length and escape bounds as in
  the source, with law-dependent constants. Finite geodesics exist by the
  same path count, and absolute continuity gives uniqueness.
* **Initial roads (Proposition 9.4).** The restricted-geodesic concatenation
  uses those escape bounds, the metric mean estimate, and a coordinate-path
  second moment. They give b(n)≤C_s√n log(2+n)≤C'_s n^(3/4) for large n.
  Changes in the constants only affect the fixed anchor mesh and the lower
  threshold on admissible n.
* **Product completions (Section 15.2).** Complete each deterministic exterior
  with fresh ν-weights. The product law, the common baseline inputs, disjointness
  of actual primary and spare tubes, and every independence assertion are
  unchanged. Memorylessness, an exponential density, and a Gamma identity
  play no role in these completions.

The following records the remainder of the transfer audit; the section and
lemma numbers refer to the pinned PDF [1], not to an unversioned mirror.

| Source portion | Mathematical inputs and conclusion |
| --- | --- |
| §9.1 and Lemma 9.2 | A dominated stationary cocycle, integrable road costs and stationary cuts give nonnegative defects and equality of mean defect with mean excess. The supporting functional is prescribed; differentiability is unnecessary. |
| Lemmas 10.1–10.4 | Planar intersections of tracked roads supply local increments. Finite-product conditional-expectation projections and an exterior detour in two dimensions supply local gauges. The proof is stated for arbitrary independent cell inputs and uses L¹ bounds only. Interpolation and calibration domination control arbitrary selected endpoints. |
| Lemma 10.5 | The metric lower deficits and maximum-edge estimate above bound local gauges by a first moment O(n^α′), for any α′∈(3/4,1). No regularity of f is used. |
| Lemma 10.6 and §11 | Independent exterior completions give compatible baseline gauges. Deterministic finite averaging of mesh offsets and independent finite wall phases give covariance and column independence without increasing support radius. The phases and meshes are fixed before n varies. |
| Lemmas 12.1–12.3 | Counting sparse observations, integration of tails, and selection among disjoint input supports are product-probability arguments. |
| Lemmas 12.4–12.7 | Area-preserving linear maps admit bounded-displacement lattice matchings by Hall's theorem. Transporting an iid tunnel field preserves its law. A finite-volume collection bound controls its weak second moment; collision pruning and one transported chain control selected tails in thin diagrams. No edge density is used. |
| Lemmas 12.8–12.9 | Bounded row sums concentrate by column independence and a count of low-variation rows. A finite dyadic menu controls weighted tail probabilities by first moments. |
| §13 | Local conditional access charges and disjoint candidate supports produce selected-cut envelopes. Forward physical connectors avoid every observed halo. Calibration domination at fixed endpoint windows then gives the finite-volume tunnel collection bound. Arbitrary product cell laws are allowed. |
| §14 | Metric concentration and extremality of a face endpoint control a long geodesic's fine directions. A density halo removes bad coarse pieces while keeping nonnegative total removed cost. Shared cut data telescope. Thin-diagram tail bounds and row concentration yield asymmetric and matched capped-link estimates, uniformly over the road class. |
| §15.1–15.6 | Shared baselines in private completions, physical forward transitions, and an independent spare road replace rare large positive costs. Finite-range tests and first-moment bounds preserve integrability and fixed locality. Original costs, rather than clipped costs, enter the output road. |
| Proposition 15.2 and §16 | A fixed rescaling D absorbs support and tracking radii; then s and numerical tolerances are chosen small enough to give b(Dn)≤ρb(n), ρ<1. The uniform positive lower bound is the final contradiction. |

The finite-cell projection constants can be very large; only finiteness and
independence from n and the road rule are used. Constants and thresholds in
the selected-cut and thin-diagram proofs may depend on fixed meshes and ν.
The output support and tracking constants must remain independent of caps,
probability tolerances, and small s. They are geometric support bounds in
§15, not constants in the exponential change-of-law calculation.

## 5. Transferring the contraction and completing the proof

**Proposition 4 (distribution transfer of [1, Proposition 15.2]).** For the
fixed law ν and a hypothetical flat face, there are rational directions v,w,
a positive rational s, an integer D, a number ρ<1, and an admissibility
denominator such that b(Dn)≤ρb(n) for every sufficiently large admissible n.

**Proof.** The proof is the construction in [1, §§10–15], with Proposition 3
and the metric and cheap-path estimates of Section 4 in place of its
distribution-specific inputs. Here are its interfaces and the uniformities
needed to make that substitution.

First, for any admissible pair with period bound β, planar intersections and
nonnegative defects give local approximations in L¹, with error Cβ, to
increments of the centered calibration. Lemma 10.2 of [1] takes arbitrary
independent coarse cell variables: its finite conditional-expectation
projections construct local endpoint potentials. An exterior detour controls
the cutoff error. Its radius depends on the original locality bound and a
fixed coordinate comparison, not on the density. Lemmas 10.4–10.6 then give
local corrected-cost envelopes with expectation Cβ, local gauge envelopes
with expectation C_s n^α′ for fixed 3/4<α′<1, and compatible gauges for
the same baseline in different independent exterior completions. The
metric estimates in Section 4 supply the sole extra probabilistic input to
the gauge-envelope bound. Averaging finite mesh offsets preserves these
bounds and radii; no factor equal to the number of offsets occurs.

Second, §§12–14 use these interfaces to estimate local crossings between
successive B-walls in a horizontal band. For the minimum corrected link
cost X, they give E(X/β)⁻≤C and the following two conclusions. For any fixed
upper cap K and tolerance η>0 a finite lower cap J makes
E max(−J,min(X/β,K))≤η. Given a lower cutoff M₀ and finitely many local
nonnegative variables with uniformly bounded first moments, a fixed finite
dyadic menu contains a deterministic M≥M₀ for which both
E clip_M(X/β)≤η and M times the sum of the requested tail probabilities
are at most η. These conclusions are uniform over input road rules with
c₀≤β≤2C_s n^(3/4). Their proof uses, in order, independent candidate
supports for selected cuts; conditional access charges and physical forward
corridors for the tunnel collection bound; area-preserving permutations of
iid tunnel fields for selected tails in thin diagrams; and bounded row
concentration applied to a geodesic toward an extreme endpoint of the flat.
Every probability estimate here has exactly the product-law, moment, and
metric inputs listed in Section 4. In particular, the collection bound does
not assume a second moment for the tunnel rewards, and the capped estimates
do not assume uniform integrability of their positive tails.

Third, §15 builds actual output roads. Compare each horizontal link with
a baseline piece sharing its endpoints. Their short signed wall adjustments
have mean absolute cost at most C₁sβ. Keep the cheaper physical candidate.
Its normalized corrected cost Z has E|Z|≤C₀. The matched-cap conclusion
gives E clip_M(Z)≤C₁s+η and M P(Z>M)≤η. Use the original ν-weights in
disjoint primary and spare tubes, with fresh independent ν-weights for
all private exterior completions. The compatible-gauge proof applies to
these completions because it uses their common product marginals and
shared baseline inputs, not a formula for those marginals.

Fixed-length forward transitions to the independent spare road have a
fixed support radius. Asymmetric clipping and the negative first-moment
bound give a finite cost cap K_δ making their failure probability at most
δ. Lemma 15.1 of [1], which is explicitly a statement about stationary
finite-range fields, replaces short clusters of flags {Z>M}. Its mean
output charge is bounded by

    E clip_M(Z) + H_* M p
      + C₀[2G_* p + 2(L_*+1)δ] + (H_* C_V + 2K_δ)p,
    p=P(Z>M).                                                       (11)

The source's physical parameterization and endpoint accounting turn this
charge into the actual mean excess per old slot. They give tracking error
C_tr s and input radius R_out, with C_tr,R_out,C₁ independent of small s,
the caps, δ, the input rule, and n. All actual traversed edges are in the
preserved tubes; no clipped value is used as a physical cost.

Choose an integer D≥max(1000C_tr,R_out/10,1). Then choose rational s>0
and ε>0 with DC₁s<1/4 and Dε<1/4. With the structural constants fixed,
choose δ to make the δ term of (11) at most ε/3, obtain K_δ, and choose
M₀ so large that p≤C₀/M₀ makes the remaining terms proportional to p
at most ε/3. Choose η so the terms proportional to η are at most ε/3.
Apply the finite matched-cap menu, and then fix the geometric tolerances
and rational directions for that menu. All choices precede n. Equation
(11) now bounds actual mean excess per old slot by (C₁s+ε)β.

Group D old slots into one new period and use spatial scale Dn. Costs are
unchanged; tracking becomes at most s/1000 and locality at most ten.
The private product inputs and translation action reindex under this
integer rescaling. Construct the other road in the same way. The common
period bound is at most D(C₁s+ε)β, with ρ=D(C₁s+ε)<1/2.

Finally, Section 4 supplies b(n)≤C_s n^(3/4). Apply the construction to
pairs with β≤b(n)+t≤2C_s n^(3/4), and let t decrease to zero.
All lower thresholds for n were uniform over these pairs. This proves
b(Dn)≤ρb(n), without assuming the infimum is attained. The integer D
preserves the final fixed mesh divisibility. ∎

**Proof of the theorem.** Choose an admissible n₀ above all thresholds in
Propositions 3 and 4. Iteration gives

    0<c₀≤b(D^k n₀)≤ρ^k b(n₀)  for every k≥0,

which is impossible. Thus a flat face cannot exist. A nontrivial boundary
segment of a convex norm ball lies in a supporting face, so this is precisely
the pinned target statement for every ν satisfying the stated assumptions.

This contradiction proves the theorem. ∎

The transfer uses the detailed arguments of the cited preprint; it does not
claim an independent replacement for its road method. The generalized
change-of-law estimate and the dependency audit cover laws with disconnected
support and irregular densities as well as smooth positive densities.

## Sources, scope and attribution

1. OpenAI, *Strict convexity and differentiability of the planar exponential
   first-passage limit shape*, September 24, 2026, archived 95-page edition.
   [Pinned source PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf).
   Local PDF SHA-256:
   `7cc30ddbfd4419f1a70086572910499befee5076ba85776b70edc45020dccb1c`.
   Part II, pp. 28–88, supplies the road method. ProofGraph replayed OpenAI’s original differentiability theorems for exponential and Gamma weights on the publisher’s Lean version. [OpenAI’s formalization notes](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/212.md).
2. Barbara Dembin, Dor Elboim and Ron Peled, *Coalescence of geodesics and the
   BKS midpoint problem in planar first-passage percolation*, GAFA 34 (2024),
   733–797. [Version 5](https://arxiv.org/html/2204.02332v5).
   Lemma 2.12 and Claim 2.14 already provide general absolutely continuous
   quantile perturbations. The paper's coalescence and midpoint results have
   an additional limit-shape assumption. Its introduction identifies general
   strict convexity as open at that time.
3. Michael Damron and Jack Hanson, *Busemann functions and infinite geodesics
   in two-dimensional first-passage percolation*, CMP 325 (2014), 917–963.
   [Version 1, Section 3](https://arxiv.org/html/1209.3036v1).
4. Michael Damron and Naoki Kubota, *Rate of convergence in first-passage
   percolation under low moments*, SPA 126 (2016), 3065–3076.
   [Version 3, Proposition 1.1](https://arxiv.org/html/1406.3105v3).
5. Michael Damron, Jack Hanson and Philippe Sosoe, *Subdiffusive concentration
   in first-passage percolation*, EJP 19 (2014), no. 109, 1–27.
   [Version 2, Theorem 1.1](https://arxiv.org/html/1401.0917v2).

The 2026-12-04 search screened the exact target, older conditional strict
convexity claims, references to [1], and general-law/quantile variants. No
full-scope solution claim was found. Lalley's 2003 strict-convexity theorem
assumes geodesic straightness and a mean-zero fluctuation limit; those
assumptions are not established here. [1] states strict convexity only for
exponential laws. This search is evidence about priority, not a proof of it.

Armstrong and Bou-Rabee state the same conclusion for a broader class of edge laws in Theorem D of their preprint. They require a finite moment of some order greater than one and probability less than one half at the essential infimum. Absolute continuity gives zero mass there, and a finite exponential moment gives all positive moments. [Armstrong and Bou-Rabee, Theorem D, p. 5](https://github.com/nitromannitol/FPP-Geodesics/blob/9e730be7ed4d18f8fbc5b5d78447c65f77e258cd/papers/simplified/Combined/paper.pdf).
Lean proves the strict-convexity theorem under the stated law assumptions by identifying the passage times in OpenAI’s model with those in Armstrong and Bou-Rabee’s atomless theorem. A separate Lean proof checks the manuscript’s density tilt, its exact distribution function, the one-edge relative entropy bound δ²/3, and a uniform linear decrease on a closed set of arbitrarily high probability. The manuscript gives the finite-product estimates, path counting and road contraction for its alternative proof. [Strict-convexity theorem](lean/PlanarFPP.lean) · [Tilt and entropy](lean/PlanarFPP/Tilt.lean) · [Uniform displacement](lean/PlanarFPP/Displacement.lean) · [Build and audit](lean/README.md).


## The tail assumption in this proof

The bounded density tilt and the positive-defect estimate apply without a tail assumption. The transfer here uses an exponential moment for metric and escape estimates in growing boxes. Armstrong and Bou-Rabee’s Theorem D also covers absolutely continuous laws with a finite $(2+\varepsilon)$-moment for any $\varepsilon>0$. For the present argument, the remaining question is how to obtain the necessary uniform estimates under that weaker moment assumption.
