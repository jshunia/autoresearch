# Strict convexity of planar first-passage shapes for absolutely continuous laws

Joseph M. Shunia[^author]

December 6, 2026

[^author]: Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

## Abstract

We extend the strict-convexity argument for planar first-passage percolation with exponential weights to every absolutely continuous nonnegative edge-weight law with a finite exponential moment. A bounded density tilt, coupled through quantiles, lowers weights by a linear amount on a set of arbitrarily high probability and has quadratic relative entropy. Path counting makes the resulting savings uniform over all sufficiently long paths in a finite region. This replaces the exponential scaling in the positive-defect bound of OpenAI's September 2026 road construction. We verify the general-law inputs and uniformities needed by its geometric contraction. The conclusion excludes flat boundary segments without a smoothness or positivity assumption on the density.

**2020 Mathematics Subject Classification:** 60K35 (primary), 60D05, 52A10 (secondary).

**Keywords:** first-passage percolation, limit shape, strict convexity, quantile perturbation.

## 1. Introduction

Assign independent travel times, each uniform on $[1,2]$, to the undirected nearest-neighbor edges of the square lattice. The cost of a path is the sum of its edge times, and the passage time $T(x,y)$ is the infimum of the costs of finite paths from $x$ to $y$. The shape theorem gives a deterministic norm $\mu$ on $\mathbb R^2$. Its unit ball describes the large-scale set reached within a given time. Whether this ball has a flat side is a question about the optimization over paths, even for this elementary distribution.

OpenAI's September 2026 manuscript proves strict convexity for exponential weights and, by a separate argument, differentiability for all Gamma laws [1]. The uniform example lies outside its strict-convexity theorem. So does the distribution with density one on $[1,3/2]\cup[3,7/2]$, which illustrates why a change of measure must allow gaps in the support.

**Theorem 1.1.**

Let $\nu$ be a probability measure on $[0,\infty)$, absolutely continuous with respect to Lebesgue measure, such that $\int e^{at}\nu(dt)<\infty$ for some $a>0$. Give the undirected nearest-neighbor edges of $\mathbb Z^2$ independent weights with law $\nu$. If $\mu_\nu$ is the time-constant norm, then $\mathcal B_\nu=\{x:\mu_\nu(x)\le1\}$ is strictly convex: its boundary contains no nontrivial line segment.

Theorem 1.1 answers the question in the ProofAtlas entry on strict convexity. In its December 5, 2026 edition, ProofAtlas ranks the problem 439th of 500 by LLM-assessed mathematical importance. Its original rank was 485 [2].

Armstrong and Bou-Rabee state the same conclusion for a broader class of edge laws in their preprint [3, Theorem D]. They require a finite moment of some order greater than one and probability less than one half at the essential infimum. Absolute continuity gives zero mass there, and a finite exponential moment gives all positive moments. The [companion Lean formalization](https://github.com/jshunia/autoresearch/tree/2d6679aa113e960f47013d417273ccdf57b337f4/fpp-absolutely-continuous/lean) derives Theorem 1.1 from their atomless theorem [4].

All constants below may depend on the fixed law $\nu$. We do not assert uniformity over distributions, differentiability of $\mu_\nu$, or a quantitative curvature bound.

The proof transfers Part II of [1], rather than deducing the conclusion from its exponential theorem as stated. The road geometry, local gauges, tunnel estimates, and contraction are due to that source. The distribution-specific step is its Proposition 9.5: scaling the weights in a region of area $O(n^2)$ saves a fixed amount along a path of length proportional to $n$, with a controlled change in probability law. We replace that step and check the remaining distribution-dependent inputs.

The underlying general perturbation principle is already available in Dembin, Elboim, and Peled [5, Lemma 2.12 and Claim 2.14]. Their quantile conjugation of Gaussian shifts gives linear displacement on sets of arbitrarily high probability for every absolutely continuous law. We give a bounded density tilt as an alternative implementation, and explain how either version supplies the required positive-defect bound. The contribution here is the distribution transfer of the strict-convexity argument, not the general quantile perturbation principle.

## 2. A monotone perturbation of an arbitrary density

Let $F$ be the continuous distribution function of $\nu$, extended by zero on negative arguments. For $0<\delta\le1/2$, define 

$$
\tag{2.1}
 \frac{d\nu_\delta}{d\nu}(t)=1+\delta(1-2F(t)).
$$

Since $F(X)$ is uniform on $(0,1)$ for $X\sim\nu$, this is a probability density. Its distribution function is 

$$
\tag{2.2}
F_\delta(t)=F(t)+\delta F(t)(1-F(t)).
$$

Let $T_\delta(t)=F_\delta^{-1}(F(t))$, using the left quantile for arguments in $(0,1)$. Values on the irrelevant null set may be assigned arbitrarily. This map is Borel, $T_\delta(X)\sim\nu_\delta$, and $T_\delta(t)\le t$ almost surely.

**Lemma 2.1.**

There are a Borel set $G$ with $\nu(G)\ge1-1/576$ and a constant $g>0$ such that 

$$
\tag{2.3}
t-T_\delta(t)\ge g\delta
 \qquad(t\in G,\quad 0<\delta\le1/2).
$$

Moreover $D_{\mathrm{KL}}(\nu_\delta\Vert\nu)\le\delta^2/3$. If $m$ independent coordinates are transformed and all other independent inputs are unchanged, their original and transformed joint laws $P,Q$ satisfy 

$$
\tag{2.4}
D_{\mathrm{KL}}(Q\Vert P)\le m\delta^2/3,\qquad
 \|Q-P\|_{\mathrm{TV}}\le\delta\sqrt{m/6}.
$$

**Proof.**

For a density $f$ of $\nu$, put 

$$
M^-f(t)=\sup_{h>0}\frac{F(t)-F(t-h)}h.
$$

This is finite wherever the left derivative of $F$ is finite: small-$h$ quotients are bounded by differentiability, and for $h\ge h_0>0$ they are at most $1/h_0$. Lebesgue differentiation and absolute continuity therefore imply finiteness $\nu$-almost everywhere. Continuity permits a supremum over positive rational $h$, proving measurability.

Choose $\eta\in(0,1/4)$ small and $M>0$ large so that 

$$
G=\{t:\eta\le F(t)\le1-\eta,\ M^-f(t)\le M\}
$$

has measure at least $1-1/576$. The quantile restriction loses $2\eta$ of the probability, and $\nu(M^-f>M)\to0$. For $t\in G$, put $p=F(t)$ and $q=F(T_\delta(t))$. Continuity and (2.2) give $p=q+\delta q(1-q)$. Hence $q\le p$, $q\ge p/(1+\delta)\ge\eta/2$, and $1-q\ge\eta$. Consequently 

$$
\delta\eta^2/2\le p-q\le M(t-T_\delta(t)).
$$

Take $g=\eta^2/(2M)$. Neither a positive lower bound on $f$ nor a connected support was used.

For the entropy estimate set $H=1-2F(X)$, so $\mathbb EH=0$, $\mathbb EH^2=1/3$, and $|H|\le1$. The function $\psi(u)=(1+u)\log(1+u)-u$ has $\psi(0)=\psi'(0)=0$ and $\psi''(u)\le2$ on $[-1/2,1/2]$. Thus 

$$
D_{\mathrm{KL}}(\nu_\delta\Vert\nu)=\mathbb E\psi(\delta H)
 \le\delta^2\mathbb EH^2=\delta^2/3.
$$

Product additivity and Pinsker's inequality prove (2.4). An untouched independent product contributes zero relative entropy, including when it comprises infinitely many private inputs.

For the uniform law on $[1,2]$, $\delta=1/10$ and $t=3/2$ give 

$$
T_\delta(3/2)=\frac{13-\sqrt{101}}2
 \simeq1.47506219.
$$

The saving is $(\sqrt{101}-10)/2\simeq0.02493781$. For a general law the uniform lower bound is on $G$, not on its entire support.

There is also a direct check using [5]. Write $X=h(Z)$ for the increasing quantile map from a standard Gaussian $Z$ to $\nu$. Their Claim 2.14 gives, on a set of arbitrarily high probability, a uniform bound $h(Z)-h(Z-\delta)\ge c\delta$ for $0\le\delta\le1$. The Gaussian shift has relative entropy $\delta^2/2$ per coordinate; measurable pushforward cannot increase it. This gives the same properties needed below with different constants.

**Lemma 2.2.**

For a finite vertex set $V\subset\mathbb Z^2$ and an integer $R\ge1$, except on an event of probability at most 

$$
\tag{2.5}
 \frac{16}{9}|V|4^{-R},
$$

every self-avoiding path starting in $V$ with at least $R$ edges has at least half its edges weighted in $G$. If all its edges are transformed, its total saving is at least $g\delta R/2$.

**Proof.**

There are at most $4\cdot3^{m-1}$ self-avoiding paths of length $m$ from a fixed vertex. For a fixed path, independence and a union bound over subsets give probability at most $2^m(1/576)^{m/2}$ that at least half its edges are outside $G$. The product is at most $(4/3)4^{-m}$. Sum over $m\ge R$ and over $V$. Equation (2.3) gives the saving, since all other drops are nonnegative.

The event in this lemma is uniform over paths chosen after the whole environment has been observed. Deleting loops is harmless: the saving on an old walk is at least the saving on its loop erasure, with edge occurrences counted.

## 3. A positive lower bound for road defects

Assume that $\mathcal B_\nu$ has a nontrivial maximal face, with extreme endpoints $a,b$ and supporting functional $\ell$ equal to one there. Damron and Hanson [6, Section 3, Propositions 3.2, 3.4 and Theorem 3.5] construct a stationary additive cocycle $\mathcal C$ with

$$
|\mathcal C(x,y)|\le T(x,y),\qquad \mathbb E\mathcal C(0,x)=\ell(x).
$$

The construction allows a prescribed supporting functional and requires no differentiability. Its moment and subcritical-zero-mass assumptions hold here. Conditioning on the full edge environment preserves additivity, domination and the mean, and gives an edge-measurable translation-covariant version. Countability of vertices and translations allows a common exceptional null set.

We use the road class of [1, Definition 9.1]. At scale $n$, positions are in $G_n=n^{-1}\mathbb Z^2$, while edge costs remain in their original units. Choose rational $v,w$ near $a,b$ inside the face cone and a positive rational $s<1/4$, and put 

$$
A=v+sw,\qquad B=w+sv,\qquad r=s/1000,\qquad
 \|x\|_*=\|[v\ w]^{-1}x\|_\infty .
$$

An admissible $d$-road, $d\in\{A,B\}$, is a stationary two-sided locally finite walk with nondecreasing nominal parameter, tracking within $r$ of the line $td$. Its restriction to a parameter interval depends on inputs within distance ten of that nominal interval. The inputs include independent private product variables, and the period costs are integrable. All fixed rational meshes are made lattice translations by restricting $n$ to sufficiently divisible integers.

With $\mathcal C_n(x,y)=\mathcal C(nx,ny)$, define 

$$
D(\gamma)=\tau(\gamma)-\mathcal C_n(x,y)\ge0,\qquad
Q_n(\gamma)=\tau(\gamma)-n\ell(y-x)
$$

for a path from $x$ to $y$. Defect is additive and nonnegative on forward subpaths. The random-cut identity of [1, Lemma 9.2] equates expected period defect with expected period excess $Q_n$. It uses stationarity and integrability. Let $b(n)$ be the infimum over admissible pairs of the larger of their two expected period defects.

**Proposition 3.1.**

There is $c_0>0$ such that $b(n)\ge c_0$ for all sufficiently large admissible $n$. The constants are uniform over road rules, sufficiently small $s$, and directions in fixed neighborhoods of the face endpoints.

**Proof.**

Use the four-road square of [1, Proposition 9.5, pp. 33--35]. Its side length is $L=200$ in $(A,B)$ coordinates. The bottom--right route $R_1$ and left--top route $R_2$ have the same locally chosen endpoints. For a common period bound $\beta$, 

$$
\tag{3.1}
 \mathbb ED(R_j)\le C_R\beta\quad(j=1,2),\qquad
 |\tau(R_1)-\tau(R_2)|\le D(R_1)+D(R_2),
$$

where $C_R=2(L+2)$.

The parallelogram $S$ centered at $(L/2)A$ with coordinate half-widths two contains a central portion of $R_1$. The entire input support of $R_2$, including its endpoints, lies outside $S$. This follows from the radius-ten locality bound and the separation from the top and left sides of the square. There are at most $C_V n^2$ vertices in $S$ and $C_E n^2$ edges with both endpoints in $S$. Discarding at most two partial edges from the central portion leaves endpoints separated by at least one in these coordinates. A microscopic edge has length at most $2K_{\rm lat}/n$. Thus its loop erasure contains at least $R=\lfloor n/(2K_{\rm lat})\rfloor$ edges, all in $S$. These geometric constants are uniform in the stated neighborhoods.

Transform just the edges with both endpoints in $S$ using $T_\delta$, with $\delta=\varepsilon/n$, leaving private inputs fixed. For large $n$, $R\ge n/(4K_{\rm lat})$. Lemma 2.2 shows that, except on an event of probability $q_n\le Cn^2e^{-cn}$, the old $R_1$ saves at least 

$$
\tag{3.2}
 \kappa\varepsilon,\qquad \kappa=g/(8K_{\rm lat})>0.
$$

No other cost increases. The route $R_2$ and its endpoints are unchanged even when its rule is recomputed. For the original and transformed joint laws $P,Q$, Lemma 2.1 gives 

$$
\|Q-P\|_{\mathrm{TV}}\le C_{\mathrm{TV}}\varepsilon,\qquad
C_{\mathrm{TV}}=\sqrt{C_E/6}.
$$

Set $\lambda=\kappa\varepsilon/2$, and let $E$ be the event that the current $R_2$ exceeds the current passage time between its endpoints by at least $\lambda$. When (3.2) holds and the old $D(R_1)+D(R_2)\le\lambda$, the old $R_1$ is a physical competitor cheaper than $R_2$ by at least $\lambda$ after perturbation. Markov's inequality and (3.1) give 

$$
Q(E)\ge1-q_n-\frac{2C_R\beta}{\lambda},\qquad
P(E)\ge1-q_n-C_{\mathrm{TV}}\varepsilon-\frac{2C_R\beta}{\lambda}.
$$

Under $P$, domination gives $D(R_2)\ge\lambda$ on $E$, whence 

$$
3C_R\beta\ge\lambda(1-q_n-C_{\mathrm{TV}}\varepsilon).
$$

Fix $0<\varepsilon\le1/2$ with $C_{\mathrm{TV}}\varepsilon\le1/4$ and then take $n$ large enough that $q_n\le1/4$. It follows that $\beta\ge\kappa\varepsilon/(12C_R)$. Taking the infimum proves the assertion.

This argument uses the old $R_1$ as a competitor; its recomputed version is irrelevant. It never compares calibrations under different laws and never assumes a selected path is independent of its weights.

## 4. General-law inputs to the contraction

We verify the remaining distribution-dependent inputs of Part II of [1]. The law $\nu$ remains fixed throughout.

### 4.1. Passage-time and path-length estimates

Damron and Kubota [7, Proposition 1.1] give

$$
0\le \mathbb ET(0,x)-\mu_\nu(x)
 \le C\sqrt{|x|_1\log(2+|x|_1)}.
$$

Damron, Hanson, and Sosoe [8, Theorem 1.1] give two-sided exponential concentration at the stronger scale $\sqrt{|x|_1/\log|x|_1}$ for $|x|_1>1$. Their assumptions are a positive exponential moment and $\nu(\{0\})<p_c$, both satisfied here. Bounded lattice distances are handled by a fixed coordinate path. Union bounds give the estimates for polynomially many pairs used in [1, Lemma 8.1]. Exponential moments also bound the expected maximum of polynomially many edge weights by $O(\log n)$. Attaching at most two partial edges therefore supplies the same metric-graph endpoint estimates.

Since $\tau>0$ almost surely, choose $\lambda_0$ with $3\mathbb Ee^{-\lambda_0\tau}\le1/2$. The simple-path count gives 

$$
\mathbb P(\text{a path from }V\text{ has at least }R\text{ edges
and cost at most }t)
 \le \frac83 |V|e^{\lambda_0t}2^{-R}.
$$

Here and below this event refers to self-avoiding paths. A coordinate path of $\ell_1$-length $m$ has exponential moment $(\mathbb Ee^{\theta\tau})^m$ for some $\theta>0$. Taking $t=cR$ with $c>0$ small and then $R\ge Cm$ gives the exponential geodesic-length and escape bounds required by [1, Lemma 9.3]. The same count proves existence of finite geodesics; absolute continuity gives uniqueness.

The restricted-geodesic concatenation of [1, Proposition 9.4] now applies. Its inputs are precisely these escape bounds, the mean metric estimate, and a coordinate-path second moment. Changing their constants changes the fixed anchor mesh and the lower threshold for $n$, and gives 

$$
\tag{4.1}
b(n)\le C_s\sqrt n\log(2+n)\le C'_s n^{3/4}
$$

for sufficiently large admissible $n$.

### 4.2. Local potentials and selected crossings

We describe the interfaces of the geometric argument to make the distribution transfer explicit. For any input road pair with period bound $\beta$, planar intersections supply local approximations, with $L^1$ error $C\beta$, to centered calibration increments. Lemma 10.2 of [1] is formulated for arbitrary independent coarse-cell variables. Finite conditional-expectation projections and an exterior detour give local endpoint potentials, or gauges. Their support radius depends on the original locality radius and a fixed coordinate comparison, not on the density.

Lemmas 10.4--10.6 of [1] give corrected-cost envelopes of mean $C\beta$, gauge envelopes of mean $C_s n^{\alpha'}$ for fixed $3/4<\alpha'<1$, and compatible gauges for a baseline in several independent exterior completions. The metric lower deficits and maximum-edge bound just verified are the extra probabilistic input to the gauge-envelope estimate. Finite averaging over mesh offsets preserves the estimates and support radius. The independent finite wall phases give column independence; fixed phase templates on sparse grids supply the independent fields needed for selected-path bounds.

Sections 12--14 of [1] then give estimates for the minimum corrected cost $X$ of a local crossing between successive $B$-walls in a narrow horizontal band. The negative first moment satisfies $\mathbb E(X/\beta)^-\le C$. For every fixed upper cap $K$ and tolerance $\eta>0$, a finite lower cap $J$ gives 

$$
\mathbb E\max(-J,\min(X/\beta,K))\le\eta.
$$

There is also a matched-cap conclusion. Given $M_0$ and a finite list of local nonnegative variables with uniformly bounded first moments, a fixed finite dyadic menu contains a deterministic $M\ge M_0$ such that 

$$
\tag{4.2}
 \mathbb E\operatorname{clip}_M(X/\beta)\le\eta,\qquad
M\sum_i\mathbb P(U_i>M)\le\eta,
 \quad \operatorname{clip}_M(z)=\max(-M,\min(z,M)).
$$

These conclusions are uniform over input rules with $c_0\le\beta\le2C_s n^{3/4}$.

For completeness, the probabilistic dependencies of these conclusions are as follows. Disjoint candidate supports give selected-cut envelopes with arbitrarily high fixed polynomial tails. Conditional access charges and forward corridors avoiding all observed halos give the finite-volume collection bound for tunnel savings. The bounded-displacement lattice matching of Lemma 12.4 transports an iid field by an area-preserving deformation. The weak second-moment bound, collision pruning and one transported chain control selected tails in a thin diagram. Finally, a long geodesic toward an extreme endpoint of the face, together with the metric bounds above, supplies many crossings in slowly varying rows. Bounded row concentration and the finite dyadic truncation argument give (4.2). These are the steps in Lemmas 12.1--12.9, Proposition 13.5 and Propositions 14.3--14.5 of [1]. They use independence, first-moment bounds, planarity, and norm geometry. No exponential density identity enters. In particular the argument does not assume a finite second moment for tunnel savings or uniform integrability of the positive link tails.

## 5. Preserving locality and excluding flat faces

**Proposition 5.1.**

For the fixed law $\nu$ and a hypothetical flat face, there are rational directions $v,w$, a positive rational $s$, an integer $D$, and $\rho<1$ such that 

$$
b(Dn)\le\rho b(n)
$$

for every sufficiently large admissible $n$.

**Proof.**

We transfer [1, Section 15, Proposition 15.2], using the inputs verified above. Compare each horizontal crossing with a baseline piece having the same endpoints. The short signed wall adjustments have mean absolute cost at most $C_1s\beta$. Keep the cheaper physical path. Its normalized corrected cost $Z$ has $\mathbb E|Z|\le C_0$. Applying (4.2) with the additional variable $Z^+$ gives 

$$
\tag{5.1}
 \mathbb E\operatorname{clip}_M(Z)\le C_1s+\eta,\qquad M\mathbb P(Z>M)\le\eta.
$$

Use actual $\nu$-weights in disjoint primary and spare tubes, and fresh independent $\nu$-weights for private exterior completions. The common-baseline gauge argument applies: every completed world has the same product marginal, and the baseline retains its own tube weights and private inputs. The entire primary field is independent of the spare baseline. The reference to an iid exponential complement in [1, Section 15.2] is replaced by an iid $\nu$ complement; all the independence and marginal-law assertions are preserved.

Fixed-length forward transitions to the spare road have fixed support. Asymmetric clipping and the negative first moment give a finite cost cap $K_\delta$ for which a transition fails its local test with probability at most $\delta$. Apply the stationary finite-range replacement lemma [1, Lemma 15.1] to short clusters of flags $\{Z>M\}$. Its mean output charge is at most 

$$
\mathbb E\operatorname{clip}_M(Z)+H_*Mp
 +C_0\{2G_*p+2(L_*+1)\delta\}
 +(H_*C_V+2K_\delta)p,\qquad p=\mathbb P(Z>M).                 \tag{5.2}
$$

This lemma is a statement about stationary local fields and their independence at a fixed separation. It uses only first moments. In particular, the success test may depend on the spare cost: its indicator is bounded by the event of a nearby primary flag before independence is applied.

The physical parameterization and endpoint accounting in Section 15.6 of [1] turn these charges into actual mean excess per old slot. They give tracking error $C_{\rm tr}s$ and input radius $R_{\rm out}$, with $C_{\rm tr},R_{\rm out},C_1$ independent of small $s$, the numerical caps, $\delta$, the input rule and $n$. All traversed edges lie in preserved tubes. No clipped cost is substituted for a physical traversal.

Choose an integer 

$$
D\ge\max(1000C_{\rm tr},R_{\rm out}/10,1).
$$

Then choose rational $s>0$ and $\varepsilon>0$ with $DC_1s<1/4$ and $D\varepsilon<1/4$. Choose $\delta$ to make the term proportional to $\delta$ in (5.2) at most $\varepsilon/3$, and obtain $K_\delta$. Choose $M_0$ large enough that $p\le C_0/M_0$ makes the remaining terms proportional to $p$ at most $\varepsilon/3$. Finally choose $\eta$ so the terms controlled by (5.1) and $Mp\le\eta$ are at most $\varepsilon/3$. Choose the finite matched-cap menu, then fix the geometric tolerances and rational directions for that menu. All choices precede $n$. The resulting actual mean excess per old slot is at most $(C_1s+\varepsilon)\beta$.

Group $D$ old slots into one new period and use spatial scale $Dn$. Costs remain unchanged, tracking is at most $s/1000$, and locality is at most ten. The private product inputs and their translation action reindex under this integer rescaling. Construct the other road in the same way. The common period bound is at most $D(C_1s+\varepsilon)\beta$, where $\rho=D(C_1s+\varepsilon)<1/2$.

By (4.1), choose pairs with $\beta\le b(n)+t\le2C_s n^{3/4}$ and let $t\downarrow0$. The thresholds for $n$ are uniform over these pairs, so the infimum need not be attained. The fixed integer $D$ preserves all final mesh divisibility conditions.

**Proof of Theorem 1.1.**

If a nontrivial flat face existed, Propositions 3.1 and 5.1 would give, for an admissible $n_0$ above their thresholds, 

$$
0<c_0\le b(D^kn_0)\le\rho^k b(n_0)\qquad(k\ge0).
$$

Letting $k\to\infty$ is a contradiction. Every nontrivial boundary segment of a convex norm ball lies in a supporting face. Thus the absence of such faces is exactly strict convexity.

The perturbation and positive-defect estimate themselves require no tail assumption. In this proof the exponential moment supplies the metric, maximum-edge and escape estimates in growing polynomial boxes. Weakening that assumption requires a new uniform treatment of those estimates; it is not a consequence of the change-of-law lemma alone.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

[1] OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape*, preprint, September 24, 2026, 95-page edition, pinned to the version linked below. [Versioned source PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf).

[2] ProofAtlas, *Strict Convexity of the Planar First-Passage Percolation Limit Shape*, Official Top 500, v36, status correction 4, December 5, 2026. [Problem entry](https://www.proofatlas.ai/open-problems/#problem-strict-convexity-planar-fpp-limit-shape) · [Versioned ranking data](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json).

[3] S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar first-passage percolation*, preprint, December 3, 2026 version, Theorem D, p. 5. [Versioned manuscript](https://github.com/nitromannitol/FPP-Geodesics/blob/9e730be7ed4d18f8fbc5b5d78447c65f77e258cd/papers/simplified/Combined/paper.pdf).

[4] J. M. Shunia, *Lean formalization of strict convexity for absolutely continuous edge laws*, 2026. [Theorem source in the `jshunia/autoresearch` repository](https://github.com/jshunia/autoresearch/blob/2d6679aa113e960f47013d417273ccdf57b337f4/fpp-absolutely-continuous/lean/PlanarFPP.lean#L62-L73).

[5] B. Dembin, D. Elboim, and R. Peled, *Coalescence of geodesics and the BKS midpoint problem in planar first-passage percolation*, Geometric and Functional Analysis **34** (2024), 733--797. [arXiv:2204.02332v5](https://arxiv.org/abs/2204.02332v5).

[6] M. Damron and J. Hanson, *Busemann functions and infinite geodesics in two-dimensional first-passage percolation*, Communications in Mathematical Physics **325** (2014), 917--963. [arXiv:1209.3036v1](https://arxiv.org/abs/1209.3036v1).

[7] M. Damron and N. Kubota, *Rate of convergence in first-passage percolation under low moments*, Stochastic Processes and their Applications **126** (2016), 3065--3076. [arXiv:1406.3105v3](https://arxiv.org/abs/1406.3105v3).

[8] M. Damron, J. Hanson, and P. Sosoe, *Subdiffusive concentration in first-passage percolation*, Electronic Journal of Probability **19** (2014), no. 109, 1--27. [arXiv:1401.0917v2](https://arxiv.org/abs/1401.0917v2).
