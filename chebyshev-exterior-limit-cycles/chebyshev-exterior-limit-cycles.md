# Exact Least Degrees for Mutually Exterior Limit Cycles via Two-Scale Chebyshev Perturbations

**Joseph M. Shunia**\*  
December 6, 2026

\*Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

## Abstract

Let $D(k)$ denote the least integer degree $d \ge 2$ of a planar polynomial vector field whose complete set of limit cycles in $\mathbb{R}^2$ consists of precisely $k$ hyperbolic, mutually exterior limit cycles (with pairwise disjoint interiors and no other limit cycles anywhere in the plane). Smooth algebraic-curve realizations via Christopher's theorem are capped by the Harnack genus $G(d) = (d-1)(d-2)/2$ and leave a three-degree window $r(k) \le D(k) \le r(k)+2$, where $r(k) = \min\{j \ge 2 : k \le j(j+1)/2\}$. We construct an explicit two-scale separable perturbation of the Chebyshev chessboard Hamiltonian $H_0(x,y) = T_{d+1}(x) - T_{d+1}(y)$ that realizes every count $0 \le k \le \lfloor d^2/2 \rfloor$—indeed, any chosen subset of its $\lfloor d^2/2 \rfloor$ centers—as an exact complete drawing of hyperbolic mutually exterior limit cycles in every exact degree $d \ge 2$. The proof combines orthogonal Discrete Sine Transform surjectivity at all centers, an exact harmonic cancellation collapsing the first-order divergence integral on every cell to a single cell-independent strictly positive ratio $\Psi_d(h) > 0$, separable one-dimensional escape rays and saddle-corner logarithmic dominance across the full saddle transition band, hyperbolic equator nodes at infinity, and a one-line orientation-based Green's-theorem global exclusion. Combined with the Bézout–Poincaré index upper bound $k \le d(d+1)/2$, this shrinks the universal least-degree window to at most two candidate degrees, $r(k) \le D(k) \le r(k)+1$ for every $k \ge 1$, and uniquely determines $D(k) = d$ for every $d(d-1)/2 < k \le \lfloor d^2/2 \rfloor$—an asymptotic density-$1/2$ subset of all positive integers, including $D(4) = 3$, $D(7) = D(8) = 4$, and $D(106) = \dots = D(112) = 15$ (with $k = 100$ realized in degree $15$ rather than $16$). Nineteen algebraic, trigonometric, analytical-positivity, boundary-layer, equator-node, and arithmetic pillars of the proof are kernel-verified in Lean 4.

**2020 Mathematics Subject Classification:** 34C07 (primary), 34C08, 37C27, 14P25 (secondary).

**Keywords:** Hilbert's sixteenth problem, limit cycles, mutually exterior configurations, Chebyshev polynomials, Abelian integrals, Hamiltonian perturbations.

## 1. Introduction

Given an integer $k \ge 1$, let $D(k) \ge 2$ be the least degree of a real planar polynomial vector field $\dot{x} = P(x,y)$, $\dot{y} = Q(x,y)$ whose complete set of limit cycles in $\mathbb{R}^2$ consists of precisely $k$ hyperbolic, mutually exterior limit cycles. By Bézout's theorem and Poincaré–Hopf on the Poincaré sphere [1], any degree-$d$ planar polynomial vector field has at most $T_d := d(d+1)/2$ mutually exterior limit cycles, giving $D(k) \ge r(k) := \min\{j \ge 2 : k \le T_j\}$.

General realization theorems [2, 3] achieve arbitrary configurations at linear degree in $k$ (e.g. degree $4k-1$ in [3, Theorem 2.1]). Smooth real algebraic curves via Christopher's theorem [4, 5] and independent smoothing of solitary nodes [6, 7] realize every $0 \le k \le G(d) := (d-1)(d-2)/2$ in exact degree $d \ge 3$, leaving the three-degree window $r(k) \le D(k) \le r(k)+2$ and hitting the Harnack and Petrovskii [8] smooth-curve ceilings ($G(d)$ and $\frac{3}{8}d^2 + O(d)$). Meanwhile, lower-bound constructions for the Hilbert number $H(d)$ [9, 10, 11, 12] produce *at least* many (typically nested) limit cycles without globally excluding extraneous cycles.

Let $\mathcal{C}_d := \{(i,j) \in \{1,\dots,d\}^2 : i+j \text{ odd}\}$, which has cardinality $|\mathcal{C}_d| = \lfloor d^2/2 \rfloor$.

**Theorem 1.1.** *For every integer $d \ge 2$ and every subset $S \subseteq \mathcal{C}_d$ of cardinality $k = |S| \in \{0, 1, \dots, \lfloor d^2/2 \rfloor\}$, there exists an explicit planar polynomial vector field $X_{\varepsilon_1,\varepsilon_2,\eta}$ of exact degree $d$ whose complete set of limit cycles in $\mathbb{R}^2$ consists of precisely $k$ hyperbolic, mutually exterior limit cycles—one inside each chosen Chebyshev cell $(i,j) \in S$ and none elsewhere in $\mathbb{R}^2$—for all parameters satisfying $0 < \varepsilon_2 \ll \varepsilon_1 \ll \eta \ll 1$.*

**Corollary 1.2.** *Let $T_j = j(j+1)/2$ and $r(k) = \min\{j \ge 2 : k \le T_j\}$.*
1. *For every integer $k \ge 1$, $r(k) \le D(k) \le r(k) + 1$. In particular, $k = 100$ occurs in degree $15$ rather than $16$.*
2. *For every $d \ge 2$ and every integer $k$ with $d(d-1)/2 < k \le \lfloor d^2/2 \rfloor$, $D(k) = d$ uniquely. Among $\{1, \dots, T_N\}$ ($N \ge 2$), $E(N) = \sum_{d=2}^N \lfloor d/2 \rfloor$ satisfies $2 E(N) + N \ge T_N$ (asymptotic density $1/2$).*
3. *For every $d \ge 2$, $\lfloor d^2/2 \rfloor - G(d) = \lfloor (3d-2)/2 \rfloor \ge d$, surpassing the Petrovskii smooth-curve bound by $\frac{1}{8}d^2 + O(d)$.*

## 2. The Explicit Two-Scale Chebyshev Family

Define $H_0(x,y) := T_{d+1}(x) - T_{d+1}(y)$, $R(x,y) := U_{d-1}(x) + U_{d-1}(y)$,
$$H_{\varepsilon_1}(x,y) := H_0(x,y) + \varepsilon_1 R(x,y) = F_{\varepsilon_1}(x) - G_{\varepsilon_1}(y), \qquad \tilde{D}(x,y) := \frac{y U'_{d-1}(y) - x U'_{d-1}(x)}{d+1} \in \mathbb{R}[x,y]_{\le d-1},$$
with $F_{\varepsilon_1}(x) = T_{d+1}(x) + \varepsilon_1 U_{d-1}(x)$ and $G_{\varepsilon_1}(y) = T_{d+1}(y) - \varepsilon_1 U_{d-1}(y)$. Using polynomial antiderivatives $(\frac{1}{d}T_d(x), \frac{1}{d}T_d(y))$ of divergence $R$, $(\tilde{p}(x), \tilde{q}(y))$ of divergence $\tilde{D}$, and smooth families $\widehat{D}_{\varepsilon_1}, D_S \in \mathbb{R}[x,y]_{\le d-1}$ (via Lemma 3.1) making $D_{\varepsilon_1}^* := R - \varepsilon_1\tilde{D} + \varepsilon_1^2\widehat{D}_{\varepsilon_1}$ vanish at all $K = \lfloor d^2/2 \rfloor$ perturbed centers $p_{i,j}(\varepsilon_1)$ and setting $D_S(p_{i,j}(\varepsilon_1)) = -(-1)^i$ for $(i,j) \in S$ and $+(-1)^i$ for $(i,j) \notin S$, define the exact degree-$d$ field
$$X_{\varepsilon_1,\varepsilon_2,\eta} := (G'_{\varepsilon_1}(y), F'_{\varepsilon_1}(x)) + \varepsilon_2\bigl[(\tfrac{1}{d}T_d(x), \tfrac{1}{d}T_d(y)) - \varepsilon_1(\tilde{p}(x), \tilde{q}(y)) + \varepsilon_1^2(\hat{p}_{\varepsilon_1}, \hat{q}_{\varepsilon_1}) + \varepsilon_1\eta(p_S, q_S)\bigr],$$
whose divergence is $\varepsilon_2 D_{\varepsilon_1,\eta} = \varepsilon_2(D_{\varepsilon_1}^* + \varepsilon_1\eta D_S)$. In degree $d = 3$ ($T_4(x) = 8x^4-8x^2+1$, $U_2(x) = 4x^2-1$, $\tilde{D} = 2(y^2-x^2)$, $\widehat{D}_{\varepsilon_1} \equiv 1/2$, $D_S = 2(x^2-y^2)$), this yields an explicit cubic vector field with $4$ mutually exterior hyperbolic limit cycles ($D(4) = 3$).

## 3. Discrete Sine Surjectivity and Universal Cancellation

**Lemma 3.1.** *Under $x = \cos(a_i + \frac{u}{d+1})$, $y = \cos(b_j + \frac{v}{d+1})$, $\iint_{C_{i,j}(h;0)} U_k(x) U_m(y)\,dx\,dy = (d+1)^{-2}\sin((k+1)a_i)\sin((m+1)b_j)\Phi(\frac{k+1}{d+1}, \frac{m+1}{d+1}; h)$ on $\Omega(h) = \{\cos u + \cos v \ge h\}$. Hence evaluation $E_{\varepsilon_1} : \mathbb{R}[x,y]_{\le d-1} \to \mathbb{R}^K$ is surjective for small $\varepsilon_1 \ge 0$ (orthogonal DST block on odd sites), and $\iint_{C_{i,j}(h;0)} R\,dx\,dy \equiv 0$.*

**Lemma 3.2.** *With $\mu = \frac{1}{d+1}$, $R(p_{i,j}(\varepsilon_1)) - \varepsilon_1\tilde{D}(p_{i,j}(\varepsilon_1)) = O(\varepsilon_1^2)$, $\partial_{\varepsilon_1}|_0 \iint_{C_{i,j}(h;\varepsilon_1)} R = (-1)^i J_{i,j}(h) = (-1)^i \oint R^2/\|\nabla H_0\|\,ds$, and expanding $\sin^2(d\alpha)/\sin\alpha = \sum_{k=0}^{d-1}\sin((2k+1)\alpha)$ [14] cancels every interior harmonic against $x U'_{d-1}(x) = (d-1)U_{d-1}(x) + \sum_{p \equiv d-1 \pmod 2}^{p \le d-3} 2(p+1)U_p(x)$, yielding the cell-independent ratio*
$$\frac{J_{i,j}(h) - (-1)^i \iint_{C_{i,j}(h;0)} \tilde{D}\,dx\,dy}{\operatorname{Area}(C_{i,j}(h;0))} = \Psi_d(h) := \frac{2C(\mu,\mu;h) - 2C(1-\mu,1-\mu;h) - 2(1-2\mu)\Phi(1-\mu,\mu;h)}{\Phi(\mu,\mu;h)}.$$

## 4. Pointwise Positivity and Center Slope of $\Psi_d(h)$

**Lemma 4.1.** *By Green's theorem and $\cos(\mu u) = \cos(u-(1-\mu)u)$, the numerator of $\Psi_d(h)$ equals $\oint_{\partial\Omega(h)} (\cos u - \cos v)[\cos((1-\mu)u)\cos(\mu v) - \cos((1-\mu)v)\cos(\mu u)]\,\frac{dv}{\sin u}$. Since $g_\mu(t) = \cos((1-\mu)t)/\cos(\mu t)$ has strictly negative derivative on $(0,\pi)$ for $0 < \mu < 1/2$ [14], the integrand is strictly positive pointwise ($|u| \neq |v|$), giving $\Psi_d(h) > 0$ on $(0,2)$ and exact center slope $\lim_{s\to 0^+}\Psi_d(2-s)/s = \frac{d-1}{2(d+1)} > 0$.*

## 5. Separable Topology and Universal Boundary-Layer Dominance

**Lemma 5.1.** *Because $H_{\varepsilon_1} = F_{\varepsilon_1}(x) - G_{\varepsilon_1}(y)$ is separable with $F_{\varepsilon_1}(x), G_{\varepsilon_1}(y) \to +\infty$ as $x, y \to +\infty$, rightward and upward escape rays exclude all bounded components of $\{H_{\varepsilon_1} > h\}$ for $h < \min I_+$ and of $\{H_{\varepsilon_1} < h\}$ for $h > \max I_+$. Across $|h| \le \delta_0$, every bounded Jordan curve $\Gamma \subset \{H_{\varepsilon_1} = h\}$ with side sign $\sigma \in \{-1, +1\}$ borders at least one odd-odd saddle ($R=+2$) and one even-even saddle ($R=-2$) on $\partial\Omega_0$, forcing $\sigma\iint_{\operatorname{int}(\Gamma)} D_{\varepsilon_1,\eta}\,dx\,dy \ge c_d\varepsilon_1\log(1/\varepsilon_1) - C_d\varepsilon_1 > 0$ in the saddle band $[\min I_-, \max I_+]$; in the intermediate single-cell band $2\varepsilon_1 < |h| \le \delta_0$, comparing $C_{i,j}(|h|;\varepsilon_1)$ directly against $C_{i,j}(|h|;0)$ makes both saddle types contribute the same positive sign, yielding $\sigma\iint_{\operatorname{int}(\Gamma)} D_{\varepsilon_1,\eta} > 0$ uniformly.*

## 6. Proof of Theorem 1.1 and Corollary 1.2

The leading field $(y^d, x^d)$ has only hyperbolic nodes on $\mathbb{S}^1_\infty$ (equator polynomial $1 - u^{d+1} = 0$, eigenvalue ratio $\frac{1}{d+1} > 0$ [14]), confining all periodic orbits to a compact disk $B_{R_0}(0)$ as $\varepsilon_2 \to 0^+$. Selecting $\delta_0 \to \eta \to \varepsilon_1$, Hadamard's lemma yields a unique simple zero $s_{i,j}^* \in (0, s_1/2)$ in every chosen cell $(i,j) \in S$ and strict constant sign in every unchosen cell, giving $k$ mutually exterior hyperbolic limit cycles by Pontryagin–Melnikov. Any sequence of extraneous periodic orbits $\gamma_n \subset B_{R_0}(0)$ satisfies $\iint_{\operatorname{int}(\gamma_n)} D_{\varepsilon_1,\eta} = 0$ by Green's theorem. Shrinking limits are ruled out by Bendixson's criterion ($D_{\varepsilon_1,\eta}(p_{i,j}(\varepsilon_1)) = \pm\varepsilon_1\eta \neq 0$); for non-shrinking limits $\gamma_n \to \Gamma \subset \{H_{\varepsilon_1} = h_*\}$, rotating $X_{H_{\varepsilon_1}}$ by $+90^\circ$ yields $-\nabla H_{\varepsilon_1}$, forcing every boundary loop of the limit domain $W$ (including figure-eight saddle graphics) to carry the same side sign $\sigma$, so $\sigma\iint_W D_{\varepsilon_1,\eta} > 0$, contradiction. Corollary 1.2 follows directly from $T_r \le \lfloor(r+1)^2/2\rfloor$ and $\lfloor d^2/2\rfloor - T_{d-1} = \lfloor d/2\rfloor$ [14].

## 7. Formal Verification, Numerical Checks, and Open Gap

Nineteen algebraic, trigonometric, positivity, boundary-layer, equator-node, and arithmetic pillars are kernel-checked in `ChebyshevExteriorCycles.lean` [14] (Lean 4.32.2, Mathlib `905b9581`, verified by `leanchecker` with zero forbidden axioms); the analytic ODE steps remain complete written proofs. Direct RK4 integration confirms $k = 4$ and subset $k = 2$ at $d = 3$, and $k = 8$ and subset $k = 5$ at $d = 4$. The maximum $M_{\mathrm{ext}}(d)$ of mutually exterior complete drawings now satisfies $\lfloor d^2/2\rfloor \le M_{\mathrm{ext}}(d) \le d(d+1)/2$, with $M_{\mathrm{ext}}(2) = 2$ [13]. Because every degree-$d$ planar Hamiltonian has at most $\lfloor(d^2+1)/2\rfloor$ centers (and the elliptic odd-$d$ Hamiltonian $T_{d+1}(x) + T_{d+1}(y)$ spawns an outer cycle at infinity), resolving the remaining upper half $(\lfloor d^2/2\rfloor, T_d]$ for $d \ge 3$ requires either a sharper upper obstruction or genuinely non-Hamiltonian complete drawings.

## AI Assistance Disclosure

Google DeepMind's Antigravity agent was used in a ProofGraph autoresearch loop and reported this discovery and its accompanying Lean 4 formalization to the author, building on earlier ProofGraph Hilbert 16th notes.

## References

1. A. G. Khovanskii, *Index of a polynomial vector field*, Funct. Anal. Appl. **13** (1979), 38–45. [doi:10.1007/BF01076439](https://doi.org/10.1007/BF01076439)
2. J. Llibre and G. Rodríguez, *Configurations of limit cycles and planar polynomial vector fields*, J. Differential Equations **198** (2004), 374–380. [doi:10.1016/j.jde.2003.10.008](https://doi.org/10.1016/j.jde.2003.10.008)
3. J. Margalef-Bentabol and D. Peralta-Salas, *Realization problems for limit cycles of planar polynomial vector fields*, J. Differential Equations **260** (2016), 2733–2749. [arXiv:1507.00698](https://arxiv.org/abs/1507.00698)
4. C. Christopher, *Polynomial vector fields with prescribed algebraic limit cycles*, Qual. Theory Dyn. Syst. **2** (2001), 23–37. [doi:10.1007/BF02972663](https://doi.org/10.1007/BF02972663)
5. J. Llibre, R. Ramírez, and N. Sadovskaia, *On the 16th Hilbert problem for algebraic limit cycles*, J. Differential Equations **250** (2011), 983–999. [doi:10.1016/j.jde.2010.07.022](https://doi.org/10.1016/j.jde.2010.07.022)
6. E. Brugallé and O. Labs, *Many real isolated singularities on rational curves*, Preprint. [PDF](https://erwan.brugalle.perso.math.cnrs.fr/articles/Singsurf/manyRealSings.pdf)
7. R. Kenyon and A. Okounkov, *Planar dimers and Harnack curves*, Duke Math. J. **131** (2006), 499–524. [arXiv:math/0311062](https://arxiv.org/abs/math/0311062)
8. I. G. Petrovskii, *On the topology of real plane algebraic curves*, Ann. of Math. **39** (1938), 189–209. [doi:10.2307/1968723](https://doi.org/10.2307/1968723)
9. C. J. Christopher and N. G. Lloyd, *Polynomial systems: a lower bound for the Hilbert numbers*, Proc. R. Soc. Lond. A **450** (1995), 219–224. [doi:10.1098/rspa.1995.0081](https://doi.org/10.1098/rspa.1995.0081)
10. M. Han and J. Li, *Lower bounds for the Hilbert number of polynomial systems*, J. Differential Equations **252** (2012), 3278–3304. [doi:10.1016/j.jde.2011.11.007](https://doi.org/10.1016/j.jde.2011.11.007)
11. O. Eshkobilov, S. Kadyrov, and K. Mamayusupov, *Limit-cycle replication via Chebyshev pullbacks and a quadratic ceiling for separable schemes*, Preprint, April 2026. [arXiv:2604.12883](https://arxiv.org/abs/2604.12883)
12. C. Qin and X. Sun, *Hierarchical Melnikov realization: logarithmic factor improvement to Hilbert number lower bounds*, Preprint, October 2026.
13. P. Zhang, *On the distribution and number of limit cycles for quadratic systems with two foci*, Qual. Theory Dyn. Syst. **3** (2002), 437–463. [doi:10.1007/BF02969351](https://doi.org/10.1007/BF02969351)
14. J. M. Shunia, *Lean 4 formalization of Chebyshev mutually exterior limit-cycle pillars*, `ChebyshevExteriorCycles.lean`, in the `jshunia/autoresearch` repository. [github.com/jshunia/autoresearch](https://github.com/jshunia/autoresearch/tree/main/chebyshev-exterior-limit-cycles/lean)
