# Finite-energy momentum tails obstructing classical Vlasov–Maxwell continuation

Joseph M. Shunia*

*Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

December 6, 2026

## Abstract

For the three-dimensional, one-species relativistic Vlasov–Maxwell system, we construct smooth finite-energy initial data with a local classical solution and no classical continuation through time one. The particle density has seven bounded derivatives, belongs to unweighted $H^5$ and has compact spatial support. Infinitely many momentum packets focus at one point under any proposed continuation. For each bounded decreasing radial momentum envelope $a$ with $\int_1^\infty r^2a(r)\,dr=\infty$, we construct such data bounded by $a$. If the integral converges, finite electric impulse on a backward light cone bounds the density at its tip. We also deduce from the compact-data global theorem that smooth compatible finite-energy data generate a unique global classical solution whenever their initial momentum support is bounded on each bounded spatial ball.  
**2020 Mathematics Subject Classification:** 35Q83 (primary), 35B44, 82C22 (secondary).  
**Keywords:** relativistic Vlasov–Maxwell system, momentum tails, classical continuation, charge concentration.

## 1. Introduction

A particle of momentum magnitude $P$ has relativistic speed close to one. A bounded force changes its velocity by only $O(P^{-1})$ over a fixed time interval. This permits very energetic particles to retain a prescribed focusing pattern even when their common electromagnetic field is unknown. Consider momentum shells of scale $P_k=2^{10k}$, with particle amplitude $P_k^{-3}$ and spatial width $\delta_k=2^{-4k}$ around trajectories aimed at one point. The kinetic-energy cost of the $k$th shell is of order $P_k\delta_k^3=4^{-k}$, whereas its charge-density contribution at a perfect focus is of order one. The summability of the first quantity and divergence of the sum of the second suggest a counterexample to continuation. Making this heuristic a classical initial-value problem requires smooth initial fields and a local solution for the full infinite tail. Those are the two additional parts of the construction below.

Ben-Artzi, Calogero and Pankavich [1] constructed spherically symmetric smooth global solutions with arbitrarily large finite charge density and electric field. Their Theorems 1–2 allow initially small density and field, or prescribed mass and focusing time. We use a similar comparison with free streaming to follow infinitely many packets aimed at one point.

OpenAI [2] proves global classical existence and uniqueness for the three-dimensional one-species system with smooth nonnegative particle data compactly supported in position and momentum. The initial fields satisfy both Gauss constraints, have finite energy and have bounded derivatives of all orders. We replayed the published Lean proof on its pinned toolchain. The data constructed here have unbounded momentum support.

ProofAtlas [3] asks whether *every* sufficiently regular finite-energy datum yields a global classical solution. Its scope note allows momentum tails. For the broad class that includes smooth compatible data admitting a local classical solution, Theorem 1.1 gives a negative answer. Sections 3 and 4 construct one such datum and prove short-time existence. Any global classical solution for this datum would have finite charge density at the origin at time one. Section 5 proves that the focusing packets make this density diverge.

The [accompanying Lean formalization](https://github.com/jshunia/autoresearch/tree/main/rvm-focusing-tails/lean) [4] verifies the transport step in this contradiction. For a proposed classical solution satisfying the initial packet lower bounds, Lean proves $f(1,0,\cdot)\notin L^1(\mathbb R^3)$. It also verifies the finite-electric-impulse upper bound in Section 6. The smooth data construction, its energy estimates and short-time existence are proved on paper. Section 7 gives a separate written proof of global evolution when initial momenta are bounded on each spatial ball.

We work in Gaussian units, writing

$$
v(p)=\frac{p}{\sqrt{1+|p|^2}},\qquad
 \rho(t,x)=\int_{\mathbb R^3}f(t,x,p)\,dp,\qquad
 j(t,x)=\int_{\mathbb R^3}v(p)f(t,x,p)\,dp.
\tag{1.1}
$$

The relativistic Vlasov–Maxwell system is 

$$
\partial_t f+v\cdot\nabla_x f+(E+v\times B)\cdot\nabla_p f=0,
\tag{1.2}
$$

$$
\partial_t E=\nabla\times B-4\pi j,\qquad
 \partial_t B=-\nabla\times E,
\tag{1.3}
$$

$$
\nabla\cdot E=4\pi\rho,\qquad \nabla\cdot B=0.
\tag{1.4}
$$

 Its total energy is

$$
\mathcal E(f,E,B)=\iint_{\mathbb R^6}\sqrt{1+|p|^2}f(x,p)\,dx\,dp
       +\frac1{8\pi}\int_{\mathbb R^3}(|E|^2+|B|^2)\,dx.
\tag{1.5}
$$

Here $C_b^m$ denotes functions with bounded continuous derivatives through order $m$; $H^m$ is the usual unweighted $L^2$ Sobolev space. By a classical solution on a closed time interval we mean that $f,E,B$ are jointly $C^1$ up to its endpoints, that the integrals in (1.1) are finite at every point, and that (1.2)–(1.4) hold pointwise.

**Theorem 1.1.**

There exist nonnegative initial particle data 

$$
f_0\in C^\infty(\mathbb R^6)\cap C_b^7(\mathbb R^6)\cap H^5(\mathbb R^6),
$$

 supported in a fixed compact spatial annulus, and initial fields 

$$
E_0\in C_b^\infty(\mathbb R^3)\cap\bigcap_{m\ge0}H^m(\mathbb R^3),
 \qquad B_0=0,
$$

 with the following properties. The Gauss constraints hold and $\mathcal E(f_0,E_0,B_0)<\infty$. For some $\tau>0$ there is a finite-energy classical solution on $[0,\tau]$ with these data. There is no classical solution with these data on $[0,1]$. The initial data are invariant under simultaneous rotations of position and momentum, but the last assertion places no symmetry assumption on a putative continuation.

The local-existence input for finite truncations is the established compact-data theory and bounded-momentum continuation of Glassey–Strauss [5]; we use the precise formulation recorded by Luk–Strain [6, Theorem 1.1 and footnote 1]. Each truncation meets its compact-support and $H^5$ hypotheses. We derive all uniform estimates needed to pass to the noncompact datum. Both counterexample constructions use only this local theory and its continuation criterion.

## 2. High-momentum trajectories

For fields $E,B$, characteristics satisfy 

$$
\dot X(s)=v(P(s)),\qquad
 \dot P(s)=E(s,X(s))+v(P(s))\times B(s,X(s)).
$$

 The elementary inequality

$$
\|Dv(q)\|\le (1+|q|^2)^{-1/2}
\tag{2.1}
$$

controls their deviation from free streaming. All constants denoted by $C$ below are independent of the shell index and the number of shells.

**Lemma 2.1.**

Suppose $C^1$ fields are bounded by $|E|+|B|\le K$ on $[0,1]\times\overline{B(0,1)}$. For the backward characteristic through $(1,0,p)$ with $|p|\ge2K+2$, let $(X_0,P_0)$ be its value at time zero. Then

$$
|P_0-p|\le K,\qquad |X_0+v(P_0)|\le \frac{CK}{|p|}.
\tag{2.2}
$$

More generally, if the fields are bounded by $M$ along all backward trajectories from $(t,x,p)$, $0\le t\le1$, then for $|p|\ge2Mt+2$,

$$
|P_0-p|\le Mt,\qquad
 |X_0+v(P_0)-[x+(1-t)v(p)]|\le \frac{CMt}{|p|}.
\tag{2.3}
$$

*Proof.* The speed is less than one, so the first backward trajectory stays in the closed unit ball. Its force has magnitude at most $K$; hence $|P(s)-p|\le K$. The momenta and the line segments between them lie in the ball $B(p,K)$, on which $|q|\ge|p|/2$. Applying (2.1) gives 

$$
|X_0+v(P_0)|
 =\left|\int_0^1[v(P_0)-v(P(s))]\,ds\right|
 \le CK/|p|.
$$

 For the second assertion $|P(s)-p|\le Mt$ and 

$$
X_0+v(P_0)-x-(1-t)v(p)
 =[v(P_0)-v(p)]-\int_0^t[v(P(s))-v(p)]\,ds.
$$

 The same derivative bound proves (2.3). Bounded force also ensures existence of the backward trajectory throughout the indicated interval.

$\square$

## 3. Initial packets and smooth charge

Choose radial $C^\infty$ functions $0\le\phi,\psi\le1$ such that $\phi=1$ on $|z|\le1$, $\phi=0$ on $|z|\ge2$, $\operatorname{supp}\psi\subset\{1<|q|<2\}$, and $\psi=1$ on $5/4\le|q|\le7/4$. For $k\ge1$ set

$$
P_k=2^{10k},\qquad \delta_k=P_k^{-2/5}=2^{-4k},
 \qquad R_k=P_k^{7/10}=2^{7k}.
\tag{3.1}
$$

The primary packets and their densities are

$$
F_k(x,p)=P_k^{-3}\psi(p/P_k)
        \phi\bigl((x+v(p))/\delta_k\bigr),
 \qquad \rho_k(x)=\int F_k(x,p)\,dp.
\tag{3.2}
$$

**Lemma 3.1.**

The functions $\rho_k$ are radial and supported in a fixed annulus $3/4<|x|<5/4$, within a radial shell of thickness $C\delta_k$. For every nonnegative integer $a$,

$$
\|D_x^a\rho_k\|_\infty\le C_a\delta_k^{2-a},\qquad
 \|D_x^a\rho_k\|_2^2\le C_a\delta_k^{5-2a}.
\tag{3.3}
$$

The mass of $F_k$ is a fixed positive constant times $\delta_k^3$, and its kinetic energy is at most $CP_k\delta_k^3$.

*Proof.* For $|p|\asymp P_k$, one has $|v(p)|=1+O(P_k^{-2})$. The support condition $|x+v(p)|\le2\delta_k$ therefore confines $|x|$ to the asserted shell. At fixed $x$ and $|p|$, the permitted directions $p/|p|$ form a spherical cap of area at most $C\delta_k^2$: the sphere of radius $|v(p)|$, bounded above and below by positive constants, is intersected with a ball of radius $2\delta_k$. An $x$ derivative costs $\delta_k^{-1}$ and does not enlarge this cap. Integrating over the momentum shell of volume $O(P_k^3)$ proves the first estimate. The spatial shell has volume $O(\delta_k)$, giving the second. For the mass, integrate in $x$ first and translate by $-v(p)$. The kinetic estimate follows from $\sqrt{1+|p|^2}\le CP_k$ on the support.

$\square$

The sum of the primary densities need not have all bounded derivatives at $|x|=1$. To make it smooth while retaining nonnegative particle data, choose a radial $H\in C_c^\infty(\mathbb R^3)$, supported in $1/2<|x|<2$, equal to one on the support of every $\rho_k$. Take a fixed $C_0$ large enough that

$$
b_k(x):=C_0\delta_k^2H(x)-\rho_k(x)\ge0.
\tag{3.4}
$$

Choose a nonnegative radial $\chi\in C_c^\infty(\mathbb R^3)$, supported in $1<|q|<2$, with integral one. Define

$$
G_k(x,p)=b_k(x)R_k^{-3}\chi(p/R_k),\qquad
 f_0(x,p)=\sum_{k=1}^\infty(F_k+G_k)(x,p).
\tag{3.5}
$$

Each of the two families of momentum shells is disjoint, so their combined overlap multiplicity is at most two. The sum is locally finite in phase space and is therefore $C^\infty$. It is nonnegative and invariant under $(x,p)\mapsto(Ox,Op)$ for $O\in SO(3)$. Its spatial density is exactly

$$
\rho_0(x)=C_0 H(x)\sum_{k=1}^\infty\delta_k^2.
\tag{3.6}
$$

Set $B_0=0$ and, for $r=|x|>0$, put

$$
E_0(x)=\frac{m_0(r)}{r^3}x,
 \qquad m_0(r)=4\pi\int_0^r s^2\rho_0(s)\,ds,
 \qquad E_0(0)=0.
\tag{3.7}
$$

The field vanishes near zero, is smooth, and decays as $r^{-2}$ at infinity. All of its derivatives are bounded and square integrable. The initial Gauss constraints follow directly.

**Proposition 3.2.**

The datum in (3.5) has finite particle energy and belongs to $C_b^7(\mathbb R^6)\cap H^5(\mathbb R^6)$. Its initial field has finite energy and belongs to every $H^m$ and to $C_b^\infty$.

*Proof.* Lemma 3.1 bounds the primary particle energy by

$$
C\sum_kP_k\delta_k^3=C\sum_kP_k^{-1/5}<\infty.
\tag{3.8}
$$

The background has mass at most $C\delta_k^2$ and momentum comparable to $R_k$, so its particle energy is at most

$$
C\sum_kR_k\delta_k^2=C\sum_kP_k^{-1/10}<\infty.
\tag{3.9}
$$

These estimates include the entire positive correction. For example, the first primary shell has $P_1=1024$, $\delta_1=1/16$ and energy scale $1/4$, while its background has $R_1=128$ and energy scale $1/2$.

For total derivative order at most seven, pure $x$ derivatives give the largest bounds. The primary bound is $CP_k^{-3}\delta_k^{-7}=CP_k^{-1/5}$; for the background it is $CR_k^{-3}\delta_k^{-5}=CP_k^{-1/10}$, by (3.3) and (3.4). For each $r\ge1$, $D_p^r v=O(P_k^{-r})$ on the primary shell; a momentum derivative can thus introduce $P_k^{-1}\delta_k^{-1}$ or a better factor. Derivatives of the momentum cutoffs cost $P_k^{-1}$ or $R_k^{-1}$. The same bounds therefore dominate all mixed derivatives of the indicated total orders. Bounded overlap proves $f_0\in C_b^7$.

For the $H^5$ norm, the primary packet has spatial volume $O(\delta_k^3)$ for each $p$, and momentum volume $O(P_k^3)$. Each derivative of total order at most five consequently has squared $L^2$ norm at most

$$
CP_k^{-3}\delta_k^{3-10}=CP_k^{-1/5}.
\tag{3.10}
$$

For the background, integrating the rescaled $\chi$ and using (3.3) gives the corresponding bound

$$
CR_k^{-3}(\delta_k^4+\delta_k^{-5})\le CP_k^{-1/10}.
\tag{3.11}
$$

Both series converge; bounded overlap proves the Sobolev assertion. The field assertions follow from (3.7), including its smoothness near zero and its differentiated Coulomb tail.

$\square$

## 4. A common local classical lifespan

Let $f_0^N$ be (3.5) truncated at $k=N$ and let $E_0^N$ be the field of $\rho_0^N=C_0H\sum_{k\le N}\delta_k^2$. These are smooth compatible data with compact particle support. Compact-data local theory supplies a classical solution; the usual differentiated equations preserve smoothness for each fixed truncation. Uniqueness and rotation covariance preserve simultaneous rotations. A smooth radial divergence-free magnetic field is zero. The electric field is radial, and Gauss’ law gives

$$
B^N=0,\qquad E^N(t,x)=\frac{m^N(t,r)}{r^3}x,
 \qquad m^N(t,r)=4\pi\int_0^r s^2\rho^N(t,s)\,ds.
\tag{4.1}
$$

**Lemma 4.1.**

For a smooth radial density $\rho$ supported in $|x|\le3$, its field in (4.1) satisfies

$$
\|E\|_\infty+\|D_xE\|_\infty\le C\|\rho\|_\infty,
 \qquad \|D_x^2E\|_\infty\le C\|D_x\rho\|_\infty.
\tag{4.2}
$$

*Proof.* Write $E(x)=a(r)x$, where $a(r)=4\pi r^{-3}\int_0^r s^2\rho(s)\,ds$. Then $|a|\le(4\pi/3)\|\rho\|_\infty$ and $ra'=4\pi\rho-3a$. This bounds $D_xE$; the support bound controls $E$ itself inside and outside the ball of radius three. Also 

$$
4\pi\rho(r)-3a(r)
 =\frac{12\pi}{r^3}\int_0^r s^2[\rho(r)-\rho(s)]\,ds,
$$

 so $|a'|\le C\|D_x\rho\|_\infty$. Differentiating $ra'$ yields $ra''=4\pi\rho'-4a'$. Cartesian second derivatives of $a(r)x$ are bounded by $C(|a'|+r|a''|)$. This proves the second estimate away from zero, and smoothness extends it through zero.

$\square$

**Proposition 4.2.**

There exists $\tau>0$, independent of $N$, such that the truncated solutions exist on $[0,\tau]$. A subsequence converges locally in $C^1$ to a finite-energy classical solution with initial data $(f_0,E_0,0)$.

*Proof.* We first bound the density and force uniformly. Bootstrap $\|E^N\|_\infty\le M$ on an interval of length $\tau\le1/2$. Choose $\tau$ so that $M\tau$ is smaller than fixed small multiples of $P_1\delta_1$ and $R_1$. Let $F_k^N,G_k^N$ denote the initial packets transported by this solution’s characteristic flow; their sum is $f^N$. The momentum change is at most $M\tau$. Thus a transported primary packet has $|p|\asymp P_k$, and Lemma 2.1 gives

$$
F_k^N(t,x,p)\ne0\quad\Longrightarrow\quad
 |x+(1-t)v(p)|\le C\delta_k.
\tag{4.3}
$$

Indeed the error is at most $CM\tau/P_k$, and $P_k\delta_k$ increases with $k$. Because $1-t\ge1/2$, the same spherical-cap argument as in Lemma 3.1 confines the permitted momentum directions at fixed $x,|p|$ to area $C\delta_k^2$. The amplitude is at most $P_k^{-3}$, giving $\int F_k^N\,dp\le C\delta_k^2$. For the background, $|p|\asymp R_k$ and $0\le G_k^N\le C\delta_k^2R_k^{-3}$, so $\int G_k^N\,dp\le C\delta_k^2$ without an angular estimate. Consequently

$$
\sup_{N,t,x}\rho^N(t,x)\le C\sum_{k\ge1}\delta_k^2=:D<\infty
\tag{4.4}
$$

throughout the bootstrap interval. Particle speeds are less than one, so spatial support stays in $|x|\le3$. Lemma 4.1 bounds the field by $CD$. Choose $M>2CD$, enlarging it if necessary to dominate all initial fields, and then choose $\tau$ as above. The bootstrap improves strictly. For each fixed $N$ its momentum support remains bounded by its initial bound plus $M\tau$. Compact-data continuation [6, Theorem 1.1] therefore extends it to this common $\tau$.

To obtain a classical limit, (4.2) first bounds $D_xE^N$ uniformly. The variational equations and Gronwall’s inequality give uniform first derivatives of the characteristic flows and their inverses. The initial first-derivative envelopes of $F_k,G_k$ are, respectively, 

$$
CP_k^{-3}\delta_k^{-1},\qquad CR_k^{-3}\delta_k.
$$

 Their momentum derivatives satisfy smaller bounds. The chain rule, (4.3), and the background shell-volume estimate give

$$
\sup_{N,t,x}\int|D_xf^N(t,x,p)|\,dp
 \le C\sum_{k\ge1}\delta_k<\infty.
\tag{4.5}
$$

In particular $D_x\rho^N,D_xj^N$ are uniformly bounded, and Lemma 4.1 bounds $D_x^2E^N$ uniformly using only one derivative of $\rho^N$.

Since $B^N=0$, Maxwell’s equation gives $\partial_t E^N=-4\pi j^N$. It also bounds $\partial_tD_x E^N$ using (4.5). For the remaining second time derivative, integrate the Vlasov equation against $v_i$ to obtain, with summation over $l$,

$$
\partial_t j_i^N
 =-\partial_{x_l}\int v_i v_l f^N\,dp
   +E_l^N\int(\partial_{p_l}v_i)f^N\,dp.
\tag{4.6}
$$

Integration by parts is legitimate for each compact truncation. Equations (4.4)–(4.5) and $|v|,\|Dv\|\le1$ bound this expression uniformly. Thus the fields have uniformly bounded second spacetime derivatives.

On any compact momentum set, all backward initial momenta remain in a fixed larger compact set. There $f_0^N=f_0$ for all sufficiently large $N$. Uniform second spatial derivatives of $E^N$ give uniform second phase-space derivatives of the characteristic flows. The resulting local second derivatives of $f^N$, together with the Vlasov equation and the field time-derivative bounds, bound all its second spacetime and phase-space derivatives on compact sets. Arzelà–Ascoli and a diagonal argument yield 

$$
f^N\longrightarrow f,\qquad E^N\longrightarrow E
 \quad\hbox{locally in }C^1([0,\tau]\times\mathbb R^6)
 \quad\hbox{and }C^1([0,\tau]\times\mathbb R^3),
$$

 respectively, along a subsequence.

The charge and current integrals pass to the limit as well. The contribution of omitted high primary and background shells is bounded uniformly in $N,t,x$ by the corresponding tail of $C\sum_k\delta_k^2$; for their first spatial derivatives the bound is the tail of $C\sum_k\delta_k$. A bounded momentum displacement enlarges any momentum cutoff by at most $M\tau$, so these shell bounds give uniformly small momentum tails. Integrals over bounded momentum sets converge locally uniformly by the $C^1$ convergence. The limit therefore satisfies the Vlasov equation, both Maxwell equations and both Gauss constraints. Nonnegativity and initial values are preserved.

Finally, the compact truncations conserve the nonnegative energy (1.5), and their initial energies are uniformly bounded by Proposition 3.2. Fatou’s lemma gives finite particle and field energy at each time of $[0,\tau]$. This proves local finite-energy classical solvability.

$\square$

## 5. Excluding classical continuation

*Proof of Theorem 1.1.* The construction and Propositions 3.2 and 4.2 establish all initial-data and local-existence assertions. Suppose a classical solution with these data exists on $[0,1]$. Its fields have a finite bound 

$$
K=\sup_{[0,1]\times\overline{B(0,1)}}(|E|+|B|).
$$

 For each sufficiently large $k$, take any final momentum in the annulus

$$
\frac43P_k\le|p|\le\frac53P_k.
\tag{5.1}
$$

Lemma 2.1 shows that $|P_0-p|\le K$. For large $k$ this puts $P_0/P_k$ in the plateau $5/4\le|q|\le7/4$ of $\psi$. Moreover, 

$$
|X_0+v(P_0)|\le CK/P_k<\delta_k,
$$

 because $P_k\delta_k=P_k^{3/5}\to\infty$. Thus $F_k(X_0,P_0)=P_k^{-3}$. Constancy along characteristics and nonnegativity of all initial packets give 

$$
f(1,0,p)=f_0(X_0,P_0)\ge P_k^{-3}
 \quad\hbox{for all }p\hbox{ in (5.1)}.
$$

 The annuli are disjoint and each has volume $cP_k^3$ for a fixed $c>0$. It follows that

$$
\rho(1,0)=\int_{\mathbb R^3}f(1,0,p)\,dp
 \ge\sum_{k\text{ sufficiently large}}c=+\infty.
\tag{5.2}
$$

This contradicts the definition of a classical solution, and also the Gauss constraint for a $C^1$ electric field. No symmetry of the hypothetical continuation has been used.

$\square$

The contradiction uses bounded fields on a hypothetical classical continuation. It establishes failure of classical existence through time one. The argument leaves the first breakdown time undetermined.

## 6. The momentum-envelope threshold

Let $a:[0,\infty)\to[0,\infty)$ be bounded and nonincreasing. We call $a$ a momentum envelope on a spatial set $D$ if $f_0(y,p)\le a(|p|)$ for every $y\in D$ and $p\in\mathbb R^3$.

**Theorem 6.1.**

If $\int_1^\infty r^2a(r)\,dr=\infty$, the initial data in Theorem 1.1 can be chosen with $f_0(x,p)\le a(|p|)$ everywhere. If $\int_1^\infty r^2a(r)\,dr<\infty$ and $a$ is a momentum envelope on the closed ball $\overline B_t(x)$, the density transported to $(t,x)$ by classical characteristics satisfies

$$
\rho(t,x)\le 4\pi\left(\frac{a(0)J^3}{3}
             +\int_0^\infty (s+J)^2a(s)\,ds\right),\qquad
 J=\int_0^t\sup_{|y-x|\le t-s}|E(s,y)|\,ds .
\tag{6.1}
$$

In particular, this density remains bounded as the tip varies over a family of such cones with the same envelope and uniformly bounded $J$.

*Proof.* For the upper bound, follow a characteristic backwards from $(t,x,p)$. Its initial position belongs to $\overline B_t(x)$. The magnetic force is perpendicular to the momentum. Differentiating $\sqrt{\varepsilon^2+|P(s)|^2}$ along the trajectory bounds the magnitude of its derivative by $|E(s,X(s))|$. Letting $\varepsilon$ decrease to zero gives $|P(0)|\ge (|p|-J)_+$, where $u_+=\max(u,0)$. Thus $f(t,x,p)\le a((|p|-J)_+)$. Integration in spherical coordinates, split at radius $J$, gives (6.1). Boundedness of $a$ handles the origin and the assumed integral controls the tail.

Now suppose the integral diverges. Keep $P_k,\delta_k,F_k,b_k,H$ from Section 3, and change the background momentum scale to $R_k=P_k^{3/4}$. With the same normalized bump $\chi$, set 

$$
G_k=b_k R_k^{-3}\chi(p/R_k),\qquad
 \lambda_k=\min\{1,P_k^3 a(2P_k)\},\qquad
 f_0=c\sum_{k\ge1}\lambda_k(F_k+G_k).
$$

 The heights of $F_k$ and $G_k$ are at most $P_k^{-3}$ and $C\delta_k^2 R_k^{-3}=CP_k^{-61/20}$, respectively. Both have $|p|\le2P_k$. Since the combined overlap multiplicity is at most two, a fixed sufficiently small $0<c\le1$ gives $f_0\le a(|p|)$. Monotonicity and $P_{k+1}/P_k=2^{10}$ give 

$$
\int_{2P_k}^{2P_{k+1}}r^2a(r)\,dr\le C P_k^3a(2P_k).
$$

 The series of the right-hand terms diverges. If infinitely many of the numbers $P_k^3a(2P_k)$ exceed one, their capped sum diverges. Otherwise only finitely many terms are changed. Thus $\sum_k\lambda_k=\infty$.

The initial charge is $cC_0H\sum_k\lambda_k\delta_k^2$. Take its radial electric field (3.7) and $B_0=0$. The weighted packets are locally finite in phase space. The primary estimates of Proposition 3.2 still hold. For the backgrounds the energy per shell is at most $CR_k\delta_k^2=CP_k^{-1/20}$. Derivatives through order seven are bounded by $CR_k^{-3}\delta_k^{-5}=CP_k^{-1/4}$. The squared $H^5$ bound per shell is $CR_k^{-3}(\delta_k^4+\delta_k^{-5})$, which is summable. This gives all initial regularity and energy assertions in Theorem 1.1.

For local existence apply the truncation argument of Proposition 4.2. Its primary cap estimate is unchanged. On the same field bootstrap the transported background has height at most $C\lambda_k\delta_k^2R_k^{-3}$ on a momentum annulus of volume $O(R_k^3)$. The new $R_1$ is larger than the original one, so the restriction on $M\tau$ there still suffices. The density and the first spatial derivative integrated in momentum are bounded per shell by $C\delta_k^2$ and $C\delta_k$, respectively. For the latter bound use initial derivative heights $CP_k^{-3}\delta_k^{-1}$ and $CR_k^{-3}\delta_k$ and the uniform first derivative of the flow. Both series converge. The radial field bounds, common lifespan, local $C^1$ compactness and passage of the charge and current to the limit now follow by the proof of Proposition 4.2.

Finally, a classical continuation through time one would have bounded fields on the closed backward cone from $(1,0)$. Lemma 2.1 places the initial point of every terminal momentum in (5.1) on the $k$th primary plateau for all sufficiently large $k$. Its height is $c\lambda_k P_k^{-3}$ and the annulus has volume comparable to $P_k^3$. Summing over the disjoint annuli would give $\rho(1,0)\ge c'\sum_{k\gg1}\lambda_k=\infty$.

$\square$

For example, consider $a_\alpha(r)=(1+r)^{-3}[\log(e+r)]^{-\alpha}$ with $\alpha\ge0$. At large radii its weighted integral has the same convergence as $\int_2^\infty dr/[r(\log r)^\alpha]$. The counterexample fits under $a_\alpha$ for $0\le\alpha\le1$, including the inverse logarithm. For $\alpha>1$, (6.1) gives a density bound for finite $J$. The latter estimate leaves open whether $J$ stays finite up to a prospective singular time.

## 7. Global evolution from locally bounded initial momenta

**Theorem 7.1.**

Suppose $f_0\ge0,E_0,B_0$ are smooth, satisfy (1.4) at time zero and have finite total energy. Suppose that for each bounded spatial ball $D$ there is a finite $P_D$ with $f_0(x,p)=0$ whenever $x\in D$ and $|p|>P_D$. Then the data admit a unique global classical solution. It is smooth, conserves total energy and has bounded momentum support on every bounded spacetime cylinder. The conclusion holds without a size or symmetry assumption.

*Proof.* We use the global compact-data theorem of OpenAI [2]. It applies to smooth compactly supported phase-space particle data and smooth finite-energy fields with bounded derivatives of every order satisfying the constraints. The substitution $f_{\rm OAI}=4\pi f$ gives its normalization.

Fix $R>0$. Choose a smooth cutoff $0\le\eta\le1$ supported in $B_{2R}$ and equal to one near $\overline B_R$, both balls centered at zero. The localized particle datum $\eta f_0$ has compact phase support. For each initial field $U=E_0,B_0$, set 

$$
g=-\nabla\eta\cdot U,\qquad Dg(x)=x\int_0^1 s^2g(sx)\,ds,\qquad
 U^R=\eta U+Dg .
$$

 The divergence of $Dg$ is the integral of $\partial_s(s^3g(sx))$ and hence equals $g$. On $B_R$ the correction vanishes. At $x=r\omega$ with $r>2R$, it equals $\omega r^{-2}\int_0^{2R}u^2g(u\omega)\,du$. Its derivatives of order $m$ decay as $O_m(r^{-2-m})$. Consequently $U^R$ is smooth, belongs to $L^2$ with bounded derivatives of all orders, and has divergence $\eta\,\operatorname{div}U$. Both constraints hold for the extended data, and the compact-data theorem gives their global smooth solution.

To see that extensions agree, fix $0<t<R$ and consider two classical solutions sharing the original data on $B_R$. On the closed cone $0\le s\le t$, $|x|\le R-s$, their fields are bounded. A backward particle path stays in this cone since $|v|\le1$, and its momentum changes by at most $t\sup(|E|+|B|)$. The two particle distributions therefore vanish outside a common finite momentum ball $B_Q$ on the cone. Write $h,e,b$ for the differences of $f,E,B$. The transport equation for $h$ with the first force has source $-(e+v\times b)\cdot\nabla_p f_2$. Define 

$$
H(s)=\int_{B_{R-s}}\left(|e|^2+|b|^2+\int_{\mathbb R^3}h^2\,dp\right)dx .
$$

 The phase-space transport field has zero divergence because $v$ is a momentum gradient. The boundary fluxes in the transport and Maxwell energy identities are dominated by the energy removed by the shrinking boundary, using $|v|\le1$ and $2|(e\times b)\cdot n|\le |e|^2+|b|^2$. The derivative $\nabla_p f_2$ is bounded on the compact region in use, and $|\delta j|^2\le |B_Q|\int h^2\,dp$. Cauchy–Schwarz in the source terms gives $H'(s)\le C H(s)$. Since $H(0)=0$, Gronwall’s inequality gives agreement throughout the cone.

The cones $s+|x|<R$ exhaust all forward spacetime. Their consistent solutions give a global smooth solution, and the same comparison gives uniqueness in the stated classical class. Any bounded spacetime cylinder lies in a cone with a finite momentum bound there. For energy conservation write $u$ for the energy density in (1.5). Its flux is $S=\int p f\,dp+(E\times B)/(4\pi)$. The equations give $\partial_tu+\operatorname{div}S=0$ and $|S|\le u$. Integrating over shrinking and expanding balls yields 

$$
\int_{B_r}u(t)\,dx\le\int_{B_{r+t}}u(0)\,dx,\qquad
 \int_{B_r}u(0)\,dx\le\int_{B_{r+t}}u(t)\,dx .
$$

 Letting $r\to\infty$ gives conservation of finite total energy.

$\square$

For example, $f_0(x,p)=e^{-|x|^2}\phi(p)$ with a nonnegative smooth unit-ball bump $\phi$, its Coulomb electric field and $B_0=0$ satisfy the theorem. The cloud extends throughout space. Its evolution inside $B_1$ up to time two is determined by an extension of the data on $B_4$.

**Corollary 7.2.**

If the data in Theorem 7.1 have bounded derivatives of all orders and $f_0$ vanishes for $|p|>P_0$ everywhere, then for each finite $T$ there is a single momentum bound on $[0,T]\times\mathbb R^3$.

*Proof.* Center the preceding cutoff at $y$ with $R=T+2$ fixed. On each fixed ball, the translated fields $U(y+\cdot)$ tend to zero in $C^6$ as $|y|\to\infty$. Indeed they are precompact there by the bounded derivatives, and the $L^2$ tail forces every limit to vanish. The same reasoning applies to $f_0(y+\cdot,\cdot)$ on a fixed phase-space cylinder using its finite mass, nonnegativity and uniform momentum support. After extension the initial $H^6$ norms tend to zero. Inside $B_{2R}(y)$ this follows from the integral formula for $Dg$, and outside from its differentiated $r^{-2}$ formula with coefficients tending to zero.

Put $Y=\|f\|_{H^6}+\|(E,B)\|_{H^6}$ for the extended solutions. While the momentum radius stays below $P_0+1$, the differentiated energy estimate in the local-theory section of [2] and Sobolev embedding give 

$$
Y(t)\le Y(0)+C_{P_0}\int_0^t (1+Y(s))Y(s)\,ds .
$$

 The momentum radius increases by at most $C\int_0^t Y(s)\,ds$. As long as $Y\le1$, Gronwall gives $Y(t)\le Y(0)e^{2C_{P_0}T}$. For sufficiently distant centers this is smaller than both $1/2$ and $1/[2C(1+T)]$, closing both bounds through $T$ by continuity. Cone agreement gives the resulting radius $P_0+1$ at all these centers. A single bounded cylinder covers the remaining centers, where Theorem 7.1 gives a finite bound.

$\square$

For Schwartz particle data, Theorem 6.1 always gives the finite-impulse density bound. Wang’s cylindrical-symmetry theorem [7] gives global solutions for arbitrarily large such data when the fields also have the required symmetry, satisfy the constraints and belong to $H^s$ for an integer $s\ge6$. For general large nonsymmetric Schwartz particle data, controlling the field up to every finite time remains a separate question. Luk and Strain [8] give a continuation criterion under a uniform bound on the time integrals of the field along characteristics, subject to their data hypotheses. Obtaining such an impulse bound for this data class remains open in our argument.

Huang, Wu and Xiong [9, Remark 1.4] announce global classical evolution for the full three-dimensional relativistic Vlasov–Maxwell system with compatible $C_b^2$ fields and nonnegative $C^1$ particle data satisfying, for some $a>1$ and $b_1,b_2>3$,

$$
f_0(x,p)\lesssim\langle x\rangle^{-a}\langle p\rangle^{-b_1},
 \qquad |\nabla_{x,p} f_0(x,p)|\lesssim\langle p\rangle^{-b_2},
 \qquad \langle z\rangle=(1+|z|^2)^{1/2}.
$$

 These conditions include nonsymmetric Schwartz particle data. The cited paper proves a Vlasov–Poisson theorem and attributes the Maxwell result to separate work. The primary plateaus of Theorem 6.1 cannot satisfy a uniform power bound with $b_1>3$, since it would imply $\lambda_k\lesssim P_k^{3-b_1}$, contradicting $\sum_k\lambda_k=\infty$.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

[1] J. Ben-Artzi, S. Calogero and S. Pankavich, *Concentrating solutions of the relativistic Vlasov–Maxwell system*, Commun. Math. Sci. **17** (2019), no. 2, 377–392. [doi:10.4310/CMS.2019.v17.n2.a4](https://doi.org/10.4310/CMS.2019.v17.n2.a4).

[2] OpenAI, *Global classical solutions of the three-dimensional relativistic Vlasov–Maxwell system*, September 23, 2026. [Manuscript](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/preprints/Global-classical-solutions-of-the-three-dimensional-relativistic-Vlasov-Maxwell-system-September-23-2026), [scope of the Lean formalization](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/362.md) and [theorem declaration](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Analysis/VlasovMaxwell/Main.lean#L44).

[3] ProofAtlas, *Global existence of classical solutions to the relativistic Vlasov–Maxwell system*, Top 500 Open Math Problems, December 5, 2026 edition, no. 192 (originally no. 210). [Problem statement and scope note](https://www.proofatlas.ai/open-problems/#problem-global-existence-of-classical-solutions-to-the-relativistic-vlasov-maxwell-system).

[4] J. M. Shunia, *Lean formalization accompanying this paper*, revision `2e39fdc`, Lean 4.34.1 (2026). [Source of the focusing theorem](https://github.com/jshunia/autoresearch/blob/2e39fdc7fd1b280849bc20cfbc167c4ae7f500c3/rvm-focusing-tails/lean/RVMFocusingObstruction.lean#L41). The repository includes the seven Lean modules and build instructions.

[5] R. T. Glassey and W. A. Strauss, *Singularity formation in a collisionless plasma could occur only at high velocities*, Arch. Rational Mech. Anal. **92** (1986), 59–90. [doi:10.1007/BF00250732](https://doi.org/10.1007/BF00250732).

[6] J. Luk and R. M. Strain, *A new continuation criterion for the relativistic Vlasov–Maxwell system*, arXiv:1406.0165 (2014), Theorem 1.1 and footnote 1. [arXiv:1406.0165](https://arxiv.org/abs/1406.0165).

[7] X. Wang, *Large data global solution of the 3D RVM system with cylindrical symmetry II: Pointwise estimates*, Theorem 1.1 (2026). [arXiv:2607.14685](https://arxiv.org/abs/2607.14685).

[8] J. Luk and R. M. Strain, *Strichartz estimates and moment bounds for the relativistic Vlasov–Maxwell system II. Continuation criteria in the 3D case* (2014). [arXiv:1406.0169](https://arxiv.org/abs/1406.0169).

[9] F. Huang, J. Wu and H. Xiong, *Global classical solutions of the repulsive relativistic Vlasov–Poisson system*, version 2, Remark 1.4 (2026). [arXiv:2611.01004v2](https://arxiv.org/abs/2611.01004v2).
