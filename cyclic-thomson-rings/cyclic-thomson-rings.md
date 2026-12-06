# Coulomb minimizers with two cyclic orbits on the sphere

Joseph M. Shunia

Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

November 22, 2026

## Abstract

Consider $2m+2$ identical charges on the unit sphere whose configuration is preserved by a rotation of order $m\geq3$. We prove that the Coulomb energy has a unique minimizer up to rotation. It consists of the two poles and two regular $m$-gons at opposite heights $\pm h_m$, with a relative twist of $\pi/m$. Centering the two latitudes weakly decreases every cross-ring interaction and gives a strict inequality for their combined self and pole energies unless they are already centered. After optimizing the twist, the energy is strictly convex in the squared height. We show that $h_m^2\log m\to1$ and give rational bounds for the height and energy of the quarter-turn-invariant ten-charge minimizer.

**2020 Mathematics Subject Classification:** 52A40 (primary), 31C20, 41A60 (secondary).

**Keywords:** Thomson problem, discrete Coulomb energy, cyclic symmetry, antiprism.

## 1. Two latitude circles and two poles

Place a charge at each pole of a sphere and four charges on each of two latitude circles, forming a square on each circle. The squares can turn relative to one another and their latitudes can vary independently. In the familiar staggered arrangement, the longitude of each vertex of one square lies halfway between two adjacent vertex longitudes of the other. Which choice of the two latitudes minimizes the total repulsion, including the repulsion from the poles?

The ten-charge candidate goes back to Föppl [1]. Cohn [2] and Goldberg [3] described early stability calculations. For eight charges, Kryvonos, Liehr and Taylor [4] proved global Coulomb optimality of a square antiprism without the poles. The unrestricted ten-charge problem remains open. In discussing it, Stavrianos [5] proposed treating the ten-, twelve- and fourteen-charge candidates with the polygon size as a parameter. Pérez-Garrido, Dodgson and Moore [6] used symmetry-related rings and fixed polar charges in numerical studies of larger systems.

For a finite set $X$ of distinct points of the unit sphere $S^2\subset \mathbb R^3$, write its Coulomb energy as

$$
\mathcal E(X)=\sum_{\{p,q\}\subset X}\frac{1}{\lVert p-q\rVert}.
\tag{1.1}
$$

The sum is over unordered pairs and uses Euclidean chord distance. Let $\mathcal C_m$ be the class of all sets of $2m+2$ distinct points preserved by some rotation of exact order $m$. The axis is free.

**Theorem 1.1.** For each integer $m\geq3$, the minimum of $\mathcal E$ on $\mathcal C_m$ is attained by a unique configuration up to rotation. Its two axis poles are occupied. Its other points are the vertices of two regular $m$-gons at heights $\pm h_m$, with the longitudes of one shifted by $\pi/m$ from those of the other. Here $0<h_m<1$, and $h_m^2$ is the unique zero of $E_m'$ for the function in (3.1). As $m\to\infty$,

$$
h_m^2\log m\longrightarrow 1.
\tag{1.2}
$$

For a fixed rotation axis, every nonpolar orbit has $m$ points at equally spaced longitudes. The number of fixed points is congruent to $2$ modulo $m$ and is at most two. Since $m\geq3$, both poles are occupied and exactly two nonpolar orbits remain. No reflection symmetry between their latitude circles has been assumed. The next section derives that symmetry from the energy.

## 2. Centering and staggering the rings

Let $a,b\in(-\pi/2,\pi/2)$ be the angular latitudes of the two rings. The height of a point of latitude $a$ is $\sin a$.

**Lemma 2.1.** Fix the longitudes and the difference $a-b$. Replacing the two latitudes by $(a-b)/2$ and $(b-a)/2$ minimizes the energy over their allowed common shifts. The improvement is strict unless $a+b=0$.

*Proof.* The self-energy of one ring and its interactions with both poles sum to

$$
J(a)=K_m\sec a+
\frac m2\left[\csc\left(\frac\pi4-\frac a2\right)
+\csc\left(\frac\pi4+\frac a2\right)\right],
\qquad K_m=\frac m4\sum_{j=1}^{m-1}\csc\frac{\pi j}{m}.
\tag{2.1}
$$

Indeed, a ring chord subtending $2\pi j/m$ has length $2\cos a\sin(\pi j/m)$, and the polar chord lengths are $2\sin(\pi/4\mp a/2)$. The secant and both cosecants have positive second derivatives on the intervals in question. Thus $J$ is even and strictly convex, and $J(a)+J(b)=J(a)+J(-b)\geq2J((a-b)/2)$, with equality only at $a=-b$.

For a cross-ring pair with longitude difference $\phi$, put $c=\cos\phi$. Its dot product is

$$
\sin a\sin b+c\cos a\cos b
=\frac{1+c}{2}\cos(a-b)+\frac{c-1}{2}\cos(a+b).
\tag{2.2}
$$

The coefficient of $\cos(a+b)$ is nonpositive, so setting $a+b=0$ decreases or preserves the dot product. The pair energy $(2-2p\cdot q)^{-1/2}$ increases with the dot product. This proves the assertion after summing, including the constant pole-pole term. $\square$

At fixed latitudes the squared distance between two ring vertices has the form $2\cos a\cos b\,(A-\cos\phi)$, where $A=(1-\sin a\sin b)/(\cos a\cos b)\geq1$. The inequality follows from $1-\cos(a-b)\geq0$. The optimum in the next lemma is also a consequence of Nikolov and Rafailov [7, Theorem 1.2(1)]. Choosing $r=A-\sqrt{A^2-1}$ gives $2r(A-\cos\phi)=1+r^2-2r\cos\phi$, the squared distance for two planar concentric circles. We give the short resolvent argument to track strictness directly in the Coulomb case.

**Lemma 2.2.** For $A\geq1$ the function $\sum_{k=0}^{m-1}(A-\cos(\theta+2\pi k/m))^{-1/2}$ is minimized precisely when $\theta=\pi/m$ modulo $2\pi/m$. A collision gives infinite energy.

*Proof.* Let $T_m(\cos u)=\cos(mu)$. For generic $\theta$, the $m$ numbers $\cos(\theta+2\pi k/m)$ are all the roots of $T_m(B)-\cos(m\theta)$. By continuity the factorization, with multiplicities, holds for all $\theta$. Its logarithmic derivative at $B>1$ is

$$
\sum_{k=0}^{m-1}\frac{1}{B-\cos(\theta+2\pi k/m)}
=\frac{T_m'(B)}{T_m(B)-\cos(m\theta)}.
\tag{2.3}
$$

Since $T_m(\cosh u)=\cosh(mu)$, the right side is strictly increasing in $\cos(m\theta)$ for $B>1$. Take $B=A+s$ and integrate against $ds/(\pi\sqrt{s})$ over $s>0$. The elementary identity $\int_0^\infty ds/(\pi\sqrt{s}(d+s))=d^{-1/2}$ for $d>0$ gives the claimed energy. It is strictly minimized at $\cos(m\theta)=-1$. $\square$

## 3. A strictly convex height equation

After centering and staggering the rings, write $h$ for the nonnegative height of the upper ring and $t=h^2$. Define $c_k=\cos((2k+1)\pi/m)$ and $A_m=2K_m$. The exact energy is

$$
\begin{aligned}
E_m(t)={}&\frac12+\frac{A_m}{\sqrt{1-t}}
+2m\left(\frac1{\sqrt{2-2\sqrt t}}+
\frac1{\sqrt{2+2\sqrt t}}\right)\\
&+m\sum_{k=0}^{m-1}\frac1{\sqrt{2[1-c_k+(1+c_k)t]}},
\qquad 0\leq t<1.
\end{aligned}
\tag{3.1}
$$

The two rings contribute $A_m/\sqrt{1-t}$ internally. Every ring vertex interacts with both poles, and every one of the $m$ longitudinal differences between rings occurs in exactly $m$ cross-ring pairs.

**Lemma 3.1.** The function $E_m$ is strictly convex on $[0,1)$ and has a unique minimizer in $(0,1)$.

*Proof.* The within-ring term is strictly convex and tends to infinity at $1$. In the two pole terms the odd powers of $\sqrt t$ cancel in the binomial series. The resulting power series in $t$ has positive coefficients. Each cross-ring term is an inverse square root of a positive affine function of $t$, hence convex. This proves strict convexity.

It remains to exclude $t=0$, where all $2m$ nonpolar charges would occupy one regular polygon on the equator. The positive contributions to $E_m'(0)$ sum to $A_m/2+3\sqrt2\,m/4$. Since $\sin(\pi j/m)\geq\sin(\pi/m)\geq2/m$, this is at most $m^3/8+9m/8$. The two nearest angular differences in the cross-ring sum together give a negative derivative of magnitude

$$
\frac{m\cos^2(\pi/(2m))}{2\sin^3(\pi/(2m))}
>\frac{375}{4096}m^4>\frac{m^4}{12}.
\tag{3.2}
$$

Here $\cos^2(\pi/(2m))\geq3/4$ and $\sin(\pi/(2m))<8/(5m)$ since $\pi<16/5$. All other cross-ring derivatives are nonpositive. Finally $m^2(2m-3)\geq27$ gives $m^4/12\geq m^3/8+9m/8$ even when $m=3$. Thus $E_m'(0)<0$, as required. $\square$

Lemmas 2.1–3.1 prove the finite-$m$ assertions of Theorem 1.1. A rotation chooses the axis and the longitude of an upper-ring vertex. The lower longitudes are then determined, and choosing a different upper vertex gives the same set.

For ten charges, let $H(h)=E_4(h^2)$. Direct rational bounds are

$$
0.4226874240<h_4<0.4226874241,\qquad
32.71694945<E_4(h_4^2)<32.71694947.
\tag{3.3}
$$

For reproducibility set $c=1/\sqrt{2}$ and $D_u=2(1-u+(1+u)h^2)$. Then

$$
\begin{aligned}
H'(h)={}&(2+4\sqrt{2})h(1-h^2)^{-3/2}\\
&+8\big[(2-2h)^{-3/2}-(2+2h)^{-3/2}\big]
-16h\sum_{u\in\{c,-c\}}(1+u)D_u^{-3/2}.
\end{aligned}
$$

At the lower and upper height endpoints, respectively, $10^9 H'(h)$ lies in $(-2.03,-2.01)$ and $(2.57,2.58)$. These bounds follow by ordinary rational interval operations. For each positive rational $q$, enclose $\sqrt q$ between $n/10^{30}$ and $(n+1)/10^{30}$, where $n=\lfloor\sqrt{\lfloor10^{60}q\rfloor}\rfloor$. Strict convexity in $h^2$ locates the root. Using that height interval in (3.1) with $A_4=2+4\sqrt{2}$ and each of $\pm c$ counted twice gives the energy interval. To obtain the unrestricted ten-point minimum value it would suffice to prove that one minimizer has a quarter-turn axis. To obtain unrestricted uniqueness one would need that conclusion for every minimizer.

## 4. The limiting height

The two terms driving the large-$m$ height have different origins. The within-ring energy depends on the harmonic sum of nearby chord reciprocals. The cross-ring force concentrates near longitude differences of zero.

*Proof of (1.2).* Subtract $1/x$ from $\csc x$ on $(0,\pi/2]$. The difference extends continuously at zero, so its sum over half the mesh $\pi j/m$ is $O(m)$. Reflecting about $\pi/2$ and summing the harmonic series gives

$$
A_m=\frac{m^2}{\pi}\log m+O(m^2).
\tag{4.1}
$$

Fix $a>0$ and take $t=a/\log m$, for all sufficiently large $m$. The within-ring derivative divided by $m^2\log m$ tends to $1/(2\pi)$ by (4.1). The pole terms have derivative $O(m)$ here, since their convergent power series divided by $m$ is independent of $m$ and has bounded derivative near $t=0$.

Write $x_k=(k+1/2)\pi/m$. The derivative of the cross-ring sum is

$$
-\frac m4\sum_{k=0}^{m-1} f_t(x_k),\qquad
f_t(x)=\frac{\cos^2x}{(\sin^2x+t\cos^2x)^{3/2}}.
\tag{4.2}
$$

For $0<t<1$, $f_t$ decreases from $t^{-3/2}$ to zero on $[0,\pi/2]$ and is symmetric about $\pi/2$. Its total variation is $2t^{-3/2}$. Bounding the error on each mesh cell by its length times the variation of $f_t$ on that cell gives

$$
\left|\frac{\pi}{m}\sum_{k=0}^{m-1}f_t(x_k)-\int_0^\pi f_t(x)\,dx\right|
\leq\frac{2\pi}{m}t^{-3/2}.
\tag{4.3}
$$

On the first half of the integral substitute $\tan x=\sqrt{t}\,v$. By symmetry,

$$
\frac t2\int_0^\pi f_t(x)\,dx
=\int_0^\infty\frac{dv}{\sqrt{1+tv^2}\,(1+v^2)^{3/2}}
\ \longrightarrow\ 1 \qquad (t\downarrow0).
\tag{4.4}
$$

The pointwise limit $(1+v^2)^{-3/2}$ dominates the integrand and has integral one. The error in (4.3) is $o(1/t)$ for the chosen $t$, since $m\sqrt t\to\infty$. From (4.2)–(4.4) the cross-ring derivative divided by $m^2\log m$ tends to $-1/(2\pi a)$. Combining the derivatives yields

$$
\lim_{m\to\infty}\frac{E_m'(a/\log m)}{m^2\log m}
=\frac{1-1/a}{2\pi}.
\tag{4.5}
$$

Take $0<a<1<b$. The derivatives at $a/\log m$ and $b/\log m$ eventually have opposite signs. Strict convexity puts $h_m^2$ between the two test points. Letting $a$ and $b$ approach one proves the limit. $\square$

## 5. Two exact heights

The height equation also recognizes two familiar polyhedra. They give exact checks on either side of the ten-charge example.

**Corollary 5.1.** For $m=3$ the cyclic minimizer is the cube and $h_3=1/3$. For $m=5$ it is the regular icosahedron and $h_5=1/\sqrt{5}$.

*Proof.* For the cube, choose the unit vertices $(\pm1,\pm1,\pm1)/\sqrt3$ and take $(1,1,1)/\sqrt3$ as the north pole. The six nonpolar vertices have heights $\pm1/3$ and form two equilateral triangles. For the icosahedron, take the cyclic coordinate permutations of $(0,\pm1,\pm\tau)$ divided by $\sqrt{1+\tau^2}$, where $\tau=(1+\sqrt5)/2$. About a vertex axis the ten nonpolar vertices have heights $\pm\tau/(1+\tau^2)=\pm1/\sqrt5$ and form two regular pentagons. In either case the lower polygon is the antipodal image of the upper one. For odd $m$ the resulting shift of $\pi$ equals $\pi/m$ modulo $2\pi/m$.

Both configurations are critical points of the Coulomb energy on the sphere. Indeed, the tangential gradient at each vertex is fixed by the nontrivial rotation about that vertex axis which preserves the polyhedron. Only the zero vector in the tangent plane is fixed. In particular the height derivative vanishes at the displayed height. Lemma 3.1 then identifies the unique minimizer in the respective cyclic class. $\square$

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

[1] L. Föppl, *Stabile Anordnungen von Elektronen im Atom*, J. Reine Angew. Math. **141** (1912), 251–302. [doi:10.1515/crll.1912.141.251](https://doi.org/10.1515/crll.1912.141.251).

[2] H. Cohn, *Stability configurations of electrons on a sphere*, Math. Tables Aids Comput. **10** (1956), 117–120. [doi:10.2307/2002481](https://doi.org/10.2307/2002481).

[3] M. Goldberg, *Stability configurations of electrons on a sphere*, Math. Comp. **23** (1969), 785–786. [doi:10.2307/2004964](https://doi.org/10.2307/2004964).

[4] L. Kryvonos, L. Liehr and M. A. Taylor, *Energy minimization for eight points on the sphere* (2026). [arXiv:2609.22077v1](https://arxiv.org/abs/2609.22077v1).

[5] J. Stavrianos, *Thomson, one $N$ at a time*, Vals AI, October 27, 2026, Section 6. [Electronic edition](https://www.vals.ai/blogs/thomson-exposition).

[6] A. Pérez-Garrido, M. J. W. Dodgson and M. A. Moore, *Influence of dislocations in Thomson's problem*, Phys. Rev. B **56** (1997), 3640–3643. [doi:10.1103/PhysRevB.56.3640](https://doi.org/10.1103/PhysRevB.56.3640).

[7] N. Nikolov and R. Rafailov, *On the sum of powered distances to certain sets of points on the circle*, Pacific J. Math. **253** (2011), 157–168. [doi:10.2140/pjm.2011.253.157](https://doi.org/10.2140/pjm.2011.253.157).
