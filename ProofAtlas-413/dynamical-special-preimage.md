# A number-field counterexample to the Ghioca–Tucker formulation of dynamical Manin–Mumford

Joseph M. Shunia  
Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).  
December 11, 2026

## Abstract

We give a counterexample over $\mathbb Q(i,\sqrt[3]{2})$ to Ghioca and Tucker's formulation of dynamical Manin–Mumford. Henriksson's earlier preprint proposes an example on $\mathbb P^3_{\mathbb C}$ using algebraically independent coefficients. We construct a polarized endomorphism $f$ of a $\mathbb P^1$-bundle over an abelian surface and a dynamically special elliptic curve $C$. All 125 geometric components of $f^{-1}(C)$ map isomorphically onto $C$ and have Zariski-dense preperiodic points. By comparing multipliers on periodic fibers we show that exactly 25 are dynamically special.

**2020 Mathematics Subject Classification:** 37P55 (primary), 37P35, 14K22 (secondary).

**Keywords:** dynamical Manin–Mumford conjecture, preperiodic points, polarized endomorphisms, complex multiplication.

## 1. Introduction

Let $D$ be the diagonal in the square $A$ of $E=\mathbb C/\mathbb Z[i]$. The map $F(P,Q)=((2+i)P,(2-i)Q)$ sends the finite group $A[N]$ of points killed by $N$ into itself. Every torsion point of $D$ thus has finite orbit. The curve $D$ has infinite orbit. Indeed, the tangent line to $F^j(D)$ at the origin has slope $((2-i)/(2+i))^j=((3-4i)/5)^j$. These slopes are distinct, since the only roots of unity in $\mathbb Q(i)$ are $\pm1,\pm i$. In this instance of the construction of Ghioca, Tucker and Zhang [1, Theorem 1.2], doubling both coordinates fixes $D$ and commutes with $F$.

Call a point or subvariety with finite forward orbit *preperiodic*. An endomorphism $h$ is *polarized* if $h^*J\simeq J^{\otimes d}$ for an ample line bundle $J$ and an integer $d>1$. For a polarized endomorphism $f$ of a smooth projective variety $X$ in characteristic zero, Ghioca and Tucker [2, Definition 1.1] call $Z\subset X$ *dynamically special* if there are an integer $n\geq1$, a subvariety $Z\subseteq Y\subseteq X$ and a polarized endomorphism $g$ of $X$ such that

$$
f^n(Y)=Y=g(Y),\qquad f^n g=g f^n\ \text{on }Y,\qquad g^j(Z)=g^k(Z)\ \text{for some }1\leq j<k . \tag{1.1}
$$

They conjectured that $Z$ is dynamically special whenever it contains a Zariski-dense set of $f$-preperiodic geometric points [2, Conjecture 1.2]. This is the question originally ranked 413 in ProofAtlas [3].

**Theorem 1.1.** Over $K=\mathbb Q(i,\sqrt[3]{2})$ there exist a smooth projective threefold $X$, a polarized endomorphism $f$ of $X$ and an elliptic curve $Z\subset X$ with Zariski-dense preperiodic points and exactly one periodic point. The curve $Z$ is not dynamically special, even over $\mathbb C$. The map $f$ takes $Z$ isomorphically onto a dynamically special curve $C$ with Zariski-dense periodic points.

Henriksson [4, Theorem 1] proposed a counterexample on $\mathbb P^3_{\mathbb C}$. His degree-five map preserves a quadric. He uses 80 algebraically independent coefficients to distinguish periodic orbits on the quadric by their normal multipliers [4, §§3–5]. Over a number field those multipliers would all be algebraic.

Both constructions exploit a difference between points and curves. A point is preperiodic if and only if its image is preperiodic. For a curve, passage to its image can change the locus on which the maps in (1.1) must commute. In both arguments a preimage curve forces $Y=X$, and a comparison of derivatives rules out every polarized $g$ that could satisfy (1.1).

Ghioca and Tucker proved their conjecture for abelian varieties and powers of the projective line over number fields [2, §2]. For an isogeny, Raynaud's theorem [5] gives a torsion translate $P+B$ of an abelian subvariety. Doubling commutes with the isogeny and the translates $2^jP+B$ form a finite set.

On the zero section of our $\mathbb P^1$-bundle over $A$, the map $f$ acts as $F$. Doubling extends to the threefold and witnesses specialness of $C$, the copy of $F(D)$ on that section. We lift $D$ along a different section to obtain $Z$. Its later images fill the zero section densely.

It suffices to distinguish the fiber over the origin from all other periodic fibers. Since $\sqrt[3]{2}$ lies outside the torsion field of $E$ over $\mathbb Q(i)$, we can choose a section whose only torsion zero is the origin. Comparing return multipliers and using polarization, we show that $g$ induces a map $G$ on $A$ with $G^4=F^{4a}$ for some $a\geq1$. The opening slope calculation then rules out a finite orbit for $Z$.

We allow $g$ its own polarization. Since $Y=X$, the proof also works if $g$ need only be defined on $Y$, as in the projective-space formulation of DeMarco and Mavraki [6, §§1, 3.1].

## 2. An elliptic curve above the diagonal

Write $O=\mathbb Z[i]$, $\alpha=2+i$ and $\beta=2-i$. Use the plane cubic

$$
E:\ V^2W=U^3-UW^2,\qquad 0=[0:1:0]
$$

over $K_0=\mathbb Q(i)$. On the affine chart $W=1$ the automorphism $(u,v)\mapsto(-u,iv)$ acts by $i$ on the invariant differential. By complex uniformization [7, Ch. VI, §5], the period lattice is stable under $i$. It is a rank-one module over the principal ideal domain $O$, hence homothetic to $O$. On the two factors $F$ acts by the nonassociate Gaussian primes $\alpha,\beta$ of norm five.

Put $L_0=\mathcal O_E(1)=\mathcal O_E(3[0])$ and $L=L_0\boxtimes L_0$ on $A$. Write $\tau$ for the real cube root of $2$. To lift the diagonal we use the section of $L$ over $K$ given by

$$
b(P,Q)=V_PW_Q+W_PV_Q-\tau W_PW_Q . \tag{2.1}
$$

**Lemma 2.1.** The origin is the only torsion point of $A$ at which $b$ vanishes.

*Proof.* The torsion points of $E$ are defined over the maximal abelian extension $B$ of $K_0$ in $\mathbb C$. Indeed, $E[N]\simeq O/NO$ as an $O$-module by uniformization. The Galois action over $K_0$ commutes with $[i]$, so its image lies in the abelian group $(O/NO)^\times$.

We claim that $\tau\notin B$. The extension $K_0(\tau)/K_0$ has degree three since $T^3-2$ is irreducible over $\mathbb Q$ and has no root in the quadratic field $K_0$. If it were normal it would contain a primitive cube root of unity, which has degree two over $K_0$. Thus $K_0(\tau)/K_0$ is not normal, whereas every finite subextension of $B/K_0$ is normal.

For affine torsion points $P,Q$ the sum $v(P)+v(Q)$ lies in $B$ and therefore differs from $\tau$. If just one point is $0$, only one term of (2.1) survives and it is nonzero. At $(0,0)$ all three terms vanish. □

Consider the smooth projective threefold $\pi:X=\mathbb P_{\mathrm{lines}}(\mathcal O_A\oplus L)\to A$. Write $[s:t]$ for the line through $(s,t)$ with $t\in L_x$ over $x$. The chart $s=1$ is the total space of $L$. Write $\sigma(x)=(x,[1:0])$ for the zero section and $S=\sigma(A)$ for its image. Our curves are

$$
Z=\{(x,[1:b(x)]):x\in D\},\qquad C=\sigma(F(D)). \tag{2.2}
$$

To send $Z$ onto $C$ while preserving $S$, we use a fiber polynomial with roots $b(x)$ and $0$.

The kernels of $\alpha$ and $\beta$ each have order five by the lattice index. In each kernel the points sum to zero by pairing opposites, and the four points of $E[2]$ also sum to zero. Applying the divisor criterion [7, Corollary III.3.5] to the pullbacks of $[0]$ gives isomorphisms

$$
\theta:L^{\otimes5}\longrightarrow F^*L,\qquad \eta:L^{\otimes4}\longrightarrow [2]^*L .
$$

Both exist over $K_0$. Each bundle of homomorphisms is geometrically trivial, so by base change for global sections it has a nonzero section over $K_0$, necessarily an isomorphism.

For a positive rational number $c$ define two endomorphisms of $X$ by

$$
\begin{aligned} f(x,[s:t])&=\bigl(Fx,[s^5:c\,\theta_x(t^5-b(x)^4s^4t)]\bigr),\\ h(x,[s:t])&=\bigl([2]x,[s^4:\eta_x(t^4)]\bigr). \end{aligned} \tag{2.3}
$$

Powers of vectors in a line denote tensor powers. We will choose $c$ in Section 3.

**Lemma 2.2.** The maps $f$ and $h$ are polarized with exponents five and four, respectively. The restriction $f|_Z$ is an isomorphism onto $C$, and $C$ is dynamically special for $f$.

*Proof.* In each row of (2.3) the two homogeneous coordinates have no common zero, so both rules define morphisms. For $f$ the homogeneous rule gives a nowhere-zero map from the fifth tensor power of the tautological line to the target tautological line. Dualizing gives $f^*\mathcal O_X(1)\simeq\mathcal O_X(5)$, and likewise $h^*\mathcal O_X(1)\simeq\mathcal O_X(4)$.

The line bundle $H=\mathcal O_X(1)\otimes\pi^*L^{\otimes2}$ is ample. Indeed $L$ is very ample by the Segre embedding. The bundle $(\mathcal O_A\oplus L)^\vee\otimes L=L\oplus\mathcal O_A$ is globally generated. Its evaluation map embeds $X$ over $A$ in $A\times\mathbb P^m$ for some $m$, with $\mathcal O_X(1)\otimes\pi^*L$ the restriction of the hyperplane bundle from the second factor. Tensoring with $\pi^*L$ exhibits $H$ as the restriction of an ample exterior product. The isomorphisms $\theta,\eta$ now give $f^*H\simeq H^{\otimes5}$ and $h^*H\simeq H^{\otimes4}$.

Substituting $t=b(x)$ on the chart $s=1$ gives $f(x,[1:b(x)])=\sigma(Fx)$. To recover $P$ from its image $(\alpha P,\beta P)$, use the map

$$
(R,T)\longmapsto(1-i)R-T,\qquad (1-i)\alpha-\beta=1 .
$$

This proves that $f|_Z$ is an isomorphism. On $S$ the maps $f$ and $h$ act as $F$ and doubling. They commute there, and $h$ preserves $C$. Thus we may take $Y=S$, $g=h$ and $n=1$. □

The isomorphism allows us to see the difference between periodic and preperiodic points directly. If $5\nmid N$, then $F$ permutes $A[N]$ because $\alpha\beta=5$. As $N$ varies, the sets $\sigma(F(D[N]))$ give infinitely many periodic points on $C$, hence a Zariski-dense set. Their inverse images on $Z$ are preperiodic.

A periodic point on $Z$ must already lie on $S$, since its first image lies there and $S$ is invariant. Its base point $x$ is torsion. Indeed $F^M-I$ is an isogeny for every $M\geq1$, as neither $\alpha^M$ nor $\beta^M$ equals one. On $Z\cap S$ we have $b(x)=0$. Lemma 2.1 gives $x=0$, leaving only the fixed point $\sigma(0)$.

## 3. Return maps on the fibers

Suppose $Y$ contains $Z$ and $f^n(Y)=Y$. It contains every curve $f^{kn}(Z)=\sigma(F^{kn}(D))$ for $k\geq1$. Their slopes are distinct. Since a proper closed subset of the surface $S$ contains only finitely many irreducible curves, $S\subseteq Y$. An irreducible $Y$ must equal $X$, as $Z$ has points outside $S$. The same conclusion holds for reducible $Y$. Properness and surjectivity on $Y$ imply that $f^n$ permutes its components. Apply the irreducible case to a component containing $Z$ and an iterate returning it to itself.

We are therefore free to test commutation on any fiber $X_x=\pi^{-1}(x)$. Whenever $F^M x=x$, write $R_{x,M}=f^M|_{X_x}$. The multiplier of a fixed point of a return map is its derivative in any local coordinate centered at that point.

**Lemma 3.1.** For all sufficiently small rational $c>0$ and all $M\geq1$, the multiplier $\mu$ of $R_{x,M}$ at $\sigma(x)$ satisfies $0<|\mu|<1$ whenever $x\ne0$ and $F^M x=x$. The only fixed-point multipliers of $R_{0,M}$ are $0$ and $5^M$.

*Proof.* Fix a continuous Hermitian metric on $L$. At $\sigma(x)$ the fiber derivative of $f$ is

$$
B_x:L_x\longrightarrow L_{Fx},\qquad w\longmapsto -c\,\theta_x\bigl(b(x)^4w\bigr).
$$

By compactness of $A(\mathbb C)$ a single positive rational $c$ makes $\|B_x\|<1$ everywhere. On a nonzero periodic orbit all the base points are nonzero torsion points. By Lemma 2.1 every factor in the return derivative is nonzero. Since the maps are between lines,

$$
0<|\mu|=\prod_{r=0}^{M-1}\|B_{F^r x}\|<1 .
$$

On $X_0$ we have $b(0)=0$, so $f$ is conjugate by a scaling to $t\mapsto t^5$. Its $M$th iterate in this coordinate is $t\mapsto t^m$, where $m=5^M$. The multiplier at $0$ and at infinity is zero, using $1/t$ at infinity. Every other fixed point satisfies $t^{m-1}=1$ and has multiplier $m$. □

Fix such a $c$. To see why the lift of doubling fails for $Z$, take $T=((1+i)/2,0)\bmod O^2$. We have $F(T)=T$ since $(\alpha-1)(1+i)/2=i$, while $[2]T=0$. A commuting lift would have to send the attracting fixed point on $X_T$ to a fixed point on $X_0$. The following calculation rules this out even for a ramified lift.

**Lemma 3.2.** Suppose $g:X_{\mathbb C}\to X_{\mathbb C}$ commutes with $f^n$ for some $n\geq1$ and maps fibers nonconstantly to fibers, inducing $G$ on $A$. Then $G$ sends no nonzero $F$-periodic point to $0$.

*Proof.* Suppose $Gx=0$ for such a point. Take a common positive multiple $M$ of $n$ and the period of $x$. The restriction $g_x:X_x\to X_0$ satisfies

$$
g_x\circ R_{x,M}=R_{0,M}\circ g_x . \tag{3.1}
$$

In particular $p=g_x(\sigma(x))$ is fixed by $R_{0,M}$. Let $\mu,\nu$ be the multipliers at $\sigma(x),p$, respectively. In local coordinates at these points write $g_x(z)=a z^e+O(z^{e+1})$ with $a\ne0$ and $e\geq1$. Comparing coefficients of $z^e$ in (3.1) gives

$$
a\mu^e=\nu a,\qquad\text{hence}\qquad 0<|\nu|=|\mu|^e<1 .
$$

This contradicts Lemma 3.1, including when $p$ is infinity. □

## 4. Commuting maps on the abelian surface

Lemma 3.2 constrains the kernel of the induced map on $A$. Polarization then forces the exponents on the two elliptic factors to agree.

**Proposition 4.1.** Let $g$ be a polarized endomorphism of $X_{\mathbb C}$ commuting with $f^n$ for some $n\geq1$. Then $\pi g=G\pi$, where

$$
G(P,Q)=(\varepsilon\alpha^a P,\delta\beta^a Q),\qquad \varepsilon,\delta\in\{1,-1,i,-i\},\qquad a\in\mathbb Z_{\geq1} . \tag{4.1}
$$

In particular $G^4=F^{4a}$, and the polarization exponent of $g$ is $5^a$.

*Proof.* Let $g^*J\simeq J^{\otimes d}$ with $J$ ample. A positive-dimensional fiber of $g$ would contain a curve of degree zero for $g^*J$. Thus $g$ is proper with finite fibers, hence finite and surjective by dimension. Every morphism from $\mathbb P^1$ to $A$ is constant, since it lifts to a holomorphic map to $\mathbb C^2$ and both coordinates are constant on the sphere. Thus $G(x)=\pi g(\sigma(x))$ is a surjective morphism with $\pi g=G\pi$.

Lift $G$ to the universal cover $\mathbb C^2$. Translation of the argument by a period changes the lift by a constant period. Its derivative descends to the compact torus and is constant. Hence $G(x)=Ux+q$ with $U$ a nonsingular matrix carrying $O^2$ into $O^2$. The relation $GF^n=F^nG$ forces $U$ to commute with $\operatorname{diag}(\alpha^n,\beta^n)$. The eigenvalues are distinct, so $U=\operatorname{diag}(u,v)$ for nonzero $u,v\in O$.

The degree $r$ of $J$ on a fiber is constant and positive. Restricting the polarization to $X_x$ gives $r\deg g_x=dr$. Taking the top self-intersection on $X$ gives $(\deg g)J^3=d^3J^3$. Counting preimages of a general point first on the base and then on each fiber yields $d^3=\deg g=d\deg G$.

The finite nonempty set $G^{-1}(0)$ is carried into itself by $F^n$. Each orbit in this set eventually reaches a cycle. By Lemma 3.2 the only possible cycle is $\{0\}$. In particular $G(0)=0$, so $q=0$. Since $F$ fixes $0$, every sufficiently large multiple $M$ of $n$ satisfies

$$
\ker G\subseteq\ker F^M . \tag{4.2}
$$

Apply (4.2) to $(1/u,0)$ and $(0,1/v)$ modulo $O^2$. It gives $u\mid\alpha^M$ and $v\mid\beta^M$ in $O$. Since $\alpha$ and $\beta$ have prime norm five, $u=\varepsilon\alpha^{a_1}$ and $v=\delta\beta^{a_2}$ for units $\varepsilon,\delta$ and nonnegative integers $a_1,a_2$.

To compare the two exponents, choose $\ell$ large enough that $J^{\otimes\ell}\otimes\pi^*L^{-1}$ is globally generated [8, part (7)]. Its pullback by $g^k$ has nonnegative degree on the curve $E_1=\sigma(E\times\{0\})$. As $L$ has degree three on the first factor,

$$
3\cdot5^{a_1 k}=\deg\bigl((\pi g^k)^*L|_{E_1}\bigr) \leq \ell d^k\deg(J|_{E_1}) .
$$

Taking $k$th roots and passing to the limit gives $5^{a_1}\leq d$. The second factor gives $5^{a_2}\leq d$. Since $5^{a_1+a_2}=\deg G=d^2$, both bounds are equalities. Thus $a_1=a_2=a$ with $a\geq1$, as $d>1$. Raising $G$ to the fourth power removes the two units. □

*Proof of Theorem 1.1.* The construction in Section 2 gives both curves over $K$, together with the isomorphism and the assertions about their points. It remains to exclude specialness of $Z$. If (1.1) held, the argument of Section 3 would force $Y=X$. The finite $g$-orbit of $Z$ would project to a finite $G$-orbit of $D$. But Proposition 4.1 gives

$$
G^{4k}(D)=F^{4ak}(D)\qquad(k\geq0),
$$

and these curves have pairwise distinct tangent lines at the origin. □

## 5. The full inverse image

**Proposition 5.1.** Each of the 125 geometric components of $f^{-1}(C)$ maps isomorphically onto $C$ and has dense preperiodic points. Exactly 25 are dynamically special and have dense periodic points. Of the others, four have the same unique periodic point and 96 have none.

*Proof.* Since $\ker F$ has order 25 and meets $D$ trivially, the inverse image of $F(D)$ under $F$ is the disjoint union of the 25 translates $D_T=D+T$ for $T\in\ker F$. Each maps isomorphically onto $F(D)$. Over $D_T$ the equation for $f^{-1}(C)$ in the chart $s=1$ factors as

$$
t(t^4-b(x)^4)=t\prod_{\zeta\in\{1,-1,i,-i\}}(t-\zeta b(x))=0 .
$$

There are no points at infinity. By Lemma 2.1, $b$ is nonzero at every nonzero torsion point of $D_T$, so the five graphs are distinct. Each maps isomorphically onto $C$ and inherits dense preperiodic points.

On $S$ the map $h$ commutes with $f$ and permutes the curves $\sigma(D_T)$ by $T\mapsto 2T$. These 25 curves are therefore special. Write $T=(T_1,T_2)$. The point $P=(-T_2,-T_1)$ lies on $D_T$ since $P-T$ is diagonal. As $\alpha T_1=\beta T_2=0$, $\alpha+\beta=4$ and $5T=0$, we have $FP=4P=-P$. Adding diagonal torsion points of order prime to five gives infinitely many periodic points on $D_T$.

Each remaining graph meets $X\setminus S$ and maps onto $C$, forcing $Y=X$ as in Section 3. By Proposition 4.1, specialness would give $D_T$ a finite $F^{4a}$-orbit, impossible since $F(D_T)=F(D)$. A periodic point must lie on $S$ over a torsion zero of $b$, hence must be $\sigma(0)$. Of these 100 graphs, exactly the four over $D$ contain it. □

Ghioca and Tucker [2, Conjecture 3.2] ask whether dense preperiodic points imply dense periodic points on some forward image. For each of these 100 curves, one iterate is necessary and sufficient.

## AI Assistance Disclosure

OpenAI's GPT-6.3 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. D. Ghioca, T. J. Tucker and S. Zhang, *Towards a dynamical Manin–Mumford conjecture*, Int. Math. Res. Not. IMRN **2011** (2011), no. 22, 5109–5122. [doi:10.1093/imrn/rnq283](https://doi.org/10.1093/imrn/rnq283).

2. D. Ghioca and T. J. Tucker, *A reformulation of the dynamical Manin–Mumford conjecture*, Bull. Aust. Math. Soc. **103** (2021), no. 1, 154–161. [doi:10.1017/S0004972720000477](https://doi.org/10.1017/S0004972720000477).

3. ProofAtlas, *Dynamical Manin–Mumford Conjecture: Special-Subvariety Formulation*, Top 500 Open Math Problems, original rank 413, rank 372 in the December 5, 2026 edition. [Problem statement](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.dynamical-manin-mumford-special-subvarieties).

4. A. Henriksson, *A counterexample to the special-subvariety form of dynamical Manin–Mumford*, Zenodo preprint, version 1, December 8, 2026. [doi:10.5281/zenodo.24961306](https://doi.org/10.5281/zenodo.24961306).

5. M. Raynaud, *Sous-variétés d'une variété abélienne et points de torsion*, in *Arithmetic and Geometry*, Vol. I, Progress in Mathematics **35**, Birkhäuser, Boston, 1983, 327–352. [doi:10.1007/978-1-4757-9284-3_14](https://doi.org/10.1007/978-1-4757-9284-3_14).

6. L. DeMarco and N. M. Mavraki, *The geometry of preperiodic points in families of maps on $\mathbb P^N$*, preprint, version 2 (2026). [arXiv:2407.10894v2](https://arxiv.org/abs/2407.10894v2).

7. J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Graduate Texts in Mathematics **106**, Springer, Dordrecht, 2009. [doi:10.1007/978-0-387-09494-6](https://doi.org/10.1007/978-0-387-09494-6).

8. The Stacks Project Authors, *The Stacks Project*, Ample invertible sheaves, [Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3).
