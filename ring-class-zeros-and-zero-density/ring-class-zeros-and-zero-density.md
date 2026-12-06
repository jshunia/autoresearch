# Critical-line zeros and zero density in ring class fields

**Joseph M. Shunia**
Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com).  
November 22, 2026.

## Abstract

Fix an imaginary quadratic field $K$ and an odd prime $p$. For its ring class field $K_f$ of conductor $f=p^k$, the number of zeros of $\zeta_{K_f}$ with $\Re s\ge\sigma>1/2$ and $|\Im s|\le T$, counted with multiplicity and divided by $[K_f:K]$, is $O(f^{-(2\sigma-1)^2/(2\sigma)+\varepsilon})$ for fixed $\sigma<1$ and $T$. We prove the same saving after prescribing any nontrivial character on the last ring class layer. A short ideal Möbius sum detects the zeros, and the imaginary parts of generators give exact orthogonality for its short products. On the critical line, every interval of length $(\pi+\varepsilon)/\log\Delta$ starting at bounded positive heights away from zero contains odd-multiplicity zeros from distinct dihedral $L$-functions in each prescribed family, in number at least a positive power of the conductor, where $2\Delta=f\sqrt{|D_K|}$. For intervals starting at zero, the corresponding constant is the first positive root of $\tan z=z$. The normalized zero measures of the fields converge unconditionally to length measure on the critical line.

**2020 Mathematics Subject Classification:** 11M26 (primary), 11M41, 11R29, 11F27 (secondary).

**Keywords:** ring class fields, Dedekind zeta functions, zero density, critical-line zeros.

## 1. Zeros in a ring class tower

The Dedekind zeta function of a ring class field is a product of Hecke $L$-functions. A zero shared by several factors contributes the sum of their multiplicities. We bound that sum at bounded height on each side of the critical line. At the line itself, we find short intervals containing zeros from many different factors.

A sign change of the real Hardy function forces a zero of odd multiplicity between the two heights. A negative average of products at the endpoints detects such a sign change in a family. For ring class characters the average can still be computed after fixing the character on the last local quotient. At $p=3$, for example, each class of the smaller order has three lifts. In the main term one lift can contribute a horizontal vector $v$, while the other two contribute $3v$. The two nontrivial characters of the quotient annihilate the common contribution and retain precisely their difference.

Duke, Friedlander and Iwaniec evaluated the mean square at a single height for ideal class characters of maximal imaginary quadratic orders [1, Theorems 2 and 3]. Fouvry and Iwaniec studied the density of low-lying zeros in the fundamental-discriminant family under GRH [2]. Yang develops toric Eisenstein moment identities for everywhere unramified characters over number fields [3]. Here the field is fixed, the order varies through powers of one prime, and the signed moment uses two distinct heights. The conclusion concerns zeros on the line and is unconditional.

Thorner and Zaman give a zero-density estimate uniform over general congruence class groups [4, Theorem 1.1]. For fixed $K,T$ and maximum conductor norm $f^2$, the exponent $81(1-\sigma)$ in that bound is strongest near one. Duke, Friedlander and Iwaniec group rational multiples of primitive ideals in their large sieve for maximal orders [1, Theorem A1]. Mishou uses that sieve to approximate class group $L$-functions on compact sets as the fundamental discriminant varies [5, Lemma 3 and Theorem 3]. We use the conductor to separate short primitive ideals in a single prescribed packet, and an ideal Möbius sum to bound the number of zeros throughout each fixed strip to the right of one half.

Let $K$ have fundamental discriminant $D<0$, let $p$ be an odd prime, and put

$$
 f=p^k,\quad g=f/p,\quad \Delta=f\sqrt{|D|}/2,\quad L=\log\Delta,\quad
 G_m=\operatorname{Pic}(\mathbb Z+m\mathcal O_K).
$$

We take $k\ge2$ and let $k\to\infty$. Write $H=\ker(G_f\to G_g)$.
For a nontrivial character $\lambda$ of $H$, let
$\mathcal X_\lambda=\{\chi\in\widehat G_f:\chi|_H=\lambda\}$.
All its members are primitive. In particular, their class theta series give precisely the Hecke $L$-functions of the characters, including their factors at the conductor [6, Theorems 1 and 3]. We use the real normalization

$$
Z_\chi(t)=(\Delta/\pi)^{it}
  \frac{\Gamma(1/2+it)}{|\Gamma(1/2+it)|}\,L_K(1/2+it,\chi).\tag{1.1}
$$

For the centered completion $\mathcal Z_\chi(t)=\Delta^{it}\pi^{-1/2-it}\Gamma(1/2+it)L_K(1/2+it,\chi)$, this gives $Z_\chi(t)=\sqrt\pi\,\mathcal Z_\chi(t)/|\Gamma(1/2+it)|$. The multiplier is positive and equals one at zero.
Write $M_\lambda(t,u)=|\mathcal X_\lambda|^{-1}\sum_{\chi\in\mathcal X_\lambda}Z_\chi(t)Z_\chi(u)$.
With $\chi_D$ the Kronecker character and $f_{\mathfrak p}$ the residue degree above $p$, set

$$
R=\frac{L(1,\chi_D)\prod_{\mathfrak p\mid p}(1-p^{-f_{\mathfrak p}})}
          {\zeta(2)(1-p^{-2})},\qquad
 \Phi_p(t)=(1-p^{-1-2it})\pi^{-it}
    \frac{\Gamma(1/2+it)}{|\Gamma(1/2+it)|}\,\zeta(1+2it).\tag{1.2}
$$

**Theorem 1.1.**
For fixed real $z$, uniformly in nontrivial $\lambda$,

$$
\begin{aligned}
M_\lambda(0,z/L)&=R(1-p^{-1})^2 L^3
          \frac{\sin z-z\cos z}{z^3}+O_{K,p,z}(L^2), \qquad\text{(1.3)}\\
 M_\lambda(t,t+z/L)&=2R|\Phi_p(t)|^2 L\,\frac{\sin z}{z}
           +O_{K,p,I,z}(1),\qquad t\in I, \qquad\text{(1.4)}
\end{aligned}
$$

for every compact $I\subset(0,\infty)$. The quotients at $z=0$ are $1/3$ and $1$. The prime $p$ may split, be inert, or ramify in $K$.

**Corollary 1.2.**
Let $z_0$ be the unique solution of $\tan z=z$ in $(\pi,3\pi/2)$. Fix $z\in(\pi,2\pi)$ and a compact $I\subset(0,\infty)$. For every sufficiently large $k$, every nontrivial $\lambda$, and every $t\in I$, the number of distinct primitive dihedral $L$-functions in $\mathcal X_\lambda$ with an odd-multiplicity critical-line zero in $(t,t+z/L)$ is $\gg_{K,p,I,z,\varepsilon}\Delta^{4\delta-\varepsilon}$ for every $\varepsilon>0$. Here $\delta=(1-2\vartheta)/16>0$, with $\vartheta<1/2$ an admissible Ramanujan exponent in Wu's subconvex estimate [7, Theorem 1.1]. For fixed $z\in(z_0,3\pi/2]$ the same count holds in $(0,z/L)$, with nonzero central value for every function counted.

Consequently $\pi+\varepsilon$ and $z_0+\varepsilon$ may be used for the respective interval constants for any $\varepsilon>0$, by taking a shorter interval when necessary. The count distinguishes functions. Several of them may vanish at the same ordinate.

Let $K_f$ be the ring class field of $\mathcal O_f$, so that $h_f=[K_f:K]=|G_f|$. For a meromorphic function $F$, write $N_F(\sigma,T)$ for its number of zeros with $\sigma\le\Re s\le1$ and $|\Im s|\le T$, counted with multiplicity. For a character write $N_\chi=N_{L_K(\cdot,\chi)}$.

**Theorem 1.3.**
Fix $1/2<\sigma<1$, $T>0$, and $\varepsilon>0$. Put $c(\sigma)=(2\sigma-1)^2/(2\sigma)$. Uniformly in every nontrivial last-layer character $\lambda$,

$$
\frac{1}{|\mathcal X_\lambda|}\sum_{\chi\in\mathcal X_\lambda}N_\chi(\sigma,T)
   \ll_{K,p,\sigma,T,\varepsilon} f^{-c(\sigma)+\varepsilon},\qquad
 \frac{N_{\zeta_{K_f}}(\sigma,T)}{h_f}
   \ll_{K,p,\sigma,T,\varepsilon}f^{-c(\sigma)+\varepsilon}.\tag{1.5}
$$

The same estimates hold in the reflected strip $0\le\Re s\le1-\sigma$ for nontrivial zeros. In particular the zero count divided by $h_f$ tends to zero on every compact subset of the open critical strip disjoint from the critical line.

For example, when $\sigma=3/4$ the bound for the ring class field is $N_{\zeta_{K_f}}(3/4,T)\ll f^{5/6+\varepsilon}$, while $h_f\asymp_{K,p}f$. The estimate concerns a growing sequence of fields at each fixed height bound.

## 2. The lattices over a ring class

Put $\mathcal O_m=\mathbb Z+m\mathcal O_K$. For an invertible $\mathcal O_m$-ideal $J$, let $N_m(J)$ be its covolume divided by that of $\mathcal O_m$, and equip $J$ with the squared length $|v|^2/N_m(J)$ in a fixed complex embedding. The normalized lattice has area $m\sqrt{|D|}/2$. Scaling $J$ by an element of $K^\times$ only rotates the normalized lattice. For $m=f$ write

$$
 E_A(s)=\frac12\sum_{0\ne v\in J} (|v|^2/N_f(J))^{-s},\qquad A=[J]\in G_f,
$$

initially for $\Re s>1$. The units in $\mathcal O_g$ and $\mathcal O_f$ are $\{\pm1\}$, also for the two exceptional maximal orders since $p\mid g$. An integral invertible ideal in the class of $J^{-1}$ is $vJ^{-1}$ for $0\ne v\in J$, counted twice. Thus the sum $\sum_A\overline{\chi(A)}E_A(s)$ is the class theta $L$-series, and equals $L_K(s,\chi)$ for a primitive $\chi$ by Kani's identification. The planar dual of a lattice of area $\Delta$ is its rotation by a right angle and dilation by $1/\Delta$. Poisson summation gives the functional equation under $s\mapsto1-s$ for each $(\Delta/\pi)^s\Gamma(s)E_A(s)$. Its Hardy value $V_A(t)$, defined by applying the factor of (1.1) to $E_A(1/2+it)$, is real. Since conjugating an ideal inverts its class and preserves lengths, $E_{A^{-1}}=E_A$. This also proves that $Z_\chi(t)$ is real.

**Lemma 2.1.**
Over each parent class $B=[J]\in G_g$, the fibre in $G_f$ consists of $p$ distinct index-$p$ sublattices of $J$, one for each unit line in $J/pJ$. The group $H$ acts simply transitively. Relative to a shortest primitive $v\in J$ of squared normalized length $a$, one of the $p$ lattices contains $v$ exactly when $p\nmid a$. Its horizontal step is $v$. Every other lattice has horizontal step $pv$.

**Proof.**
Represent $J$ by an integral ideal prime to $p$ using the ideal correspondence for orders [8, §7]. Locally at $p$ it is $R_0=\mathcal O_g\otimes\mathbb Z_p$. Writing $\mathcal O_K=\mathbb Z[\omega]$, one has $R_0/pR_0=\mathbb F_p[e]/(e^2)$ with $e$ the image of $g\omega$, since $p\mid g$. This computation uses no splitting hypothesis. The smaller local order is $\mathbb Z_p+pR_0$. Each line generated by a unit in $R_0/pR_0$ has preimage $u(\mathbb Z_p+pR_0)$ for a unit lift $u$. It gives an invertible $\mathcal O_f$-ideal with extension $J$ and the same other localizations. Conversely an invertible local generator extending to $R_0$ is a unit. Distinct lines yield inequivalent lattices since a homothety between them must preserve $J$ and hence is a unit of $\mathcal O_g$. The units modulo scalars in the dual-number ring act regularly on its $p$ unit lines. This proves the fibre description, $|H|=p$, and $|\mathcal X_\lambda|=|G_g|$ by finite abelian duality.

The norm of $x+ye$ modulo $p$ is $x^2$. The integer $N_g(J)$ is prime to $p$, so $p\nmid a$ precisely when $v\bmod pJ$ is a unit. A primitive $v$ is nonzero modulo $pJ$. All other lines intersect $\mathbb Z v$ in $p\mathbb Z v$. Finally any child has $N_f(J')=N_g(J)$, because both its index and the covolume ratio of the orders are $p$.
 ∎

For each $B$, choose a base point $A_B$ in its fibre and put

$$
 W_B(t)=\sum_{h\in H}\overline{\lambda(h)}V_{A_B h}(t).
$$

Changing the base only changes a phase of modulus one. Character orthogonality in $G_g$, applied to $Z_\chi(t)\overline{Z_\chi(u)}$, gives the exact identity

$$
M_\lambda(t,u)=\sum_{B\in G_g}W_B(t)\overline{W_B(u)}.\tag{2.1}
$$

The ring class number formula [8, Theorem 7.24] gives $|G_g|\asymp_{K,p}g\asymp_{K,p}\Delta$.

## 3. The horizontal constant term

If a primitive horizontal step in the class $A$ has squared length $b$, write the lattice as $\sqrt b(\mathbb Z+(x+iy)\mathbb Z)$, up to rotation, so $y=\Delta/b$. In a reduced parent the corresponding height is at least $\sqrt3/2$. Lemma 2.1 therefore gives $y\ge\sqrt3/(2p)$ in every child basis, including those with step $pv$.

**Lemma 3.1.**
For $t$ in any fixed bounded real interval the Hardy value in a child basis is

$$
V_A(t)=2b^{-1/2}\Re\!\left[
     \pi^{-it}\frac{\Gamma(1/2+it)}{|\Gamma(1/2+it)|}
        \zeta(1+2it)y^{it}\right]+O_p(\Delta^{-1/2}).\tag{3.1}
$$

The real part at $t=0$ is its finite limit. The error constant may depend on the chosen interval.

**Proof.**
For $s=1/2+it$, the completed half-Epstein sum equals

$$
 (\Delta/\pi)^s\Gamma(s)E_A(s)
    =\xi_0(2s)y^s+\xi_0(2s-1)y^{1-s}
       +2\sqrt y\sum_{n\ne0}|n|^{s-1/2}\sigma_{1-2s}(|n|)
           K_{s-1/2}(2\pi|n|y)e^{2\pi inx},
$$

where $\xi_0(w)=\pi^{-w/2}\Gamma(w/2)\zeta(w)$.
This is the classical Eisenstein expansion used in [1, §3, after (3.2)]. To derive it, separate the horizontal terms and apply one-dimensional Poisson summation to the Gaussian in the remaining rows. The zero Fourier mode gives the second term, and the Mellin integral for each nonzero mode gives the displayed $K$-Bessel function. Since $\xi_0(2s-1)=\overline{\xi_0(2s)}$ on this line, multiplying by $(\pi/\Delta)^{1/2}/|\Gamma(s)|$ gives the two conjugate terms in (3.1). For $y\ge\sqrt3/(2p)$ one has $|K_{it}(v)|\le K_0(v)\ll_p v^{-1/2}e^{-v}$ at $v=2\pi|n|y$, by its integral representation. Also $|\sigma_{-2it}(n)|\le d(n)$. The nonconstant sum times $\sqrt y$ is bounded independently of the lattice, yielding the stated error. The simple poles cancel on taking the real part at zero.
 ∎

If $p\mid a$, all constant terms coincide, so $W_B(t)=O_{p,I}(\Delta^{-1/2})$. If $p\nmid a$, write $\omega_B$ for the unit phase attached to the unique lift containing $v$. Since $\sum_H\lambda=0$, the packet retains its constant term minus that of a lift with step $pv$. With $u_a=\log(\Delta/a)$ this gives

$$
W_B(t)=2\omega_B a^{-1/2}\Re[\Phi_p(t)e^{itu_a}]
                   +O_{p,I}(\Delta^{-1/2}).\tag{3.2}
$$

In particular for bounded $t$ near zero the main term in (3.2) is

$$
\omega_B a^{-1/2}\bigl[(1-p^{-1})\sin(tu_a)/t+O_p(1)\bigr].\tag{3.3}
$$

Indeed $\Phi_p(t)=(1-p^{-1})/(2it)+O_p(1)$. At zero interpret $\sin(tu_a)/t=u_a$. The bounds are uniform in $a$.

## 4. Counting the parent lattices

Let $r(a)$ count integral $\mathcal O_K$-ideals of norm $a$, coprime to $p$, divisible by no rational integer greater than one as ideals. Put $Y=\Delta/p$.

**Lemma 4.1.**
For each $a$ coprime to $p$, precisely $r(a)$ reduced parent classes have first coefficient $a$ when $a<Y$. For $Y\le a\le2Y/\sqrt3$, their number is at most $r(a)$. Moreover

$$
 \sum_{a\le x}r(a)=Rx+O_{K,p}(\sqrt x\log(2x)).
$$

**Proof.**
A reduced form $[a,b,c]$ of discriminant $g^2D$ has $|b|\le a\le c$. Choose $-a<b\le a$, with the usual additional tie convention at $a=c$. The congruence $b^2\equiv g^2D\bmod 4a$ implies $c=(b^2+4Y^2)/(4a)>a$ for $a<Y$. Since $g$ is odd and coprime to $a$, multiplication by $g^{-1}$ gives a bijection of roots modulo $2a$ with $b_0^2\equiv D\bmod 4a$. The ideal $(a,(-b_0+\sqrt D)/2)$ gives the classical bijection of these roots with integral ideals of norm $a$ primitive as integer lattices [8, §7]. The discriminant $D$ is fundamental, so the corresponding forms are primitive. Since $p\nmid a$, the forms of discriminant $g^2D$ are primitive as well. In the upper range the extra reduction conditions can only remove classes. The reduced discriminant inequality gives $a\le2Y/\sqrt3$.

The unrestricted ideal coefficients are $1*\chi_D$. The hyperbola method at $\sqrt x$ and bounded character partial sums give $L(1,\chi_D)x+O_K(\sqrt x)$. Indeed, the tail of $\sum\chi_D(n)/n$ past $\sqrt x$ is $O_K(x^{-1/2})$, while the complementary rectangles cost $O_K(\sqrt x)$. Removing the Euler factors over $p$ multiplies the residue by $\prod_{\mathfrak p\mid p}(1-p^{-f_{\mathfrak p}})$ and preserves the error by finite convolution. Möbius inversion over rational integer divisors $m$ of an ideal now replaces $x$ by $x/m^2$ with $(m,p)=1$. The sum of the errors is $O_{K,p}(\sqrt x\log(2x))$, and the absolutely convergent main factor is $1/[\zeta(2)(1-p^{-2})]$, with a discarded tail costing $O(\sqrt x)$.
 ∎

## 5. Evaluation of the mixed moments

**Proof of Theorem 1.1.**
In (2.1) the squared Fourier-tail errors sum to $O_{K,p,I}(1)$, since there are $O_{K,p}(\Delta)$ parents. Lemma 4.1 gives $\sum_{a\ll\Delta}r(a)a^{-1/2}\ll_{K,p}\sqrt\Delta$. Thus a single tail paired with an away-from-center constant term costs $O_{K,p,I}(1)$. At the center the additional factor is at most $O(L)$, so the corresponding cost is $O_{K,p,z}(L)$. For $a\ge Y$ we have $u_a=O_p(1)$ and $\sum_{Y\le a\le2Y/\sqrt3}r(a)/a\ll_{K,p}1$. This range contributes $O_{K,p,I,z}(1)$ in either calculation. The phase $\omega_B$ cancels in every main product.

For (1.3), insertion of (3.3) leaves, up to $O_{K,p,z}(L^2)$,

$$
 (1-p^{-1})^2\sum_{a<Y}\frac{r(a)}{a}\,
 u_a\,\frac{\sin(zu_a/L)}{z/L}.
$$

Indeed the cross terms from the bounded error in (3.3) sum to $O(\sum_{a<Y}r(a)(1+u_a)/a)=O_{K,p}(L^2)$. For the displayed sum, Abel summation against Lemma 4.1 replaces $r(a)$ by $R\,da$ with error $O_{K,p,z}(L^2)$. The weight and its derivative are bounded by $O_z(L^2/a)$ and $O_z(L^2/a^2)$, and $\int_1^\infty x^{-3/2}\log(2x)\,dx<\infty$. The resulting integral, before the outer factors, is

$$
 \int_{\log p}^{L} u\,\frac{\sin(zu/L)}{z/L}\,du
       = L^3\int_0^1 v\,\frac{\sin(zv)}z\,dv+O_p(1).
$$

Evaluation gives (1.3).

For (1.4), put $t'=t+z/L$. Multiplying the two real parts in (3.2) gives the sum of

$$
 2\Re\bigl[\Phi_p(t)\overline{\Phi_p(t')}\,S(t-t')\bigr]
 \quad\hbox{and}\quad
 2\Re\bigl[\Phi_p(t)\Phi_p(t')\,S(t+t')\bigr],
 \qquad S(v)=\sum_{a<Y}\frac{r(a)}a e^{ivu_a}.
$$

For bounded real $v$, another Abel summation, with derivative bounded by $(1+|v|)/a^2$, gives uniformly

$$
 S(v)=R\int_{\log p}^{L} e^{ivu}\,du+O_{K,p,I,z}(1).
$$

For $v=t+t'$ the integral is $O_I(1)$, and for $v=t-t'$ its real part is $L\sin z/z+O_p(1)$. Smoothness of $\Phi_p$ away from zero gives
$\Phi_p(t)\overline{\Phi_p(t')}=|\Phi_p(t)|^2+O_{p,I,z}(1/L)$.
Since $|S(t-t')|\ll L$, the replacement costs $O_{K,p,I,z}(1)$. This proves (1.4).
 ∎

**Proof of Corollary 1.2.**
The constant $R$ is positive. On $I$ the quantity $|\Phi_p(t)|$ has a positive lower bound by the classical nonvanishing of $\zeta(1+2it)$ for $t\ne0$. For $\pi<z<2\pi$ the main term in (1.4) is therefore negative of size $\gg_{K,p,I,z}L$. At the center $\sin z-z\cos z$ changes sign at $z_0$ because its derivative is $z\sin z<0$ on $(\pi,3\pi/2)$, and its endpoint values have opposite signs. Formula (1.3) gives a negative main term of size $\gg_{K,p,z}L^3$ in the stated range.

In either case the sum of the absolute values of negative products is $\gg_{K,p,I,z}\Delta L$ after multiplying by $|\mathcal X_\lambda|=|G_g|$. The conductor of the primitive class theta series is $|D|f^2=4\Delta^2$ [6, Theorem 3]. On bounded heights the analytic conductor over the fixed field $K$ of $\chi|\cdot|^{it}$ is therefore $\asymp_{K,I}\Delta^2$. By [7, Theorem 1.1], for every $\varepsilon>0$,

$$
 |Z_\chi(t)|\ll_{K,I,\varepsilon}\Delta^{1/2-2\delta+\varepsilon}.
$$

Dividing the negative mass by the largest allowed product, with a smaller choice of $\varepsilon$, gives the asserted count. Each negative product has nonzero endpoints of opposite signs, so real analyticity gives an interior zero of odd order. Finally the induced dihedral representations identify exactly the pair $\chi,\chi^{-1}$, as is seen by restricting each induction to $K$. Since $\lambda\ne\lambda^{-1}$ for odd $p$, at most one character from each pair belongs to $\mathcal X_\lambda$.
 ∎

## 6. The approximation by primitive ideals

In the rest of the paper all ideals are integral ideals of $\mathcal O_K$ coprime to $p$, unless indicated otherwise. Each is uniquely $(m)A$, where $m$ is a positive integer and $A$ has no rational integer divisor greater than one. We call $A$ primitive. This decomposition follows by taking the greatest common divisor of the lattice coordinates of any integral basis of the ideal. Ring class characters take the same value on $(m)A$ and $A$. Write $\mathbb E_\lambda$ for the uniform average over $\mathcal X_\lambda$ and put

$$
 U(s)=(1-p^{-2s})\zeta(2s),\qquad
 P_X(s,\chi)=\sum_{\substack{A\ {\rm primitive}\\ NA\le X}}\chi(A)(NA)^{-s}.
$$

Here an ideal of $\mathcal O_K$ prime to $p$ is evaluated by contraction to the relevant order.

**Lemma 6.1.**
If $A,B$ are primitive and $NA,NB<\Delta/p$, then $\mathbb E_\lambda\chi(A)\overline{\chi(B)}$ equals one for $A=B$ and zero otherwise.

**Proof.**
The extensions of $\lambda$ differ by the characters of $G_g$, so a nonzero average requires the same class in $G_g$. In that case the ideal correspondence gives $A\overline B=(\alpha)$ for a generator integral in $\mathcal O_K$ and congruent to a rational integer modulo $g\mathcal O_K$. Indeed $B\overline B=(NB)$, and a principal ring class prime to $p$ admits a generator with rational unit residue modulo $g$. Hence $\alpha\in\mathcal O_g$. Every nonreal element of this order has imaginary part of absolute value at least $g\sqrt{|D|}/2=\Delta/p$. Since $|\alpha|^2=NA\,NB<(\Delta/p)^2$, the generator is a rational integer. Now $A$ is a rational multiple of $B$, and their primitive contents force $A=B$. The diagonal average is one.
 ∎

**Proposition 6.2.**
Let $C$ be a compact subset of $\Re s>1/2$, and write $\tau=\Re s$. For $1\le X<\Delta/p$ and $s\in C$, one has

$$
\mathbb E_\lambda\big|L_K(s,\chi)-U(s)P_X(s,\chi)\big|^2
       \ll_{K,p,C} X^{1-2\tau}+\Delta^{1-2\tau}.\tag{6.1}
$$

**Proof.**
Fix one extension $\chi_0$ of $\lambda$. In the fibre of $B\in G_g$, weight each $E_A(s)$ by $\overline{\chi_0(A)}$ and call their sum $D_B(s)$. The Fourier coefficients of the function $B\mapsto D_B(s)$ are exactly $L_K(s,\chi)$ for $\chi\in\mathcal X_\lambda$, with the unnormalized Fourier sum. Parseval therefore identifies the packet mean square with a sum of squares over the parents.

Divide the Fourier expansion in the proof of Lemma 3.1 by $(\Delta/\pi)^s\Gamma(s)$. A child with horizontal step of squared length $b$ contributes

$$
 \zeta(2s)b^{-s}
   +\sqrt\pi\,\frac{\Gamma(s-1/2)}{\Gamma(s)}\zeta(2s-1)
      \Delta^{1-2s}b^{s-1}+O_{p,C}(\Delta^{-\tau}).
$$

For complex $s\in C$ the Bessel integral bounds $|K_{s-1/2}(x)|$ by $K_{|\Re(s-1/2)|}(x)$. The latter is $O_{p,C}(e^{-x}/\sqrt x)$ for $x\ge\pi\sqrt3/p$, and the remaining coefficients have at most polynomial growth. This proves the error uniformly in the basis. The expansion is initially read meromorphically at $s=1$.

When $p\mid a$, the constant terms are identical in the whole fibre, so only the error survives. When $p\nmid a$, the exceptional lift $A_*$ contains $v$. Put $\theta_B=\overline{\chi_0(A_*)}$. Subtraction of the terms at $b=p^2a$ from those at $b=a$ gives

$$
 D_B(s)=\theta_B\big[U(s)a^{-s}+V(s)\Delta^{1-2s}a^{s-1}\big]
                     +O_{p,C}(\Delta^{-\tau}),
 \qquad V(s)=(1-p^{2s-2})\sqrt\pi\,
      \frac{\Gamma(s-1/2)}{\Gamma(s)}\zeta(2s-1).
$$

The zero of $1-p^{2s-2}$ cancels the pole at $s=1$. Thus $U,V$ are bounded on $C$.

For $a<\Delta/p$ and $p\nmid a$, the horizontal term is the Fourier contribution of the primitive ideal of norm $a$ in the corresponding parent. Indeed the ideal $v(J')^{-1}$ of $\mathcal O_f$, with $J'$ the lattice of $A_*$, has norm $a$ and class $A_*^{-1}$. It is prime to $p$. Its extension to $\mathcal O_K$ is primitive because any rational divisor $m>1$, necessarily prime to $p$, would put $v/m$ in $J'$ by the ideal correspondence, contrary to the primitivity of $v$. Lemma 6.1 gives distinct classes for different primitive ideals of these norms, and Lemma 4.1 gives their exact number for each $a$. This identifies the phases as well as the lengths of the terms of $P_X$.

The Fourier remainder squared and summed over $O_{K,p}(\Delta)$ parents is $O_{K,p,C}(\Delta^{1-2\tau})$. For the reflected constant term the squared sum is

$$
 \ll_{K,p,C}\Delta^{2-4\tau}\sum_{a\ll\Delta}r(a)a^{2\tau-2}
  \ll_{K,p,C}\Delta^{1-2\tau},
$$

by Lemma 4.1 and $\min_C\tau>1/2$. The direct terms with $a>X$, including the possible reduced boundary, have squared sum $\ll_{K,p,C}\sum_{a>X}r(a)a^{-2\tau}\ll_{K,p,C} X^{1-2\tau}$. Parseval proves (6.1).
 ∎

## 7. An ideal Möbius sum and multiplicities

Let $\mu_K$ be the Möbius function on ideals, and define

$$
 M_Y(s,\chi)=\sum_{NJ\le Y}\mu_K(J)\chi(J)(NJ)^{-s}.
$$

If $\Re s>1$, the unrestricted sum is $1/L_K(s,\chi)$. All primes above $p$ are absent from the Euler product of a primitive character of this packet. At a split prime the local components are inverse and both ramify, and in the other cases there is only one prime. This agrees with the primitive theta identification in [6, Theorem 3].

**Lemma 7.1.**
Fix $1/2<\sigma_0<1$, a compact $C\subset\{\Re s\ge\sigma_0\}$, and $\epsilon>0$. For $1\le Y\le X$ and $XY<\Delta/p$, uniformly for $s\in C$,

$$
\mathbb E_\lambda|L_K(s,\chi)M_Y(s,\chi)-1|^2
   \ll_{K,p,C,\sigma_0,\epsilon}
          Y^{1-2\sigma_0+\epsilon}
          +Y^{2(1-\sigma_0)}X^{1-2\sigma_0}.\tag{7.1}
$$

**Proof.**
The bound $\sum_{n\le x}\#\{J:NJ=n\}\ll_K x$ proved in Lemma 4.1 gives $|M_Y|\ll_{K,\sigma_0}Y^{1-\sigma_0}$. Multiplying the remainder in (6.1) by this bound gives the second term of (7.1).

It remains to estimate $P_XM_Y-U(s)^{-1}$. Use formal convolution of coefficients indexed by ideals prime to $p$. Every ideal is uniquely a rational multiple of a primitive ideal. Thus the indicator of all ideals is the convolution of the primitive indicator with the indicator of rational ideals $(m)$. The inverse of the latter indicator is supported on $(m)$ with coefficient $\mu(m)$. Convolving the unrestricted primitive indicator with $\mu_K$ therefore gives $\mu(m)$ on $(m)$ and zero on other ideals. The value of this scalar series is $U(s)^{-1}=\sum_{(m,p)=1}\mu(m)m^{-2s}$, which converges absolutely on $C$.

For $NI\le Y$, all terms of the ideal convolution already occur in $P_XM_Y$, since $Y\le X$. Let $e(I)$ be the coefficient after subtracting the scalar series. It vanishes on this whole range and satisfies $|e(I)|\ll_\nu(NI)^\nu$ for each $\nu>0$, by the ideal divisor bound. Indeed a quadratic field has at most two primes above any rational prime, giving at most $d(NI)^2$ divisors. Apart from the scalar term, all norms are at most $XY$. Group $I=(m)A$ by primitive content and write $n=NA$. Lemma 6.1 applies to every resulting phase, including the constant phase of the scalar series. Consequently

$$
 \mathbb E_\lambda |P_XM_Y-U^{-1}|^2
  =\sum_{A\ {\rm primitive}}
       \left|\sum_{m^2n>Y} e((m)A)(m^2n)^{-s}\right|^2,
$$

where only $m$ prime to $p$ occur. When $n\le Y$, the inner sum in absolute value is at most

$$
 \ll_{\sigma_0,\nu} n^{-\sigma_0+\nu}
   (Y/n)^{(1-2\sigma_0+2\nu)/2},
$$

for $2\nu<2\sigma_0-1$. Its square is $\ll Y^{1-2\sigma_0+2\nu}/n$. Summing over $A$ gives at most an additional $O_K(\log(2Y))$ factor. For $n>Y$ the inner sum is $O(n^{-\sigma_0+\nu})$, and its square sums to $O_{K,\sigma_0,\nu}(Y^{1-2\sigma_0+2\nu})$. Choosing $\nu$ sufficiently small and using boundedness of $U$ gives the first term of (7.1).
 ∎

Write $d=2\sigma_0-1$. Choose $Y\asymp\Delta^{d/(1+d)}$ and $X\asymp\Delta^{1/(1+d)}$, with constants small enough for $XY<\Delta/p$. Since $0<d<1$, also $Y\le X$ for large $f$. Equating the powers in (7.1) gives, for $F_\chi(s)=L_K(s,\chi)M_Y(s,\chi)$,

$$
\mathbb E_\lambda|F_\chi(s)-1|^2
        \ll_{K,p,C,\sigma_0,\varepsilon} f^{-c(\sigma_0)+\varepsilon}.\tag{7.2}
$$

**Proof of Theorem 1.3.**
Take a small $\eta>0$ with $\sigma_0=\sigma-\eta>1/2$. The rectangle $\sigma\le\Re s\le1$, $|\Im s|\le T$ can be covered by finitely many discs of radius $r=2-\sigma+\eta/2$ centered at $w_j=2+it_j$. Indeed at abscissa $\sigma$ each such disc covers a vertical interval of half-length $\sqrt{r^2-(2-\sigma)^2}>0$. Take concentric outer circles of radius $R=2-\sigma+\eta$, all in $\Re s\ge\sigma_0$. At every center, the Euler product and its absolutely convergent inverse give $|F_\chi(w_j)-1|\ll_K\sum_{n>Y}\#\{J:NJ=n\}n^{-2}=O_K(1/Y)$, uniformly in $\chi$.

Let $n_\chi(r,w_j)$ be the number of zeros of $F_\chi$ in the inner disc, including multiplicity. For every complex $u$,
$\log|1+u|\le\Re u+|u|^2/2$, by $\log v\le v-1$ applied to $v=|1+u|^2$. For $|u|\le1/2$ one also has $\Re u-\log|1+u|=O(|u|^2)$. Insert these two inequalities in Jensen's formula. The average of $\Re(F_\chi-1)$ on the outer circle equals its central value. Hence for all sufficiently large $Y$,

$$
 n_\chi(r,w_j)\log(R/r)\le
  \frac1{4\pi}\int_0^{2\pi}|F_\chi(w_j+Re^{iv})-1|^2\,dv
     +O(|F_\chi(w_j)-1|^2).
$$

Zeros on the outer circle have zero Jensen weight, by a radial limit. Each zero of $L_K(s,\chi)$ contributes at least its multiplicity to the product $F_\chi$. Average the inequality, apply (7.2) to the centers and the circles, and sum the fixed number of discs. Choosing $\eta$ and the exponent loss in (7.2) sufficiently small gives the first bound of (1.5), by continuity of $c(\sigma)$.

Artin reciprocity identifies $\operatorname{Gal}(K_f/K)$ with $G_f$ [8, §9]. Its regular representation is the direct sum of the characters of $G_f$. The abelian Artin factorization is therefore

$$
 \zeta_{K_f}(s)=\prod_{\chi\in\widehat G_f} L_K(s,\chi^{\rm prim}),
$$

where every character is taken at its true conductor with all its local Euler factors. At a prime with inertia subgroup $I$, only the characters trivial on $I$ contribute to this local identity. They constitute the regular representation of $G_f/I$ on inertia invariants. The cycles of Frobenius there have length equal to the residue degree and give precisely the Euler factors of the primes above it. This proves the identity first in $\Re s>1$, then by continuation. In the open critical strip the orders of zeros add.

Every character has a unique least ring class level $p^j$, $0\le j\le k$. For $j\ge2$, those of level exactly $p^j$ lie in the $p-1$ nontrivial packets at that level. The characters of levels zero and one contribute a fixed $O_{K,p,T}(1)$ zero count. Since $|G_{p^{j-1}}|\asymp_{K,p}p^j$, the first part of (1.5) bounds the remaining contribution by

$$
 \ll_{K,p,\sigma,T,\varepsilon}
   \sum_{j=2}^{k}(p^j)^{1-c(\sigma)+\varepsilon}
   \ll_{K,p,\sigma,T,\varepsilon} f^{1-c(\sigma)+\varepsilon}.
$$

Dividing by $h_f\asymp_{K,p}f$ proves the second assertion. Functional equations and complex conjugation give the reflected statement. A compact subset of the open strip disjoint from the line has positive distance from it and bounded height, which gives the final assertion.
 ∎

## 8. The limiting zero measure

Serge Lang proved the fixed-height zero-counting law in 1971 for families satisfying $[E:\mathbb Q]/\log|D_E|\to0$, assuming the Riemann hypothesis for the fields' Dedekind zeta functions [9]. Tsfasman and Vlăduţ extended the limiting zero measure under GRH to asymptotically exact families and identified the constant-density case with Lang's result [10, GRH Theorem 5.1 and Remark 5.2]. Their Problem 6.9 asks for unconditional analogues. In the present towers Theorem 1.3 supplies the needed control of real parts.

**Corollary 8.1.**
Let $E=K_{p^k}$ and let $D_E$ be its absolute discriminant. As $k\to\infty$, the measures of nontrivial zeros, with their multiplicities,

$$
 \frac{2\pi}{\log |D_E|}\sum_{\zeta_E(\rho)=0}^{\rm nontrivial}\delta_\rho
$$

converge vaguely in the complex plane to length measure on $1/2+i\mathbb R$. For any bounded interval of positive length and any fixed $b>0$, the proportion of its zeros with $|\Re\rho-1/2|\ge b$ tends to zero, where the interval is imposed on $\Im\rho$.

**Proof.**
Put $h=h_f$, so $[E:\mathbb Q]=2h$, and set $g_E=\tfrac12\log|D_E|$. By the conductor–discriminant formula, each primitive character of level $p^j$, $j\ge2$, contributes $2j\log p$ to the relative log discriminant. Its conductor has norm $p^{2j}$ by the primitive level formula [6, Theorem 3]. There are $h_{p^j}-h_{p^{j-1}}$ such characters. Partial summation gives $\sum_{j=2}^k j(h_{p^j}-h_{p^{j-1}})=kh+O_{K,p}(h)$, because $h_{p^j}\asymp_{K,p}p^j$. The two bottom levels contribute $O_{K,p}(1)$, and the base discriminant contributes $h\log|D|$. Thus $g_E=h\log f+O_{K,p}(h)$.

For $s=u+it$ with $u>1$, the completed Dedekind zeta function gives

$$
 \sum_\rho\Re\frac1{s-\rho}
       =g_E+O_u\bigl(h\log(2+|t|)\bigr).
$$

Indeed, after multiplying the completion by $s(s-1)$, the result is entire of order one and even about $1/2$. Pair the zeros $\rho,1-\rho$ in its Hadamard product centered at $1/2$, retaining any central zeros separately. Evenness eliminates the exponential linear term, so the displayed sum is the real part of its logarithmic derivative. The gamma derivatives are $O_u(h\log(2+|t|))$ by Stirling's formula, and $|\zeta'_E/\zeta_E(s)|\le 2h\,|\zeta'/\zeta(u)|$ by the Euler product. The two elementary factors contribute $O_u(1)$.

At $u=2$ each summand is positive and is bounded below by an absolute positive constant when $|t-\Im\rho|\le1$. Hence $\nu_E=g_E^{-1}\sum_\rho\delta_\rho$ has uniformly bounded mass on compact sets. On unit intervals at height $j$ its mass is $O_{K,p}(1+\log(2+|j|))$, uniformly as $k$ grows. This bound makes the tails against $1/(1+|\Im\rho|^2)$ uniformly summable. Extract any vague subsequential limit. Theorem 1.3, including its reflection, places it on the critical line. Denote its ordinate measure by $\nu$.

For each $a>1/2$ and each real $t$, pass to the limit in the logarithmic derivative at $u=1/2+a$, using the tail estimate. Since $h/g_E\to0$, this gives

$$
 \int_{\mathbb R}\frac{a}{a^2+(t-y)^2}\,d\nu(y)=1.
$$

The left side is harmonic in $(t,a)$ for $a>0$. Differentiation on compact subsets is justified by the same integrable tail bound. Unique continuation of harmonic functions extends the identity to every $a>0$. The kernel divided by $\pi$ is the Poisson approximate identity. Testing against a compactly supported smooth function and sending $a\downarrow0$ shows $d\nu=dy/\pi$, again by the tail bound. Every subsequential limit is therefore the same. Multiplying by $\pi$ gives the asserted normalization. A bounded ordinate interval has boundary of zero limiting mass and positive limiting length when its endpoints differ. Its total zero count is asymptotic to its length times $\log|D_E|/(2\pi)$. The portion outside the fixed band has zero limiting mass.
 ∎

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. W. Duke, J. B. Friedlander and H. Iwaniec, *Class group L-functions*. Duke Math. J. 79 (1995), 1–56. [Author's paper](https://www.math.ucla.edu/~wdduke/preprints/classgroup.pdf)
2. É. Fouvry and H. Iwaniec, *Low-lying zeros of dihedral L-functions*. Duke Math. J. 116 (2003), 189–217. [Journal article](https://doi.org/10.1215/S0012-7094-03-11621-X)
3. L. Yang, *A non-split Motohashi formula for toric periods over number fields*. arXiv:2610.22728 (2026). [Preprint](https://arxiv.org/abs/2610.22728)
4. J. Thorner and A. Zaman, *Explicit results on the distribution of zeros of Hecke L-functions*. arXiv:1510.08086 (2015). [Preprint](https://arxiv.org/abs/1510.08086)
5. H. Mishou, *The universality theorem for class group L-functions*. Acta Arith. 147 (2011), 115–128. [Journal article](https://doi.org/10.4064/aa147-2-2)
6. E. Kani, *The space of binary theta series*. Ann. Sci. Math. Québec 36 (2012), 501–534. [Author's paper](https://mast.queensu.ca/~kani/papers/2013K.pdf)
7. H. Wu, *Burgess-like subconvexity for GL₁*. Compos. Math. 155 (2019), 1457–1499. [Author's paper](https://arxiv.org/abs/1604.08551)
8. D. A. Cox, *Primes of the form $x^2+ny^2$*, 2nd ed., Wiley, 2013. [Publisher's edition](https://doi.org/10.1002/9781118400722)
9. S. Lang, *On the zeta function of number fields*. Invent. Math. 12 (1971), 337–345. [Paper](https://eudml.org/doc/142083) · [Author's review](https://zbmath.org/0217.04301)
10. M. A. Tsfasman and S. G. Vlăduţ, *Infinite global fields and the generalized Brauer–Siegel theorem*. Mosc. Math. J. 2 (2002), 329–402. [Authors' paper](https://arxiv.org/abs/math/0205129)
