# Critical-line zeros in prime-power ring class families

**Joseph M. Shunia**
Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com).  
November 22, 2026.

## Abstract

Fix an imaginary quadratic field and an odd prime $p$. Among primitive ring class characters of conductor $p^k$, prescribe any nontrivial character on the kernel of descent to conductor $p^{k-1}$. In each resulting family, fix any interval of length $(\pi+\varepsilon)/\log\Delta$ starting in a compact subset of $(0,\infty)$, where $2\Delta=p^k\sqrt{|D_K|}$. The number of distinct dihedral $L$-functions with an odd-multiplicity critical-line zero in this interval grows at least as a positive power of the conductor, uniformly in the starting height. At the center the corresponding constant is the first positive root of $\tan z=z$. The proof evaluates two signed mixed moments by comparing the shortest horizontal vectors of the $p$ lattices over each class of the smaller order. A subconvex bound converts the signed averages into counts.

**2020 Mathematics Subject Classification:** 11M26 (primary), 11M41, 11R29, 11F27 (secondary).

**Keywords:** Hecke L-functions, ring class characters, critical-line zeros, mixed moments.

## 1. Two heights on the critical line

A sign change of the real Hardy function forces a zero of odd multiplicity between the two heights. A negative average of products at the endpoints detects such a sign change in a family. For ring class characters the average can still be computed after fixing the character on the last local quotient. At $p=3$, for example, each class of the smaller order has three lifts. In the main term one lift can contribute a horizontal vector $v$, while the other two contribute $3v$. The two nontrivial characters of the quotient annihilate the common contribution and retain precisely their difference.

Duke, Friedlander and Iwaniec evaluated the mean square at a single height for ideal class characters of maximal imaginary quadratic orders [1, Theorems 2 and 3]. Fouvry and Iwaniec studied the density of low-lying zeros in the fundamental-discriminant family under GRH [2]. Yang develops toric Eisenstein moment identities for everywhere unramified characters over number fields [3]. Here the field is fixed, the order varies through powers of one prime, and the signed moment uses two distinct heights. The conclusion concerns zeros on the line and is unconditional.

Let $K$ have fundamental discriminant $D<0$, let $p$ be an odd prime, and put

$$
 f=p^k,\quad g=f/p,\quad \Delta=f\sqrt{|D|}/2,\quad L=\log\Delta,\quad
 G_m=\operatorname{Pic}(\mathbb Z+m\mathcal O_K).
$$

We take $k\ge2$ and let $k\to\infty$. Write $H=\ker(G_f\to G_g)$.
For a nontrivial character $\lambda$ of $H$, let
$\mathcal X_\lambda=\{\chi\in\widehat G_f:\chi|_H=\lambda\}$.
All its members are primitive. In particular, their class theta series give precisely the Hecke $L$-functions of the characters, including their factors at the conductor [4, Theorems 1 and 3]. We use the real normalization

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
Let $z_0$ be the unique solution of $\tan z=z$ in $(\pi,3\pi/2)$. Fix $z\in(\pi,2\pi)$ and a compact $I\subset(0,\infty)$. For every sufficiently large $k$, every nontrivial $\lambda$, and every $t\in I$, the number of distinct primitive dihedral $L$-functions in $\mathcal X_\lambda$ with an odd-multiplicity critical-line zero in $(t,t+z/L)$ is $\gg_{K,p,I,z,\varepsilon}\Delta^{4\delta-\varepsilon}$ for every $\varepsilon>0$. Here $\delta=(1-2\vartheta)/16>0$, with $\vartheta<1/2$ an admissible Ramanujan exponent in Wu's subconvex estimate [5, Theorem 1.1]. For fixed $z\in(z_0,3\pi/2]$ the same count holds in $(0,z/L)$, with nonzero central value for every function counted.

Consequently $\pi+\varepsilon$ and $z_0+\varepsilon$ may be used for the respective interval constants for any $\varepsilon>0$, by taking a shorter interval when necessary. The count distinguishes functions. Several of them may vanish at the same ordinate.

## 2. The lattices over a ring class

Put $\mathcal O_m=\mathbb Z+m\mathcal O_K$. For an invertible $\mathcal O_m$-ideal $J$, let $N_m(J)$ be its covolume divided by that of $\mathcal O_m$, and equip $J$ with the squared length $|v|^2/N_m(J)$ in a fixed complex embedding. The normalized lattice has area $m\sqrt{|D|}/2$. Scaling $J$ by an element of $K^\times$ only rotates the normalized lattice. For $m=f$ write

$$
 E_A(s)=\frac12\sum_{0\ne v\in J} (|v|^2/N_f(J))^{-s},\qquad A=[J]\in G_f,
$$

initially for $\Re s>1$. The units in $\mathcal O_g$ and $\mathcal O_f$ are $\{\pm1\}$, also for the two exceptional maximal orders since $p\mid g$. An integral invertible ideal in the class of $J^{-1}$ is $vJ^{-1}$ for $0\ne v\in J$, counted twice. Thus the sum $\sum_A\overline{\chi(A)}E_A(s)$ is the class theta $L$-series, and equals $L_K(s,\chi)$ for a primitive $\chi$ by Kani's identification. The planar dual of a lattice of area $\Delta$ is its rotation by a right angle and dilation by $1/\Delta$. Poisson summation gives the functional equation under $s\mapsto1-s$ for each $(\Delta/\pi)^s\Gamma(s)E_A(s)$. Its Hardy value $V_A(t)$, defined by applying the factor of (1.1) to $E_A(1/2+it)$, is real. Since conjugating an ideal inverts its class and preserves lengths, $E_{A^{-1}}=E_A$. This also proves that $Z_\chi(t)$ is real.

**Lemma 2.1.**
Over each parent class $B=[J]\in G_g$, the fibre in $G_f$ consists of $p$ distinct index-$p$ sublattices of $J$, one for each unit line in $J/pJ$. The group $H$ acts simply transitively. Relative to a shortest primitive $v\in J$ of squared normalized length $a$, one of the $p$ lattices contains $v$ exactly when $p\nmid a$. Its horizontal step is $v$. Every other lattice has horizontal step $pv$.

**Proof.**
Represent $J$ by an integral ideal prime to $p$ using the ideal correspondence for orders [6, §7]. Locally at $p$ it is $R_0=\mathcal O_g\otimes\mathbb Z_p$. Writing $\mathcal O_K=\mathbb Z[\omega]$, one has $R_0/pR_0=\mathbb F_p[e]/(e^2)$ with $e$ the image of $g\omega$, since $p\mid g$. This computation uses no splitting hypothesis. The smaller local order is $\mathbb Z_p+pR_0$. Each line generated by a unit in $R_0/pR_0$ has preimage $u(\mathbb Z_p+pR_0)$ for a unit lift $u$. It gives an invertible $\mathcal O_f$-ideal with extension $J$ and the same other localizations. Conversely an invertible local generator extending to $R_0$ is a unit. Distinct lines yield inequivalent lattices since a homothety between them must preserve $J$ and hence is a unit of $\mathcal O_g$. The units modulo scalars in the dual-number ring act regularly on its $p$ unit lines. This proves the fibre description, $|H|=p$, and $|\mathcal X_\lambda|=|G_g|$ by finite abelian duality.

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

The ring class number formula [6, Theorem 7.24] gives $|G_g|\asymp_{K,p}g\asymp_{K,p}\Delta$.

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
A reduced form $[a,b,c]$ of discriminant $g^2D$ has $|b|\le a\le c$. Choose $-a<b\le a$, with the usual additional tie convention at $a=c$. The congruence $b^2\equiv g^2D\bmod 4a$ implies $c=(b^2+4Y^2)/(4a)>a$ for $a<Y$. Since $g$ is odd and coprime to $a$, multiplication by $g^{-1}$ gives a bijection of roots modulo $2a$ with $b_0^2\equiv D\bmod 4a$. The ideal $(a,(-b_0+\sqrt D)/2)$ gives the classical bijection of these roots with integral ideals of norm $a$ primitive as integer lattices [6, §7]. The discriminant $D$ is fundamental, so the corresponding forms are primitive. Since $p\nmid a$, the forms of discriminant $g^2D$ are primitive as well. In the upper range the extra reduction conditions can only remove classes. The reduced discriminant inequality gives $a\le2Y/\sqrt3$.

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

In either case the sum of the absolute values of negative products is $\gg_{K,p,I,z}\Delta L$ after multiplying by $|\mathcal X_\lambda|=|G_g|$. The conductor of the primitive class theta series is $|D|f^2=4\Delta^2$ [4, Theorem 3]. On bounded heights the analytic conductor over the fixed field $K$ of $\chi|\cdot|^{it}$ is therefore $\asymp_{K,I}\Delta^2$. By [5, Theorem 1.1], for every $\varepsilon>0$,

$$
 |Z_\chi(t)|\ll_{K,I,\varepsilon}\Delta^{1/2-2\delta+\varepsilon}.
$$

Dividing the negative mass by the largest allowed product, with a smaller choice of $\varepsilon$, gives the asserted count. Each negative product has nonzero endpoints of opposite signs, so real analyticity gives an interior zero of odd order. Finally the induced dihedral representations identify exactly the pair $\chi,\chi^{-1}$, as is seen by restricting each induction to $K$. Since $\lambda\ne\lambda^{-1}$ for odd $p$, at most one character from each pair belongs to $\mathcal X_\lambda$.
 ∎

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. W. Duke, J. B. Friedlander and H. Iwaniec, *Class group L-functions*. Duke Math. J. 79 (1995), 1–56. [Author's paper](https://www.math.ucla.edu/~wdduke/preprints/classgroup.pdf)
2. É. Fouvry and H. Iwaniec, *Low-lying zeros of dihedral L-functions*. Duke Math. J. 116 (2003), 189–217. [Journal article](https://doi.org/10.1215/S0012-7094-03-11621-X)
3. L. Yang, *A non-split Motohashi formula for toric periods over number fields*. arXiv:2610.22728 (2026). [Preprint](https://arxiv.org/abs/2610.22728)
4. E. Kani, *The space of binary theta series*. Ann. Sci. Math. Québec 36 (2012), 501–534. [Author's paper](https://mast.queensu.ca/~kani/papers/2013K.pdf)
5. H. Wu, *Burgess-like subconvexity for GL₁*. Compos. Math. 155 (2019), 1457–1499. [Author's paper](https://arxiv.org/abs/1604.08551)
6. D. A. Cox, *Primes of the form $x^2+ny^2$*, 2nd ed., Wiley, 2013. [Publisher's edition](https://doi.org/10.1002/9781118400722)
