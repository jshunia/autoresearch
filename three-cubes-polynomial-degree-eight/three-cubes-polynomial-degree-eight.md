# Three polynomial cubes of degree at most eight

Joseph M. Shunia∗

∗ Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

November 22, 2026

## Abstract

We classify the nonzero rational constants that are sums of three rational polynomial cubes of maximum degree at most eight, with at least one polynomial nonconstant. They are precisely the cubes and twice the cubes. For every other constant, the factor degrees of the pair sums leave a single sextic case. Segre's Picard rank theorem puts its image on a quadric whose section at infinity is a doubled flex tangent. The resulting coefficient system has an explicit polynomial certificate with no admissible root modulo eleven. In particular, a polynomial parametrization for the target $114$ would have degree at least nine.

**2020 Mathematics Subject Classification:** 11D25 (primary), 13P10, 14J26 (secondary).

**Keywords:** sums of three cubes, polynomial parametrizations, cubic surfaces, Gröbner bases.

## 1. Introduction

The cubic family $(1+6t^3,1-6t^3,-6t^2)$ has constant cube sum $2$. The first two cubes sum to $2+216t^6$ and the third cube is $-216t^6$. Scaling the three coordinates by a rational number $c$ replaces $2$ with $2c^3$. A second family, $(t,-t,c)$, represents $c^3$. Mordell proved in 1942 that these are the only nonzero rational constants obtainable when the three polynomials have degree at most four [1].

Avagyan and Dallakyan proposed the same list of constants in every degree for integral polynomial coefficients [2]. Clearing the coefficients multiplies the target by a cube, so the conjecture gives the corresponding classification over $\mathbb Q$. We establish the next admissible degree.

**Theorem 1.1.** Let $k\in\mathbb Q^\times$. There exist $X,Y,Z\in\mathbb Q[t]$, at least one nonconstant, of maximum degree at most eight, satisfying $X^3+Y^3+Z^3=k$ if and only if $k$ is a rational cube or twice a rational cube.

For example, $114=2\cdot3\cdot19$ belongs to neither cube class. Its integral-point problem is among the cases studied by Booker and Sutherland [3]. The theorem excludes a polynomial construction through degree eight. It leaves open whether even one integral triple represents $114$.

## 2. Degree restrictions at the point at infinity

**Lemma 2.1.** Suppose $k$ is neither a cube nor twice a cube and a nonconstant triple represents it. After permuting the coordinates, write $d=\deg X=\deg Y$, $e=\deg Z$ and $a=\deg(X+Y)$. Then $0<a<d$, $3\mid a$, $3\mid d$, and $2d+a=3e$.

**Proof.**

Assume $k$ lies outside the two stated classes. Take a polynomial identity and let $d$ be the largest coordinate degree. Its leading coefficients give a rational point on the plane Fermat cubic. Fermat's theorem for exponent three makes one coefficient zero, and the other two are opposites. Permute coordinates so $\deg X=\deg Y=d$, $\deg Z=e<d$. Set $s=X+Y$ and $V=X-Y$. Then

$$
4k=s^3+3sV^2+4Z^3.
$$

The polynomial $s$ is nonzero since $k$ is a noncube. If $s$ were a constant, the identity would give a nonconstant morphism from the projective line to the smooth plane cubic $3sV^2+4Z^3=4k-s^3$ (homogenized in the usual way). Indeed $4k-s^3\ne0$ since $k\ne2(s/2)^3$. Riemann–Hurwitz excludes such a morphism. Thus $a=\deg s$ satisfies $0<a<d$. Comparing the highest powers gives $2d+a=3e$.

Every irreducible factor $f$ of any nonconstant pair sum, such as $X+Y$, gives $Z^3=k$ in the field $\mathbb Q[t]/(f)$. Its degree is a multiple of three because it contains a root of the irreducible $T^3-k$. In particular both $a$ and $d=\deg(X+Z)$ are multiples of three. For $d\le8$ the only possible degrees are $(d,a,e)=(6,3,5)$. For $k=114$ the cubic pair sum would itself be irreducible with residue field $\mathbb Q(\sqrt[3]{114})$.

∎

## 3. The quadric through a prospective sextic

**Lemma 3.1.** A sextic triple for a constant outside the two cube classes yields a monic cubic $S=t^3+pt+q$, a monic quintic $Z$, rational $u,v,w$ and nonzero rational $L,K$ satisfying
$$Z^3-S(S^2+uZ+vS+w)^2-LS^3=K.$$

**Proof.**

Homogenize the polynomial map to the smooth cubic surface $\mathcal S:X^3+Y^3+Z^3=kW^3$. There is no base point, since $W$ is nonzero on the affine parameter line and $X,Y$ have degree six. Its sole point at infinity is $P=(1:-1:0:0)$. Its image curve $C$ has function field between $\mathbb Q$ and $\mathbb Q(t)$. The map degree $[\mathbb Q(t):\mathbb Q(C)]$ divides both $\deg Z=5$ and $\deg V=6$ by the tower law applied to these polynomial functions. Hence it is one. The hyperplane bundle pulls back to degree six, so $\deg C=6$.

Segre's Theorem IX [4], applied to this surface as in [5, §5], gives $\operatorname{rank}\operatorname{Pic}(\mathcal S)=1$ over $\mathbb Q$ for noncube $k$. The geometric Picard group of a smooth cubic surface is torsion free. Thus $[C]=2H$ geometrically, since $H^2=3$ and $C\cdot H=6$. Restricting quadrics from $\mathbb P^3$ onto $H^0(\mathcal S,2H)$ is surjective by the hypersurface sequence and $H^1(\mathbb P^3,\mathcal O(-1))=0$. Consequently $C$ is cut out on $\mathcal S$ by a quadric. The space of quadrics containing it is a line, defined over $\mathbb Q$, because $2H-C$ is trivial and $C$ is rationally defined.

On the plane boundary $E:W=0$, this quadric cuts out $6P$. The tangent line $X+Y=0$ cuts out $3P$. The conic at infinity must therefore equal $(X+Y)^2$ up to scale. Indeed the ratio of the two sections on $E$ has zero divisor, and no nonzero plane quadratic vanishes on $E$. The quadric cannot contain the whole boundary plane, since that would force the irreducible sextic into another plane. In affine coordinates the quadric has the form $s^2+\alpha V+\beta Z+\gamma s+\delta=0$. Comparing degrees $6,6,5,3,0$ gives $\alpha\ne0$.

Write $b,c$ for the leading coefficients of $Z,V$. Replace $t$ by $(b/c)t$ and multiply all three original coordinates by $1/(b(b/c)^5)$. Then $Z,V$ are monic, $k$ is multiplied by a nonzero rational cube, and the leading coefficient of $s$ equals $-4/3$. A rational translation of $t$ removes the quadratic term of $s$. Thus $s=-4S/3$ for $S=t^3+pt+q$. The quadric and the monic leading coefficients now give

$$
V=S^2+uZ+vS+w,\qquad Z^3-S(S^2+uZ+vS+w)^2-LS^3=K,
$$

where $Z$ is a monic quintic, $L=16/27$, and $K$ is the rescaled nonzero target. We exclude the more general coefficient system with arbitrary $L,K\in\mathbb Q^\times$.

∎

## 4. A coefficient obstruction at eleven

**Proposition 4.1.** The polynomial equation in Lemma 3.1 has no solution in its stated parameters over $\mathbb Q$.

**Proof.**

Put $F(Z)=Z^3-S(S^2+uZ+vS+w)^2$. Starting at $Z=t^5$, for $j=4,3,2,1,0$ replace $Z$ by

$$
Z-\tfrac13[t^{10+j}]F(Z)\,t^j.
$$

The leading term of $3Z^2$ is $3t^{10}$, and the derivative of the subtracted square term with respect to $Z$ has degree at most nine. Higher powers of the correction have smaller degree. Each step therefore kills the indicated coefficient without disturbing any earlier one. Any quintic solution must be this unique $Z$. Put $L=[t^9]F(Z)$ and write

$$
F(Z)-LS^3=K+\sum_{j=1}^8 E_jt^j.
$$

These equations define explicit polynomials $E_j,L,K$ in $\mathbb Q[p,q,u,v,w]$. We need every $E_j=0$ and $LK\ne0$.

**When $u=0$.** Direct coefficient comparison gives $E_8=p^2(5q+2v)/9$. On substituting $v=-5q/2$, one gets $E_5=-p^5/81$. Together these force $p=0$. Now $q\mid K$ as a polynomial, so $q\ne0$. With $A=v/q$ and $B=w/q^2$, the equations $E_3=E_6=0$ become

$$
(B+2A)^2=-4A,\qquad
5+33A+24A^2-4A^3+27AB=0.
$$

Set $r=(B+2A)/2$, giving $A=-r^2$ and $B=2r+2r^2$. Substitution gives

$$
(r+1)^2(4r^4-8r^3-18r^2-10r+5)=0,\qquad
L/q^2=\frac{(r+1)^2(r^2-2r-5)}{3}.
$$

The first factor would force $L=0$. The quartic has no root modulo 11 and its leading coefficient is a unit there, which excludes a rational root.

**When $u\ne0$.** Replace $t$ by $ut$ and divide $S,Z,V$ by $u^3,u^5,u^6$ respectively. This sets the new coefficient of $Z$ in $V$ to one and replaces $L,K$ by $L/u^6,K/u^{15}$. Use the new parameters below. Let $I=(E_1,\ldots,E_8,u-1)$ in $\mathbb Q[p,q,u,v,w]$. The following ideal membership is an exact rational calculation,

$$
LK\,H(3p)\ \in I.
$$

The coefficients of $H(T)$, from the constant to the leading term, are

~~~text
-201152, -8039232, -51243200, -119980256, 95862168,
925574008, 1663740124, 647482452, -2521809887, -5068009126,
-5374929108, -3196868383, -856255034, 730336986, 1015106596,
616513495, 186023229, 16087645, -1358636, -726375, 15625.
~~~

The verifier constructs $I$ from ordinary multiplication in the polynomial ring and checks that $LK\,H(3p)$ has zero remainder modulo a Gröbner basis of $I$. A second check substitutes $w=E_8(p,q,1,v,0)/2$, since $E_8(p,q,1,v,w)=E_8(p,q,1,v,0)-2w$. After that substitution, polynomial multiples of just $E_6,E_4,E_3$ add up to $LK\,H(3p)$. The verifier calculates the three multipliers over $\mathbb Q$ and checks their sum by direct polynomial expansion, clearing rational denominators. The discovery calculation obtained $H(3p)$ by eliminating $q,u,v,w$ after saturation by $LK$. The accompanying file anc/verify.py implements both checks in SageMath.

Since $LK\ne0$, the rational number $3p$ would be a root of $H$. Its reduced denominator would divide $15625=5^6$ by the rational-root theorem. But the values of $H$ modulo 11 at $0,1,\ldots,10$ are, in order,

$$
5,\ 7,\ 9,\ 4,\ 6,\ 4,\ 6,\ 2,\ 10,\ 1,\ 6.
$$

This contradiction rules out the normalized coefficient system in the second case as well.

∎

## 5. The next possible degree

The two families in the introduction give a parametrization for every cube and every twice-cube. Outside those classes, Lemma 2.1 leaves only $(d,a,e)=(6,3,5)$ up to degree eight. Lemma 3.1 and Proposition 4.1 exclude it. This proves Theorem 1.1.

At degree nine there are exactly two remaining degree patterns, $(d,a,e)=(9,3,7)$ and $(9,6,8)$. Their pair sums of degree three or six still factor into irreducibles of degrees divisible by three. Deciding whether either pattern occurs would address the next case of the polynomial conjecture.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. L. J. Mordell, [On sums of three cubes](https://doi.org/10.1112/jlms/s1-17.3.139), J. London Math. Soc. 17 (1942), 139–144.

2. A. Avagyan and G. Dallakyan, [A new method in the problem of three cubes](https://doi.org/10.13189/ujcmj.2017.050301), Universal J. Comput. Math. 5 (2017), 45–56.

3. A. R. Booker and A. V. Sutherland, [On a question of Mordell](https://doi.org/10.1073/pnas.2022377118), Proc. Natl. Acad. Sci. USA 118 (2021), e2022377118.

4. B. Segre, [A note on arithmetical properties of cubic surfaces](https://doi.org/10.1112/jlms/s1-18.1.24), J. London Math. Soc. 18 (1943), 24–31.

5. T. Browning and F. Wilsch, [Integral points on cubic surfaces: heuristics and numerics](https://doi.org/10.1007/s00029-025-01074-1), Selecta Math. (N.S.) 31 (2025), Paper No. 81.
