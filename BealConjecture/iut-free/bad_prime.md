# A bad-prime test on the cubic–quartic CM comparison

## Claim

Let $p>23$ be prime, $p\equiv2\bmod3$. Put $k=\mathbf Q(\sqrt{-3})$,
$E_0:y^2=x^3-2$, and let $E/\mathbf Q$ have the same projective
representation on $p$-lines as $E_0$, with a Galois-equivariant
identification. Suppose that over an unramified extension at $p$ it
has a model
$$
                E_u:y^2=x^3+ux-2,\qquad 0\ne u\in p^2\mathcal O .
$$
Assume the opposite-character logarithm identity (1) below for the
CM orbit of conductor $3p$ and the orbit of $E$. Then these data are
impossible.

This excludes **all depths $v_p(Y)\ge2$** in the handoff's $j=0$
comparison for $X^4+Y^3=Z^m$ with $XYZ\ne0$, $|Z|>1$, pairwise
coprime signed integers and $p\mid m$. The Frey equation is
$y^2=x^3+3Yx-2X^2$. When $p\mid Y$ one scales by a sixth root of
the unit $X^2$. The comparison applies in particular at
$p\equiv17\bmod24$, $p\ge41$. No condition on class groups,
support of $Z$ or Hecke residue degrees enters the local calculation.

This is a paper argument. The Diophantine application uses the
handoff's global arguments in addition to the local result.
The depth hypothesis is important because the logarithm has a term
with denominator $p$.

## 1. The global identity used here

Take $H\subset E_0[3]$ with nonzero points $(2,\pm\sqrt6)$ and
$E_1=E_0/H$. Set
$$
 s_0=0,\qquad s_1=j(E_1)=-12288000,\qquad s_2=54000 .
$$
The last is the invariant of any degree-two quotient of $E_0$.
These follow for instance by Vélu's formulas. Let
$F=H_{3p}$ be the ring class field over $k$. Its cyclic group $G$
over $k$ has order $n=p+1$. Inertia at $p$ surjects onto $G$, by
class field theory. Indeed the order at 3 contributes a factor of
order three removed by the global units, leaving the full quotient
$\mathbf F_{p^2}^\times/\mathbf F_p^\times$ at $p$. Mark all
$p$-lines on $E_0$, using a complex-conjugation-invariant initial
line. Transport the lines to $E_1$ by the 3-isogeny and to $E$ by
the comparison. Index the resulting $X_0(p)$ points $P_i,Q_i$ by
$i\in G$, and map them into $J_0(p)$ by subtracting infinity.

For a character $\chi$ of $G$, denote by $P[\chi]$ the following
logarithmic functional on regular differentials in characteristic zero,
with a fixed embedding above $p$:
$$
    P[\chi](f)=\frac1n\sum_{i\in G}\chi(i)^{-1}
                         \langle\log_J P_i,f\rangle .
$$
Define $Q[\chi]$ similarly. Use the cuspidal Hecke algebra to multiply
functionals, identifying $T$ with $f\mapsto a_1(Tf)$. We use
$$
           P[\chi^{-1}] Q[\chi]=P[\chi] Q[\chi^{-1}].       \tag{1}
$$
This is the conclusion of *technical/A-opposite-characters.md*,
§4, in the supplied research bundle. Only a character of exact order
$n$ is needed here. In a simple newform quotient the nonzero CM
projection generates its character space by the handoff's
auxiliary-prime Kummer argument. Complex conjugation acts on points
and fixes scalar coefficients. It takes the two projections at
$\chi$ to those at $\chi^{-1}$ with the same ratio. If the CM
projection vanishes both CM projections vanish. Applying the abelian
logarithm gives (1) in every factor, hence in the rational Hecke
algebra extended to $\mathbf C_p$. This implication allows a bad
prime for the fixed logarithm embedding.

## 2. The reduction of the Hecke pairing

Work over the integers of a sufficiently large unramified extension at
$p$, enlarging scalars when taking logarithms. Use the Deligne–Rapoport
model and its relative dualizing sheaf. For the two-component
description see [the Gross–Zagier seminar notes on level $p$](https://public.websites.umich.edu/~asnowden/seminar/2014/gz/L08.pdf)
and [Ribet–Stein, §12.6](https://www.wstein.org/books/ribet-stein/main.pdf).
On the moduli stack the total space is regular, with the two branches
meeting transversely. On a chart with a further prime-to-$p$ marking
there is a local equation $xy=p$ at each node. One branch is the
graph of Frobenius and the other its transpose. Forgetting the extra
marking divides locally by the effective automorphisms. At a supersingular
invariant $s$ put $w_s=\#\operatorname{Aut}(s)/2$.

Let $S$ be the integral dualizing differentials. On either component
of the coarse special fibre they reduce to rational differentials on
the $j$-line with at worst simple poles at the supersingular invariants
$\Sigma$. Use the component where the **target** of the isogeny is
the coordinate and the source is its Frobenius. Put $r_s(f)$ equal
to the residue on that component at target $s$. Then
$$
 S/pS=\left\{(r_s)_{s\in\Sigma}:\ \sum_s r_s=0\right\}.       \tag{2}
$$
Indeed the other component has opposite residues under the node
identification. Both components have genus zero and the residue
description of dualizing differentials gives (2), with base change
by duality for the proper flat curve. Resolving a thick node inserts
only a chain of projective lines and preserves this description.
The residue on the marked chart is $w_s r_s$ by tame pullback.

The integral Hecke algebra $\mathbb T$ acts on $S$ by the prime-to-$p$
correspondences and $U_p=-W_p$, since there are no old forms from
level one. The $q$-coefficient pairing is perfect integrally. Indeed
on reduction the $q$-expansion at infinity determines the differential
on one component and then on the other by (2). The maps
$a_m=a_1\circ T_m$ therefore span the full integral dual by Nakayama.
The Hecke action is faithful and the rational pairing is perfect, so
this gives the identification without residual semisimplicity.


On (2) use the pairing
$$
          (f,g)=\sum_{s\in\Sigma} w_s r_s(f)r_s(g).
$$
It is perfect because $\sum 1/w_s=(p-1)/12\not\equiv0\bmod p$
by the supersingular mass formula. It is Hecke self-adjoint. In fact
for a prime $l\ne p$, on the marked chart $T_l$ sums the pullbacks of
the differential along the $l+1$ isogenies. They give isomorphisms of
formal deformation spaces since their degrees are units. Thus
$$
           w_s r_s(T_l f)=\sum_{C,\ |C|=l}w_{s_C}r_{s_C}(f)
$$
with $s_C$ the quotient invariant. If $b_{st}$ is the number of
kernels from $s$ to $t$, then $b_{st}w_t=b_{ts}w_s$ by counting
isogenies and dualizing. This proves self-adjointness. Fricke swaps
components and acts on residues by minus Frobenius, an isometry
of order two.

Write $R^\sharp$ for the vector representing a functional $R$ in
this pairing. Equivalently if $f_*$ represents $a_1$, then
$R^\sharp=T_R f_*$ where $T_R$ represents $R$ under the Hecke
identification. It follows that if $LR=0$ as a Hecke product, then
$$
             L(T R^\sharp)=0 \quad\text{for every }T\in\mathbb T .
                                                               \tag{3}
$$
In particular $(T_2-3)r_0=r_{s_2}-3r_0$ since $w_0=3,w_{s_2}=1$.
Consequently $(T_2-3)r_0^\sharp$ has residues $+1$ at $s_2$, $-1$
at zero, and zero elsewhere. On the chosen component it is
$$
                   f_2=d\log\frac{j-s_2}{j}.                \tag{4}
$$
All $s_0,s_1,s_2$ are supersingular, since $p$ is inert and the
isogenies have degrees prime to $p$. They are distinct, and $s_1,s_2$
avoid $1728$ for $p>23$, as is seen by factoring their differences.
In particular $f_2$ is regular and nonzero at $s_1$.

## 3. The marked annuli

Fix a prime-to-$p$ auxiliary marking locally on each source so that
we can work on schemes without changing its $p+1$ lines. Lift the
marking over an unramified extension. Use a framed source parameter
$v$ at the supersingular point, chosen to be $u$ for the family
$E_u$ and $j-s_1$ at $E_1$. The former is a parameter since it
varies the coefficient of $x$ in a short equation with constant
coefficient fixed to a unit. Write $x,y$ for node parameters such
that $xy=p$ and $y=0$ is the chosen component in §2. We can choose
$x$ on that component to be the target parameter whose $p$th power
is the restriction of $v$. Lifting its unit factor and changing $y$
inversely preserves $xy=p$. Then
$$
        v=A(x)+y B(y),\qquad A(x)\equiv x^p\bmod p,\qquad
        B(0)\in\mathcal O^\times .                           \tag{5}
$$
Here a constant in $p\mathcal O$ is included in $A$. This follows
by reducing mixed terms via $xy=p$, using the source maps on the
two components. All coefficients are integral and unramified.

Take $\varpi^n=p$, and write $x=\varpi z$. For $v\in p\mathcal O$
divide (5) by $\varpi^p$ to get
$$
         z^p+B(0)/z=0\bmod\varpi .
$$
These are $n$ simple nonzero roots after unramified extension, so the
solutions lift to the $n$ points of the source fibre, by Hensel.
In particular the line field locally, over the maximal unramified
extension, is generated by $\varpi$. Choose the faithful character
$\chi(i)=i(\varpi)/\varpi$ using inertia. The two systems of points
have the **same** inertia character since they are indexed using
the Galois-equivariant comparison. In either system
$$
                  x_i=\varpi b\chi(i)(1+O(\varpi)),          \tag{6}
$$
where $b$ is a unit of the unramified extension, different for the
two systems if necessary. Here and below $O(\varpi^a)$ means
valuation at least $a/n$, with $v_p(p)=1$. We can and do take $b$
to be Teichmüller.

A form $f\in S$ pulls back on the annulus to
$$
        \left(r+\sum_{a\ge1} c_a x^a+\sum_{a\ge1} d_a y^a\right)
              \frac{dx}{x}                                 \tag{7}
$$
with integral unramified coefficients, and
$\bar r=w_s r_s(f)$. This uses the generator $dx/x$ of the relative
dualizing sheaf on the node chart, and tame pullback on passing
from the coarse space to the chart. Differences of abelian logarithms
for points of the same absolute value of $x$ are computed by
termwise primitives in (7), using a branch of $\log x$. Indeed
[Katz–Rabinoff–Zureick-Brown, Proposition 3.29](https://arxiv.org/abs/1504.00694)
gives equality of abelian and Berkovich–Coleman differences at equal
valuation on an annulus. One may apply this on the marked curve with
the pullback forms, and then use functoriality. In particular
constants independent of $i$ disappear in each nontrivial character.

## 4. The CM factor

In (7) at $E_1$ the log differences have order at least $-1/n$.
Indeed $x^a/a$ has order $a/n-v_p(a)$ and $y^a/a$ has order
$pa/n-v_p(a)$. The only term of negative order among these is
$x^p/p$. To see this for arbitrary $a$ take $a\ge p^e$ if
$v_p(a)=e\ge1$, and note that $p^e-en>0$ for $e\ge2$. The
logarithm of $1+O(\varpi)$ has the same lower bound by its series.
Remove the common logarithm of $\varpi b$ in (6) and use vanishing
of the logarithms of roots of unity. Hence $\varpi P[\chi^{\pm1}]$
are integral on $S$. Set $L=\overline{\varpi P[\chi^{-1}]}$.

For any lift of $f_2$ in (4) we have $p\mid r$ at $E_1$, so
the log term gives zero in $L(f_2)$. The $x^p/p$ term gives
$$
                      L(f_2)=\bar b^p\bar c_p               \tag{8}
$$
by (6), since $\chi^p=\chi^{-1}$. To see $\bar c_p\ne0$, choose
$x$ on the special component at $s_1$ to be $j-s_1$ as above.
The coefficient of $x^{p-1}dx$ in (4) is
$(s_1-s_2)^{-p}-s_1^{-p}$, which is nonzero. Thus (3) with
$R=r_0$ and $T=T_2-3$ proves
$$
                           L r_0\ne0.                       \tag{9}
$$


## 5. The variable factor

Use the annulus above $s_0$. For each $x_i$ at $u$ let $x_i^0$
denote the root at $u=0$ with the same leading coefficient in (6).
Call the corresponding points $Q_i^0$. Multiplication by a primitive
cube root of unity on $E_0$ commutes with inertia, has no fixed
$p$-line since $p$ is inert, and identifies the corresponding
points on $X_0(p)$. In the cyclic regular permutation action of
inertia it therefore acts by a translation of order three. Both
faithful projections of the array $\log Q_i^0$ vanish.

Write $d=v_p(u)\ge2$, $m_0=n(d-1)+1$. For the variation in (5), the
linear coefficient in the scaled equation with variable $z$ is
$-B(0)/z^2$ modulo $\varpi$. The change of right side in that
equation is $u/\varpi^p$, of order $m_0/n$. It follows from
the simple-root expansion that
$$
      \frac{x_i-x_i^0}{x_i^0}
       \equiv -\frac{u}{\varpi^p}\frac{b\chi(i)}{B(0)}
                     \pmod{\varpi^{m_0+1}}.                 \tag{10}
$$
The ratio $(x_i-x_i^0)/x_i^0$ has valuation greater than $1/(p-1)$.
Hence the logarithm has that same first term, with the remainder
zero at the stated precision. The differences of the primitives
of every nonconstant term in (7) also vanish at that precision.
For example $( (1+\epsilon)^a-1)/a$ has valuation at least
$v_p(\epsilon)$ for nonzero integral $a$ of either sign, by the
exponential and logarithm series in this range. It is then multiplied
by at least one positive power of $x_i^0$ or $y_i^0$.

Subtract the reference points in both character sums. By (10)
and (7), $\varpi^{-m_0}Q[\chi]$ is integral with reduction a nonzero
scalar times $3r_0$, whereas $\varpi^{-m_0}Q[\chi^{-1}]$ reduces to
zero by character orthogonality. Multiply (1) by
$\varpi^{1-m_0}$ and reduce. The right side vanishes and the left
side is nonzero by (9), a contradiction.

At $d=1$ the change in (10) has valuation $1/n$. The $p$th term
of the logarithm may then have valuation $-1/n$. The last reduction
does not cover this case.

