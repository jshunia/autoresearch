# A direct height bound from two Witt coordinates

## Statement and scope

Write $T_0(x)=x$ and $T_{j+1}(x)=2^{T_j(x)}$.
Let $a_i=x_i^{e_i}$ be positive integer powers, $e_i\ge2$,
$a_1+a_2=a_3=c$, $\gcd(a_1,a_2)=1$, and $\sum 1/e_i<1$.
The following argument gives

$$
   c < T_3(53) .
$$

More precisely, $\log_2 c<2^b$, with $b=8\,954\,244\,666\,523\,370$ in general
and $b=8\,046\,352\,783\,807\,108$ if all $e_i\ge3$.
The latter includes every primitive Beal candidate after the diagonal
$(3,3,3)$, which follows from Fermat's last theorem. If all bases exceed
one, every original exponent is then below $2^b$. A unit base in Beal
is excluded by the theorem of Mihăilescu on consecutive powers
(the larger value 9 cannot be a power of exponent at least three)
or by $1+1=2$. In the more general assertion the bound concerns the
powered values, including when some bases are one.

This is a **paper deduction using a specific internal theorem** from
the Alpöge–Anonymous–Claude Lean release. The specialization is in
[HeightInterface.lean](HeightInterface.lean). The polynomial construction and
the numerical application below are separate from that Lean check. No
Zhou bound, IUT, or generalized Fermat signature classification enters
the height argument. Even the smaller bound leaves an infeasible interval.
Already a loop to $2^b$ at $10^{18}$ steps per second would take
over $10^{2\,400\,000\,000\,000\,000}$ years. No absence of solutions
below the bound is inferred.

## Arithmetic input

Use [project 11 of the December 12 release](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html),
specifically `P.M51623`, theorem `w439130.w873140.w794403`.
The older bound at the end of the same file concerns arbitrary abc triples.
Here we apply the earlier theorem directly. I give the translation and
source identifiers to make the use of the renamed declarations checkable.

For $k\ge6$ let $B(k)$ denote `w761092 w257939 6 1 2 k` in
namespace `w439130.w873140`. We have six integral coordinates $z$,
one polynomial equation $\rho(z)=0$, three polynomial marks $u_i$
positive and pairwise coprime at $z$, and three integers $0\le g_i\le k$.
Take all four polynomials of degree at most $k$ with coefficients in
$\{0,1,-1\}$. Put $h(y)=\log\max(1,|y|)$ with natural logarithms.
Choose $J>0$, weights $\tau_l\le1/4$, $\beta\ge0$, and a nonzero integer $M$ with

$$
 h(z_l)\le\tau_lJ,\quad h(u_i(z))\le J/4,\quad h(M)\le kJ,\qquad
 \beta+1/k\le\sum_i g_i h(u_i(z))/J .
$$

For a prime $p>k$, $p\nmid M$, put $K=\overline{\mathbf F}_p$.
Give the two Witt slots of each variable weights $1,p$. The
$\tau$-degree uses these weights multiplied by $\tau_l$ for variable $l$.
Write $R=\rho(Z)$ via Witt arithmetic, and $U_i=u_i(Z_0)^{p g_i}$
via ordinary base polynomials.
Suppose that for **each** such prime there is a scalar polynomial $P$
of weight at most $kp$ and $\tau$-degree at most $\beta p$, nonzero
at the Witt images of the integers $z_l$. Require, separately for
each $i$, that $P$ is a sum of products

$$
  U_i A,\qquad R_0^j R_1^m A_{jm},\qquad
        p\le j+pm\le kp,
$$

with all multipliers of weight at most $kp$. Then $J<B(k)$.

Indeed, `w877623` in M09223 applies with $a=6,s=1,n=2$.
In `v285448` of M56484 the polynomials with unit coefficients meet
the coefficient condition for *any* value of the parameter $Q$.
The one-step space `null` in that file starts at zero.
Its degree subspaces are exactly the indicated support restrictions
divided by $p$ (M36453, `w269440`, `v957260`, `w271546`, `w360719`).
The image `w783971` is the span of the displayed discrepancy
monomials. M58801, `w199037`, uses the $p$th power of the base
slot at length two. The product of submodules is the span of products.
Thus the representations put $P$ in that space. If $J\ge B(k)$ the
theorem returns an allowed prime for which **every** member vanishes.
The input only needs evaluation at integer Witt vectors, so throughout
the construction it suffices to obtain nonvanishing for arbitrary
second slots above the specified bases.

## A linear contact polynomial

The next construction uses the approximation argument of
[the local Witt note, §4](../beal_witt_interpolation_and_exclusions.tex)
with a different degree and a polynomial linear in $\Delta$.
It uses the same length-two arithmetic as [OpenAI's abc manuscript, §3](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex).
The arithmetic comparison above replaces the remaining transfer to
height in this application.

For three integers $2\le d_i\le47$ put
$\mu_i=1-1/d_i$, $\gamma=1-\sum 1/d_i>0$ and
$r_i=\lceil\mu_i p\rceil$. Set
$D=p+\lceil\sum r_i/2\rceil$, so
$D/p\le 2+\gamma/2+2/p$. We use primes for which $\gamma p>2$
and $p>47$. For $X=(X_0,X_1)$, $Y=(Y_0,Y_1)$, let
$S=X_0+Y_0$ and

$$
 C_p(X_0,Y_0)=\frac{(X_0+Y_0)^p-X_0^p-Y_0^p}{p}\pmod p,\qquad
 \Delta=Y_0^pX_1-X_0^pY_1 .
$$

The division takes place over the integers first. We seek
$F=Q_0+Q_1\Delta$ with binary forms of degrees $D,D-2p$ such that

$$
 X_0^{r_1}Y_0^{r_2}\mid Q_0,\qquad
 S^{r_3}\mid Q_0+Y_0^p C_p Q_1. \tag{1}
$$

At every point with $X_0Y_0S\ne0$ one can choose $F$ nonzero there.
Here is the full rank argument. Set $Y_0=1$, $X_0=z-1$.
Now $C_p(z-1,1)=\Lambda(z)=-\sum_{i=1}^{p-1}z^i/i$.
Put

$$
 m=D-r_1-r_2-1,\quad l=D-2p,\quad N=r_3-1,\quad \kappa=p-r_1 .
$$

With $Q_0(z-1,1)=(z-1)^{r_1}zP(z)$, $Q_1(z-1,1)=Q(z)$,
condition (1) is equivalent, within these forms, to
$P+f Q=0\bmod z^N$ with
$f=(-1)^{r_1}(1-z)^\kappa\Lambda(z)/z$. Indeed
$(1-z)^p\equiv1\bmod z^N$. The degree box is $(m,l)$, since
homogenization supplies the factor $Y_0^{r_2}$. We have
$\kappa\ge1$, $l\ge0$, $m+1-\kappa-l=p-r_2\ge1$,
$0\le m<N\le p-1$ and $\delta=m+l-N=2D-2p-\sum r_i\ge0$.
For $m<N$ use $\sum r_i>D$.

The module of pairs has basis $(z^N,0),(-f\bmod z^N,1)$.
Use shifted degree $\max(\deg P-m,\deg Q-l)$, breaking ties by
column. Elementary polynomial row reductions give a basis with
distinct leading columns, since each cancellation reduces a leading
monomial. The two shifted degrees $d'\le d''$ sum to $-\delta$
by the determinant. Hence $d'\le0$ and its row has $Q\ne0$.
In that row set $A=(1-z)^\kappa Q$ and
$B=zP+(-1)^{r_1} A\Lambda$. The polynomial $B$ has order at least $N+1$.
Compute $B'A-BA'$ and divide by $(1-z)^{\kappa-1}$.
Using $\Lambda'=-(1-z^{p-1})/(1-z)$, we find that

$$
 (1-z)Q(P+zP')-zP\big((1-z)Q'-\kappa Q\big)
             -(-1)^{r_1}(1-z)^\kappa Q^2
$$

has order at least $N$. It cannot vanish identically, since otherwise
the derivative of $zP/A$ would be $(-1)^{r_1}/(1-z)$, which has
nonzero residue at 1. A rational derivative has zero residue in any
characteristic. Thus $N\le m+l+1+2d'$, giving
$d''\le\lfloor(1-\delta)/2\rfloor\le0$. Both rows fit the box and
their determinant is a nonzero constant times $z^N$. For $z\ne0,1$
the two coefficient pairs for $F$ are independent. Homogeneity
extends the result from $Y_0=1$ to every interior point.

## Putting the three contacts into the arithmetic theorem

Write $e_i=d_i v_i+b_i$, $v_i\ge1$, $0\le b_i<v_i$ as specified
below. Use the six variables $(G_i,V_i)$ evaluated at
$(x_i^{v_i},x_i^{b_i})$. Write $L_i=G_i^{d_i}V_i$, so
$L_i(z)=a_i$. Take $\rho=L_1+L_2-L_3$, $u_i=G_i$, $M=a_1a_2a_3$,
$H=\log c$, $J=4H$, $\tau_l=h(z_l)/J$.
All evaluations of marks are pairwise coprime. The three size
inequalities above follow from $a_i\le c$.

Use $X=L_1$, $Y=L_2$ in Witt arithmetic. Thus $T=X+Y=L_3+R$.
At an allowed prime apply (1) at these integer Witt coordinates,
where $p\nmid M$. For a positive integer $t$ use
$P=F(X,Y)^t$ and set

$$
 g_1=t(d_1-1),\quad g_2=t(d_2-1),\quad
 g_3=t(d_3-1)-d_3 .
$$

The first two base powers divide $P$ exactly. In fact
$(G^dV)_1=dG_0^{p(d-1)}G_1 V_0^p+G_0^{pd}V_1$ and
$d_i r_i\ge(d_i-1)p$. Both terms in $\Delta$ have each
block degree $p$.

For the third mark first treat $R$ as independent and use
$X=T-Y$. Witt addition gives
$\Delta=Y_0^pT_1-S^pY_1+Y_0^p C_p(X_0,Y_0)$.
By (1), in these coordinates
$F$ is of the form $T_0^{r_3}A+T_1 B$, with $A,B$ polynomials
(the $S^p$ term is absorbed in $A$). Write $d=d_3$.
After $T=L_3+R$, the coefficient of $R_0^j$ with no $R_1$,
for $0\le j<p$, has $G_{3,0}$-order at least
$(d-1)p-dj$. This follows for the first term by expansion, and for
the second from $T_1=(L_3)_1+R_1-C_p((L_3)_0,R_0)$, whose
carry term of $R_0$-degree $i$ has order at least $d(p-i)$.
The bound survives multiplication by polynomial coefficients.
For the $t$th power the bound is $t(d-1)p-dj\ge p g_3$
when $j<p$. Thus terms of discrepancy weight below $p$ all contain
$U_3$. All other terms supply the required high-weight discrepancy
representatives after resubstituting $R=\rho$.

To check the degree of every multiplier, give each slot of the
independent discrepancy weight $d_{\max}+1$ times its ordinary
weight, $d_{\max}=\max_i d_i$. Addition and negation preserve each
slot's weight and the two product slots are homogeneous separately
in each factor. All monomials in the expansion therefore have
weight at most $tD(d_{\max}+1)$, also after resubstitution.
Extracting factors and taking sums cannot increase this upper
bound. Below it is less than $kp$.

For the cost, every monomial of $F^t$ has total weight $tD$ and
block weights at least $t\mu_1p,t\mu_2p$. Substituting $L_i$
charges each unit of block degree exactly $\log a_i/J$.
We may therefore use

$$
 \beta=\frac{t}{J}\left[\frac Dp H-
               \sum_{i=1}^2\mu_i(H-\log a_i)\right].
$$

Here we need a common $\beta$ independent of the prime selected by
the arithmetic theorem. **Replace $D/p$ in this formula by
$2+\gamma/2+2/k$**. This only enlarges the nonnegative budget.
With $\theta_i=b_i/e_i$, the available gain times $J$ is at least

$$
 \sum_i g_i\log(x_i^{v_i})-\beta J
 \ \ge\ H\left[t\left(\frac{\gamma}{2}
                  -\sum_i\mu_i\theta_i-\frac2k\right)-1\right]. \tag{2}
$$

Indeed $d_i v_i/e_i=1-\theta_i$, and the one loss at the third
mark is $(1-\theta_3)H\le H$. No lower bound on either input's
size relative to the output is needed.

## Uniform choices and the numerical bound

In the Beal range use $k=2048$, $t=26$,
$v_i=\max(1,\lfloor e_i/12\rfloor)$ and
$d_i=\lfloor e_i/v_i\rfloor$. Thus $3\le d_i\le23$.
If $b_i>0$ then $d_i\ge12$ and $\theta_i<1/13$.
We have $\gamma/2-\sum\mu_i\theta_i\ge1/24$.
To see this, start with the reciprocal sum for $(3,3,4)$, assigning
4 to an index at least 4. If $b_i>0$, replacing even 4 by $d_i$
improves the half-gap by at least $(1/4-1/12)/2>1/13$.
The other replacements cannot hurt.

For all hyperbolic signatures use $k=5600$ and the analogous
division by 24, so $2\le d_i\le47$. If every $e_i<24$ use $t=90$.
Then $\gamma\ge1/42$ by sorting and considering the smallest
possible hyperbolic triple beginning with $(2,3)$, $(2,4)$,
$(2,j)$ for $j\ge5$, $(3,3)$, or larger entries. The minimum
is attained at $(2,3,7)$. In this case $d_{\max}\le23$.
If some $e_i\ge24$ use $t=46$. At every index with $e_i\ge24$
we have $d_i\ge24$ and $\theta_i<1/25$. With one such index the
other two reciprocals sum to at most $5/6$, since two 2's are
impossible. Hence the half-gap less the loss is at least
$(1-5/6-1/24)/2-1/25=9/400$. With two or three such indices
the respective lower bounds are $(1-1/2-2/24)/2-2/25$
and $(1-3/24)/2-3/25$, both larger.

In all three cases $\gamma p>2$ for $p>k$, $0\le g_i\le k$,
$t(d_{\max}+1)(5/2+2/k)<k$ and the bracket on the right
of (2) exceeds $4/k$. This gives the required $1/k$ gain after
division by $J$. The arithmetic input now implies $4\log c<B(k)$.

[height_bound.py](height_bound.py) evaluates upper bounds for the
bit lengths from the definitions in M09223, M67108, M12451,
M54950, M69332. It uses $\lfloor\log_2 m\rfloor+1$
for the bit length of positive integers, adds upper bounds for
products, and adds a spare bit for an increment. In particular it
does not round a floating point approximation to $B(k)$. It gives
$B(k)<2^b$ for the integers stated at the beginning. Since
$4\log 2>1$ and $b<2^{53}$, the claimed bounds follow.

For context, [Yao, *Routes to effective height bounds for the Beal conjecture*, v1](https://hexagonmath.org/pdf/2612.01748v1)
states $T_4(995)$ from the OpenAI approach and discusses a number
of conditional three-level bounds. The direct rational abc
statement in project 11 uses a multiplier $T_3(12n+90)$ at
$\varepsilon=1/(n+1)$. The present argument uses a different
intermediate statement from that same checked project.

