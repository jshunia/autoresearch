# A second Frey representation for the quartic–cubic family

Here is an explicit construction and an obstruction to using it by point
counts alone. This is a reduction, **not** an exclusion of the last
three curves in [quartic.md](quartic.md). The construction is related to
the predicted triangle-group approach in [Mocanu, Pacetti and Villagra
Torcomian, Remark 5.1](https://arxiv.org/abs/2612.18507).
The argument below does not assume an identification with a hypergeometric
motive.

## Curve and real multiplication

Write $a=X$, $b=Y$, $r=a^4+b^3\ne0$ and assume $ab\ne0$. Set
$$
 h(x)=x^3+3bx+2a^2,\quad f(x)=-h(-x),\quad
 C:\quad (y^2+2a)^2=h(x),\qquad E:\quad w^2=h(x).
$$
The natural projective plane quartic is smooth of genus three.
Indeed at infinity the $z$ partial derivative at $[1:0:0]$ is
a unit, and an affine singularity would give a repeated root of $h$
or $f$. Both cubics have discriminant $-108r$.
The quotient $\pi:C\to E$ by $\iota:(x,y)\mapsto(x,-y)$ is branched
at the three zeros of $w-2a$ and infinity. This $E$ is the $-1$ twist
of the elliptic Frey curve in [quartic.md](quartic.md).

Let $A$ be the Prym, the connected kernel of $\pi_*:J_C\to E$.
It has dimension two. The pullback $\pi^*:E\to J_C$ is injective.
Indeed any nontrivial kernel would give an étale double cover of $E$
through which $C$ factors, impossible by ramification. Duality gives
connectedness of the norm kernel, so $A\cap\pi^*E=\pi^*E[2]$.

Over $K=\mathbf Q(\sqrt2)$ take the correspondence $R$
$$
       z^2=-4a-y^2,\qquad (x,y)\longmapsto
             \left(-x,\frac{y+z}{\sqrt2}\right).
$$
One uses both choices of $z$. The square of the output ordinate
plus $2a$ is $yz$, and $y^2z^2=h(-x)$. The correspondence is symmetric,
by the auxiliary ordinate $(y-z)/\sqrt2$ for the return map. These
identities on a dense open determine the maps on the Jacobian.
It commutes with $\iota$, kills $\pi^*E$ and preserves $A$.
For the middle assertion, add the correspondences on $y,-y$.
The resulting divisor consists of the full four-point fibre above
$-x$, hence moves in a fixed linear system.
The composite on $y$ gives $y,y,z,-z$ with first coordinate $x$.
The last two points form a fibre of $\pi$, so the square on $A$ is
$[2]$. Thus $R$ is a self-adjoint real multiplication by $\sqrt2$
on $A$, and its conjugate is $-R$. It has degree four since
$R^2=[2]$ on this surface. We obtain a Galois-equivariant identification
$$
                         A[R]=\pi^*E[2].                    \tag{1}
$$

For a coefficient prime $\lambda\mid\ell$ of $K$, let $W_\lambda$
be the corresponding two-dimensional Tate representation of $G_K$.
The Tate module is free of rank two over $\mathcal O_K\otimes\mathbf Z_\ell$.
This follows by comparison with Betti homology and torsion-freeness over
the local rings. The determinant is cyclotomic, by self-adjointness and
the restricted polarization. After extending scalars, the four-dimensional
representation of $G_{\mathbf Q}$ is induced from either eigenspace
over $G_K$, since the other coset interchanges them. In particular
the conductor exponents on restriction to the two-dimensional factors
must be computed over the correct ground field.

## Conductors in the three surviving cases

Assume now $r=Z^p$, $\gcd(a,b)=1$ and the rows for 864a, b or c
in the table at the end of [quartic.md](quartic.md), $p\ge17$ prime.
In particular $6\nmid r$ and in fact $\gcd(6,r)=1$.

* At every prime $q\ge5$ of good reduction of $E$ the same smooth
  model works for $C$. At $q\ge5$ dividing $r$ the plane quartic has
  three ordinary double points over the algebraic closure. One occurs
  at $y=0$ and the double root of $f$, the other two at $y^2=-2a$
  and the double root of $h$. The quadratic terms at these points
  are nondegenerate. The curve is geometrically irreducible since
  on the normalization of the irreducible nodal $E$, the function
  $w-2a$ has a simple zero at the simple root of $f$. The normalization
  of $C$ therefore has genus zero. The three node thicknesses are
  $v_q(r)$, since at any of the critical points the critical value
  has this valuation. Indeed $x^2=-b$ and
  $(bx-a^2)(bx+a^2)=-r$, with one factor a unit. The formal Morse
  lemma over the strict henselization, or its completion, gives
  the assertion. Thus $A$ is totally toric there. The monodromy
  pairing of the semistable Jacobian has all entries multiples
  of $p$ by the edge-length formula. In particular its $p$-torsion
  is unramified at $q\ne p$ by the semistable monodromy formula.
  This conclusion is inherited by $A[p]$.

* At $3$, take $\ell=2$. In [FNS, Tables 2 and 3 and
  §3](https://www.mathe2.uni-bayreuth.de/stoll/papers/genfermat-final.pdf)
  the cases have conductor exponent three and dicyclic inertia of
  order 12 for $E$. A quadratic twist at 3 leaves the wild action
  unchanged. On $E[2]$ the wild image still has order three,
  since the kernel of reduction is pro-2. A tame inertia element
  conjugating a generator to its inverse still does so. Hence the inertia
  image on $E[2]$ is $S_3$. The field $K$ is unramified at 3.
  By (1) wild inertia acts through the same order-three quotient
  on $W_{(\sqrt2)}$, since the congruence kernel is again pro-2.
  It has no fixed vectors, by the determinant. Its Swan conductor
  is exactly one, as for $E$, because the dimensions of fixed
  spaces agree on every positive ramification subgroup. The conductor
  exponent is therefore three.

  For clarity, the irreducibility implication also holds at odd
  $p\ge17$. On $A$ the wild generator has trace $-2$ and its conjugate
  by the tame element is its inverse, as just proved at $\ell=2$.
  These are independent of the auxiliary coefficient prime. For instance
  the wild group acts through the finite part on the semistable
  reduction, and its action is faithful on the graded pieces once
  one passes to the image, since unipotent elements of finite order
  are trivial in characteristic zero. On these pieces the traces
  are independent of $\ell$ by the torus lattice and the characteristic
  polynomial of an endomorphism of an abelian variety. Equivalently
  one may use independence of the inertial character. At $p$
  the wild element consequently has order three with no invariants.
  The determinant on each factor forces one copy of each primitive
  cube root. The tame element interchanges the two lines, so the
  residual representation is absolutely irreducible, even on
  $G_{K(\zeta_p)}$ because this extension is unramified at 3.

### Dyadic exponent

Over $\mathbf Q_2$ the conductor exponents of $(J_C,E,A)$ are
$(19,5,14)$ for 864a and $(22,6,16)$ for 864b and c.
Consequently the exponent of $W_\lambda$ over $K$ at $\sqrt2$
is **8** for 864a and **10** for the other two.
Indeed the local induction formula adds $2v_2(D_K)=6$.

Here are the discriminant and resolution details. Use the plane
equation $F=x^3+3bx-y^4-4ay^2-2a^2$. The special fibre is
geometrically irreducible, rational and unibranch at its one cusp,
as is also seen from the parametrization
$x=t^4,y=t^3+\bar b t$. Infinity is smooth. The Deligne discriminant
valuation is 22. One calculation uses the local intersection length
of $F,F_x,F_y$ on the affine chart. The factor 4 of $F_y$ contributes
$2\cdot 8$ since $F_x=3(x^2+b)$ and $F$ is monic up to sign in $y$.
The remaining $y(y^2+2a)$ gives the norm of the critical values
on this rank-six algebra. The two values in each of the three
pairs have product equal up to sign to $4r$, of valuation two.
The critical scheme is supported at the single special cusp.
Equivalently the primitive ternary quartic discriminant is the
resultant of the three homogeneous partials divided by $4^7$ up to
sign. The factor of the homogenizing variable in the $x$ partial gives
$4^3$, the other factor gives $4^6$ from the $y$ partial and $4^6$
from Euler's identity at the six critical points, times the product
of the critical values and a 2-adic unit. This gives the same 22.
For the plane cubic $E$ the discriminant has valuation 6.

We use the plane discriminant comparison in
[Eriksson, *Discriminants and Artin conductors*](https://arxiv.org/abs/1106.3096)
with the [correction to Theorem 1.4](https://doi.org/10.1515/crelle-2024-0059).
The models here are normal, by the isolated singularities and
the hypersurface property. For the plane discriminant identification,
one may also work over the universal integral space of plane forms.
On the open set of smooth curves the Deligne isomorphism has no zero
or pole, so no vertical divisor occurs since smooth forms exist
in each characteristic. Over characteristic zero the irreducible
discriminant divisor has multiplicity one by a transverse one-node
degeneration. Thus the Deligne divisor agrees with the primitive
discriminant, and pullback gives the indicated valuations.

For $b$ even ($a$ odd), evaluating at the cusp $x=y=0$ gives
$-2a^2$ of valuation one. For $b\equiv3\bmod4$ ($a$ even), at
$x=1,y=0$ the value $1+3b-2a^2$ also has valuation one.
In both cases the total space is regular. The same applies to
the elliptic quotient, with constant term of the opposite sign.
For $b\equiv1\bmod4$ ($a$ even), write $u=x-1$ and $t=2$.
The tangent cone in the ambient regular local ring has equation
$$
                U^2+T U+\bar c T^2=0,\qquad
                              c=(1+3b-2a^2)/4.
$$
It consists of two lines over the algebraic closure. After blowing up,
only the vertex can be singular. In the $y$ chart put $u=yv,t=yw$,
so that $2=yw$. Dividing by $y^2$ gives
$$
     yv^3+3v^2+\tfrac{3(1+b)}2 wv+c w^2-y^2-4a=0 .
$$
Its tangent conic at the origin is smooth, since the cross term
has odd coefficient and $4a$ has order at least six in this chart.
Blowing up once more resolves the singularity. The exceptional
curves are three rational curves in a chain. Each blowup is
crepant by adjunction at a double point, so each exceptional curve
has self-intersection $-2$. This is a rational double point of
type $A_3$. In the elliptic quotient the first tangent conic already
has the additional term $-W^2$, so it is smooth and there is just
one exceptional $(-2)$ curve.

The corrections to the discriminant valuation are accordingly
zero in the regular cases, and three and one in the two respective
double-point cases. In each case the original special fibre has
Euler characteristic two and the regular special fibre has no
first étale cohomology. Indeed the unique branch meets the
exceptional tree at a single point. The inertia invariants in
$H^1$ therefore vanish by local invariant cycles for a regular
curve model (equivalently the Picard description of the Néron
model). This gives the claimed conductor exponents by the corrected
discriminant formula and additivity under isogeny.

## The obstruction to a simple simultaneous sieve

For every auxiliary $q>3$, there are inputs with exactly the
required signed elliptic trace **at every such prime at once**.
They are integral outside the prime set $\{2,3\}$ with $r$ a unit
there. In the table $F$ is the elliptic Frey curve with constant
term $-2a^2$.

| Comparison | $(a,b)$ | $r$ | $F$ |
|---|---|---|---|
| 864a | $(9,-9)$ | $2^3 3^6$ | 864a1 twisted by $-3$ |
| 864b | $(9,-18)$ | $3^6$ | 864b1 twisted by $-6$, after scaling by 2 |
| 864c | $(1,2)$ | $3^2$ | 864c1 twisted by $2$, after scaling by 2 |

The scale for 864b in the $x$ variable is 4 and for 864c it is
also 4. In the first case one divides the short coefficients
by $2^4,2^6$ to get $-54,-162$ and in the second to get $6,-2$.
In particular, for any $q>3$ with $p\nmid(q-1)$ even the $p$th
power condition on $r$ is vacuous. Adding the point counts of
$C$ at those auxiliary primes cannot distinguish a possible
comparison with the actual Prym of the same table entry.
All three pairs fail the required global equation for $p\ge17$.

This does **not** prove that these Pryms must occur at the
lowered level. The conductors proved above concern the genuine
input rows. Numerical functional-equation experiments on the
three table entries suggest the same exponents for their Pryms,
but that experiment is not used as a proof. Two possible ways
past the obstruction are a local type test finer than the conductor
and a global comparison theorem. Modularity alone leaves this
distinction unresolved.

