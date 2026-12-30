# The second case for two unequal prime exponents

## Proposed result

Let \(p>q\ge5\) be primes. Write
\[
   F=\mathbf Q(\zeta_p),\quad F_0=F^+,\quad
   L=F\mathbf Q(\zeta_q)^+,\quad M'=F_0(\zeta_q).
\]
If \(q\nmid h^-(L)\), then there are no primitive solutions in
nonzero signed integers to
\[
                  X^p+Y^p=Z^q,\qquad q\mid Z .
\]
Here \(h^-\) is the relative class number. There is no condition
on \(p\) modulo \(q\), on the order of \(q\) modulo \(p\), on
the divisibility of \(Z\) by \(p\), or on the class group of \(M'\).

This research proof extends [the calculation at five](cusp.md).
It is intended for scrutiny, especially the window calculation
and the descent of its first coefficient. The statement is a
paper argument with imported theorems. The finite computation in
[orbits.py](orbits.py) checks only the arithmetic at the end.
No IUT, height bound or modularity input is used. We follow
[Jaswal's comparison method](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf)
(J) for the geometric representation and use Lau's exact
classification and crystalline comparison as in [cusp.md](cusp.md).
Here the comparison is made at a different degeneration.

We include the changes to the local calculation in detail since
different orders of \(q\bmod p\) require different arguments. For
odd order the contradiction already uses the unramified component
of the variation. For even order a possible pole in an étale
Frobenius module must be allowed. In both cases computing the
coefficient of variation in a fixed normalization leads to finite
sums on \(\mathbf Z/p\), with no unknown crystalline periods.

## 1. Lifting the involution

Set \(h=(q-1)/2,\ f=\operatorname{ord}_p q\) and let \(g\) be
the order modulo signs, so \(g=f\) for odd \(f\) and \(g=f/2\)
otherwise. Write \(n=v_q Z\), \(N=(q-1)n\). We have
\(v_q(X+Y)=qn\) since the \(p\)-power map on
\(\mathbf F_q^\times\) is bijective and has unit derivative.

Use the Jacobian of
\[
  W^q=D_p(R,-XY)-X^p+Y^p,\qquad
  D_p(t+a/t,a)=t^p+(a/t)^p.
\]
Its Tate module is free of rank two over
\(O'=\mathcal O_{M'}\otimes\mathbf Z_q\), with semilinear
Galois action. See [two_primes.md](two_primes.md), §§1–2,
for the correspondences and compact-type reduction away from
\(p,q\). The arguments for these assertions there use only
coprimality and the exponent of \(Z\). Take
\(\Pi^{q-1}=-q\) in \(\mathbf Z_q[\zeta_q]\) with Galois
action by the Teichmüller character. In the reduction modulo
\(\Pi\) lift the involution \(\Delta_1:e_j\mapsto e_{-j}\),
where \(e_j\) is the branch class at
\(X\zeta_p^j-Y\zeta_p^{-j}\), with the common twist understood.

As in [cusp.md](cusp.md), §1, the obstructions to lifting
an invariant involution from level \(r\) to \(r+1\) belong to
two copies of \(H^1(\mathbf Q,V_r)\), where
\[
       V_r=\operatorname{Ind}_{G_{F_0}}^{G_{\mathbf Q}}
                     (\epsilon\omega^r).
\]
Here \(\epsilon\) cuts out \(F/F_0\) and \(\omega\) is the
mod-\(q\) cyclotomic character. This description works also
when \(q\mid p-1\). The odd module of the finite étale algebra
is the representation induced from \(\epsilon\), with dual
identified by the trace pairing. Shapiro followed by restriction
to \(L\) detects the classes since \([L:F_0]=q-1\). Their
restrictions are anti-invariant under inversion of \(\zeta_p\)
and are unramified off \(p,q\).

At \(p\) they vanish. If \(p\mid Z\) use [cusp.md](cusp.md),
§2 with \(v_p(X+Y)=qv_pZ-1\). After rescaling, the distinct
residual main coordinates are \(j^2\) and all pairs are
\(j,-j\). The two-point tails have genus \(h\); there are
\((p-1)/2\) of them. The projector onto the main part commutes
with the coefficient ring and the decomposition group. Its
involution gives precisely the required lift on the marked
classes, by the same multidegree calculation. When \(p\nmid Z\)
use instead the model of [two_primes.md](two_primes.md), §3.
In the coordinates there the smooth special curve is
\(w^q=v^p-v\). The involution
\((v,w)\mapsto(-v,-w)\) commutes with the descent actions
(residue Galois action and scalings of the two coordinates).
It interchanges the two translations in each real correspondence
and commutes with the deck map. It sends the marked classes at
\(j\) to those at \(-j\). Both constructions are integral
on the prime-to-\(p\) Tate module. Since \(V_r\) has no invariants
at \(p\), by the inertia element inverting \(\zeta_p\), every
global lift must agree there with the indicated local lift.

It follows that the obstructions vanish under either of the
following respective local conditions.

* For even \(r\), require unramifiedness over \(L\) above \(q\).
  The coefficients over \(L\) are trivial. The characters then
  factor through the minus class group.
* For odd \(r\), require the Kummer classes over \(L\) to have
  valuation divisible by \(q\) at each place above \(q\).
  Here \(\omega^r=\omega\) on \(G_L\). All finite valuations
  are then divisible by \(q\), so the minus class-group
  hypothesis makes the anti classes unit classes. They vanish
  since a unit divided by its conjugate is a root of unity
  and \(\mu_q\) is not contained in \(L\). This condition is
  automatic for even \(f\), when inversion fixes every prime
  over \(q\).

Both local conditions may be checked on the corresponding
components before Shapiro, extending from a completion of
\(L\) to one of \(F(\zeta_q)\) if convenient (degree two).
For the even assertion unramifiedness also descends through
that prime-to-\(q\) extension.

## 2. The two local specializations

Use \(k=\mathbf F_{q^g}\) and
\[
  \nu^{2(q-1)}=-q,\quad \lambda=\nu^2,\quad
  b=(1+q)^{1/q}-1,\quad B=W(k)[1/q](\nu,b).
\]
Here \(W(k)\) denotes the Witt ring. Then \(\lambda\) generates
the \(q\)-th cyclotomic extension locally; any choice compatible
with \(\Pi\) works. The absolute ramification index is
\(e=2q(q-1)\) by Eisenstein and coprimality. All \(q\)-th
roots of rational \(q\)-adic units are in \(B\) by the logarithm.
Put
\[
 \Omega=b^h/\nu^{q-2},\qquad D=b^q/\nu^{2(q-1)} .
\]
Then \(\Omega\) is a uniformizer. We have
\[
 \Omega^q=\nu D^h,\qquad
 \Omega^{2(q-1)}=bD^{q-2},\qquad
 \lambda/\Omega^{2q}\equiv1+\Omega^{2(q-1)}
                                   \pmod{\Omega^{2q}}.          \tag{2.1}
\]
Indeed \(D=-1+b+O(b^2)\), and the last ratio is \(D^{1-q}\).

With \(s^2=-XY,\ s\equiv X\bmod q\), introduce
\[
 w=(X/s)^p,\quad \delta=w+w^{-1}-2,\quad
 c=\delta/q^{2qn},\quad \gamma=q^n/\Omega^{2qN-q}.
\]
Here \(v_q(w-1)=qn\), so \(c\) is a unit and is a square in
\(\mathbf Z_q\), since \(w\equiv1\bmod q\).
Write \(c=\kappa^2\). Up to the common deck twist from \(s^p\),
which can be omitted for endomorphisms, the solution is in the family
\[
     W^q=D_p(x,1)-2-cd^{2q},\quad d=\gamma z,\quad
       R=\mathcal O_B[[z]],\qquad z=\Omega^{2qN-q}.            \tag{2.2}
\]
The comparison specialization is \(z=0\). The coefficient
\(\gamma\) is a unit times \(\nu\).

We record the needed details of the compact-type construction of
[cusp.md](cusp.md), §4. Let \(a_i=\zeta_p^i+\zeta_p^{-i}\),
\(1\le i\le(p-1)/2\). The critical neighborhoods at \(a_i\)
and \(-a_i\) have étale coordinates \(t_+\), \(t_-\) with
squares \(D_p(x,1)-2\), \(D_p(x,1)+2\), respectively. The
coefficients are units by the Dickson parametrization. At the
positive centers insert \(W=d^2W_+,\ t_+=d^q T\), giving
\(T^2=W_+^q+c\); at the attaching node
\(z_1z_2=d,\ W=z_1^2,\ W_+=z_2^{-2}\) and
\(t_+=z_1^q\sqrt{1+cz_2^{2q}}\). At each negative center and
on each positive tail use the second modification of that proof:
\[
       t^2=A^q-\alpha^q,\quad A=\alpha(1+\lambda y),
                    \qquad t=\nu^q x'.
\]
Here \((A,t)\) is \((W,t_-)\) or \((W_+,T)\) and
\(\alpha^q=-4-cd^{2q}\) or \(-c\). The binomial series is
integral since \(v_q(\gamma^{2q})=q/(q-1)\) and the coefficient
of order \(l\) in the \(1/q\) binomial series loses at most
\(lq/(q-1)\). The second attaching chart has thickness \(\nu\),
by factoring \(A^q-\alpha^q\) and taking square roots of the
two complementary disc coordinates as in [cusp.md](cusp.md).
The special equations are \(x'^2=\bar\alpha^q(y^q-y)\).
The normalizations glue as there. There are \(p-1\) components
of genus \(h\) at the closed point, also on the residue
characteristic divisor where \(d\) is still zero. This accounts
for the entire genus. On \(z=0\) in characteristic zero one
has the main component and the positive tails, again of compact
type. Thus the Jacobian is an abelian scheme with the indicated
endomorphisms. The specialization at zero is a product \(C,T_0\)
of the main Jacobian and the sum of the positive tail Jacobians,
each of coefficient rank one. Its corresponding involution
lifts the marking \(\Delta_1\) as in §1. In fact the finite branch
points are sections after adjoining \(\zeta_p\). In \(x=t+t^{-1}\)
one solves \(t^p+t^{-p}=2+cd^{2q}\) near 1 by taking a square
root of \(4+cd^{2q}\) and then a \(p\)-th root. Multiplication
by \(\zeta_p^i\) gives all labels. Their classes extend by
normality since they are sections of a finite flat group over
the fraction field. The labels on the solution and at zero
match by taking the square root with the appropriate sign.
Simultaneously negating the indices does not affect the involution.

The two factors after scaling by
\(\alpha_-^q=-4,\ \alpha_+^q=-c\) respectively descend to the
tame ring \(W(k)[\nu]\), including their real correspondences.
Their reduction and twists will be used separately. For
\(1\le j\le(p-1)/2\) put
\[
      m(j)=h-\lfloor qj/p\rfloor .
\]
Label the real embeddings by \(a_j\), the deck action on Lie
by \(\zeta_q^{-b}\). The tail Lie labels are \(q-b\) for
\(1\le b\le h\), one each. The core labels are obtained by
replacing \(q-b\) by \(b\) for \(h-m(j)< b\le h\).
This follows from the forms \(U_{j-1}(x/2)dx/W^b\) on the
main component for \(b\le h,\ j<bp/q\), and the polarization
for opposite labels, as in [cusp.md](cusp.md), §5. In particular
the fourth rather than the third tail label is retained in
the middle row at five. We call \(m(j)>0\) active.
Every orbit of multiplication by \(q\) modulo signs contains
an active label. Indeed the inactive interval on the full set of
residues \(j/p\) has center \(1/2\) and radius \(1/(2q)\).
Multiplication by \(q\) multiplies the distance to its center
by \(q\) while in that interval, and \(j/p\ne1/2\).

## 3. Matrix comparison over the local ring

We give the general-parameter version of [cusp.md](cusp.md),
§§6–8. We use the covariant windows and the references there,
in particular [Lau, Corollaries 6.7–6.8 and Proposition 7.1](https://msp.org/ant/2014/8-9/ant-v8-n9-p04-s.pdf).
Put \(\mathfrak S=W(k)[[v,z]]\), \(v\mapsto\Omega\),
with Frobenius \(\sigma(v)=v^q,\ \sigma(z)=z^q\).
Let \(E\) be the Eisenstein polynomial with constant term \(q\),
and \(Y(v)\) the representative of \(\lambda\) of degree below \(e\).
Give \(v,\Pi,q\) weights \(1,2q,e\), respectively. Use (2.1):
\[
        Y=v^{2q}(1+v^{2(q-1)})+O_{\rm wt}(4q).
\]
Over the factor for \(j\) the window
\(\Phi:Q\to Q^{(\sigma)}\) is free of rank two over
\(W(k)[\Pi][[v,z]]\), with \(\sigma\) fixing \(\Pi\) and carrying
labels \(j\) to \(qj\) modulo signs. As in [cusp.md](cusp.md),
§6, this follows first at zero from freeness over a discrete
valuation ring on the Dieudonné module, then by Nakayama.
Choose at \(z=0\) the matrix
\[
    \operatorname{diag}(a_j^* A_j,b_j^* B_j),
\quad A_j=\prod_{b\in C_j}(Y-r_b\Pi),\quad
      B_j=\prod_{b=h+1}^{2h}(Y-r_b\Pi),\qquad r_b=[-b]^{-1}.
                                                               \tag{3.1}
\]
Here \(C_j\) is the list of core labels, the brackets denote
Teichmüller lift and the two stars are units independent of \(v\).
Indeed each factor is distinguished up to a unit of degree \(2q\)
with the indicated embedding as quotient, and their product
is associated to \(E\). The Lie quotient therefore gives these
divisors; remove the remaining positive-order units by Frobenius
contraction. Lift these bases to the family. We may extend
the residue field and multiply each basis vector by a constant
unit without losing this form.

**Matrix estimates.** After substitution \(z=v^{2qN-q}\), a basis
change equal to the identity at \(v=0\) makes the matrix agree
with (3.1) in all weights below \(2q(N+h)\). In fact its
diagonal agrees through all weights below \(2q(N+h+1)\).
In this latter range, after dividing by \(a_j^*\), the 12 entry
in an active row is
\[
 C_j^*(1+\delta_j v^q+\beta v^{2(q-1)})
     \Pi\,\frac{A_j}{Y-r_h\Pi}Y^N.                             \tag{3.2}
\]
It is zero in this range for inactive rows; set \(C_j^*=0\)
there. Here \(C_j^*\) is a unit for every active \(j\);
\(\beta\in\mathbf F_q\) is common to all rows. We use arbitrary
constant lifts of the residue coefficients in (3.2).

To verify the estimates, the crystalline Frobenius in the basis
of \(Q^{(\sigma)}\) is \(\sigma(E\Phi^{-1})\), so this basis
is horizontal in \(z\) at zero. Its connection in \(v\) there
vanishes modulo \(v^{2q},q\). In the divided power computation
in [cusp.md](cusp.md), §6 replace \(5v^4\) by \(qv^{q-1}\).
The two transformed matrices \(\sigma(E\Phi^{-1}),\sigma\Phi\)
are multiples of \(\Pi^h\) in the quotient and \(\Pi^{2h}=0\)
there. For the derivative of the complementary product use
\(\sigma(Y')=0\) there. The derivation respects the quotient
since \(E,E'\) vanish, and \(\nu=\Omega^qD^{-h}\) reduces to
a constant times \(v^q\). Thus coefficients of tame sections,
after reduction, are constant plus a multiple of \(v^q\).
For a primitive eigenline this assertion applies to the unit
multiplying
\[
                  \prod_{a\ne b}(\Pi-[-a]\lambda),
\]
which reduces to \(\Pi^{q-2}\). It applies to its polarization
pairing with the opposite generator after dividing by
\(\lambda^{q-2}\), by the coefficient-of-\(\Pi^{q-2}\)
functional as in that proof.

The first derivative is from the separating nodes. There is no
within-component variation to first order: in the normalization
charts away from the attaching points the change starts in
\(d^{2q}\), and the principal part transported to first order
across a node is on the opposite component. Of the tail forms
\(dT/W_+^b\) only \(b=h+1\) has nonzero value at the attaching
point. Thus the only possible pairing involves it and the
\(b=h\) core form. In the primitive normalizations
\[
    \eta_j=\nu^{-q}\alpha_-^h U_{j-1}(x/2)\,dx/W^h,\qquad
    \eta_i'=\nu^{-q}\alpha_+^{h+1}dT/W_+^{h+1}
\]
their values have the factors
\(q\nu^{-q}\alpha_-^h\) and \(q\nu^{-q}\alpha_+^{h+1}\)
respectively, times tame units. These forms are primitive:
at the smooth inserted components the divided critical-coordinate
differential restricts to a unit times \(dx'\), and the
Chebyshev values are units. At generic points of the remaining
vertical components the differential before division is divisible
by \(q\) by implicit differentiation. Regularity on the horizontal
fiber and normality give integrality for the relative dualizing
sheaf. Their node pairing is therefore
\[
       \gamma \lambda^{q-2}\alpha_-^h\alpha_+^{h+1}
                          \ \cdot\text{a tame unit} ,
\]
using \(q^2/\nu^{2q}=\lambda^{q-2}\). Dividing by the above
polarization factor gives the graph derivative at Lie label \(h\).
Its unit part, aside from the common roots and \(\gamma\), is
constant plus a multiple of \(v^q\) to relative order \(2q\).
The opposite graph has the same valuation.

At a root of \(A_j\) the first derivative of the diagonal entry
vanishes by the absence of diagonal variation; when both
columns vanish at that root use constant rank zero of the Hodge
image there. At all roots except the indicated one the derivative
of the 12 entry also vanishes. At \(Y=r_h\Pi\) it is
\(b_j^* B_j\) times the graph derivative. Dividing first by
\(A_j/(Y-r_h\Pi)\) at the active rows leaves a multiple of
\(\Pi\) in this quotient. Lift that multiple from the ground
ring as in [cusp.md](cusp.md), §7. Multiplication by
\(v^{2qN-q}\) replaces \(\gamma\) by \((-1)^nY^N\)
to relative weight \(2q\). The common product of roots
\(\alpha_-^h\alpha_+^{h+1}\) is a Teichmüller unit times a
rational principal unit times a power of \(1+b\) times a
\(q\)-th root of unity. Thus to relative order \(2q\) it
contributes the term \(1+\beta v^{2(q-1)}\) after scaling.
This proves (3.2) up to multiples of the first diagonal entry;
the other row has the analogous multiples of the second entry.
All those multiples, including the diagonal variation, can
be removed by a basis change of order \(2qN-q\). Its Frobenius
transform has order at least \(q(2qN-q)\); the quadratic errors
have weight at least \(2(2qN-q)\). Both are at least
\(2q(N+h+1)\) since \(N\ge2h,\ h\ge2\).

## 4. Fixing the constants

The next identities are the reason for keeping track of the
marked family. In the residue field put
\[
 \rho_j=\overline{b_j^*/a_j^*},\quad C=\overline{C_j^*},\quad
       s_{ij}=\zeta_p^{ij}-\zeta_p^{-ij}.
\]
Extend the residue field to contain \(\zeta_p\) and
\(\iota^2=-1\). We may arrange
\[
       \rho_j=(-1)^{m(j)},\qquad
       C/\rho_j=K(-1)^{j-1}\,2m(j),\qquad
          K\ne0,\quad K^q=(-1)^h K .                           \tag{4.1}
\]
All constants involving roots in residue characteristic use the
same choices throughout.

To prove this, in the critical parameters choose first derivatives
\(p/s_{i1}\) at \(a_i\), \(\iota p/s_{i1}\) at \(-a_i\);
these follow by expanding the Dickson parametrization. In the two
inserted charts use \(t_-=2\nu^q u\) and
\(T=\kappa\nu^q u\) respectively. Both special equations are then
\[
                         u^2=-(y^q-y).
\]
The deck translations in \(y\) are identical. On both lists of
components the real correspondences are the signed sums of the
two shifts of the indices. Indeed rotating the parameter
\(t=\pm\zeta_p^i(1+\epsilon)\) of \(x=t+t^{-1}\) replaces
\(i\) by \(i+l\) or \(i-l\), leaving the leading displacement
\(\epsilon\) alone if one uses signed indices. Replacing an index
by its negative negates the leading displacement by inversion.
The displayed derivatives give the same sign on the coordinate
\(u\), with \(y\) unchanged. A zero index has no positive-genus
target. For the tails first take the limit across the
\(d\)-modification, where \(T\) is given by the leading
displacement times \(p/d^q\), and then reduce at \(\nu\).
For the core use \(t_-\) on the second modification directly.
Equivalently test the induced maps on differences of sections
through the smooth locus. An image on a rational component
contributes zero. This gives the claimed signed shifts on the
product of the special Jacobians, since \(u\mapsto-u\)
is hyperelliptic inversion.

Identify the two products componentwise using these equations.
The identification is defined over \(\mathbf F_q\) in the
displayed coordinates and intertwines their absolute crystalline
Frobenius, even if the chart choices require the residue extension.
Both have the product polarization and the same coefficient action.
In the special covariant Dieudonné module of each copy, choose a
generator over the deck order whose multiple by \(\Pi^{q-2}\)
modulo \(q\) is the differential \(du\). Such a generator exists
since \(du\ne0\) is fixed by deck translation and the module
is free of rank one over that order. The generator can be taken
over \(\mathbf F_q\). For both factors use the \(s_{ij}\)-weighted
sums as the special bases of \(Q^{(\sigma)}\). They are eigenbases
since the shifts act as above and
\(\sum_i s_{ij}s_{ij'}=-p[j=j']\). They lift to the choices
in (3.1), by adjusting constants at \(v=0\) (Witt Frobenius
on constants is bijective).

In these bases the two crystalline Frobenii at \(v=0\) agree.
Use \(\sigma(q\Phi^{-1})\) there and compare the first
coefficients in \(\Pi\). We get
\[
      \rho_j=\frac{\prod_{b\in C_j}r_b}
                        {\prod_{h<b\le 2h}r_b}
             =(-1)^{m(j)}\quad\bmod\Pi .
\]
For the second identity of (4.1), write the residue of the
normalized main form on the \(i\)-th negative component and
the tail form on the \(i\)-th positive component. They are
\[
       \frac{2(-1)^{j-1}}{\iota p}s_{ij}\,du,\qquad
                                      \kappa\,du .
\]
At the characteristic-zero node the Chebyshev factor times
the inverse critical derivative is instead \(s_{ij}/p\),
with no alternating sign. The tail value after removing the
common factors is \(-1\) up to a fixed sign. Therefore on
normalizing both forms to have residue \(s_{ij}du\) across
the components, the node pairing has residue a common nonzero
\(\mathbf F_q\)-multiple of \(\iota(-1)^{j-1}\) after
removing the factors of §3. Here we used
\(\sum_i s_{ij}^2=-p\). The polarization unit in the graph
conversion is independent of \(j\): it is the common unit for
one copy times this same sum, with the fixed eigenline evaluation
at labels \(h,h+1\). All the other constants of that conversion
are in \(\mathbf F_q^\times\). This accounts for \(K\) and
\((-1)^{j-1}\).

Finally put \(r=r_h=2\) in the residue field, and in the
following evaluation use the polynomials
\(A(s)=\prod_{b\in C_j}(s-r_b)\),
\(B(s)=\prod_{b>h}(s-r_b)\).
Equation (3.2) at that label has the remaining ratio
\[
 \frac{B(r)}{rA'(r)}
     =2\prod_{a=1}^{m(j)-1}
                \frac{2+2/(2a+1)}{2-2/(2a+1)}
     =2m(j).
\]
Indeed \(r_{h-a}=2/(2a+1)\) and the opposite label has its
negative. This proves (4.1). The calculation is made after
a residue extension only to choose convenient bases; it does
not change which maps over the original field must commute
with Frobenius.


## 5. Identification through level \(N\)

For both parities of \(f\) we first compare the full module at
the solution with that at zero modulo \(\Pi^N\). Over \(B\)
there is an integral window isomorphism equal to the identity
on the closed Dieudonné modules identified by the family.
Indeed, at degree \(a<N\), an error of weight at least
\(2q(N+h)\) has \(v\)-order at least \(2q(N+h-a)\) after
dividing by \(\Pi^a\) and reducing modulo \(\Pi\).
The two residual diagonal factors in (3.1) are \(v^{2qh}\)
times units; residual off-diagonal entries and diagonal errors
have much higher order. A matrix correction after division by
\(v^{2qh}\) is found by contraction on
\(v^{2q(N-a)}k[[v]]\), since it satisfies a system
\(X-U(v)\sigma(X)=b\) with integral invertible coefficient
operator \(U\). For example use the linear equation
\(\Phi_{\rm sol}P=\sigma(P)\Phi_0\) and start at \(P=1\);
left and right division here are only on residual matrices
with the common \(v^{2qh}\) removed. The correction has weight
at least \(2qN\), so the error estimate persists at the next
degree. The companion matrix is respected by cancellation
of \(E\) in the torsion ring. The isomorphism is unique with
its given closed reduction: the first nonzero difference would
satisfy a homogeneous residual system on positive \(v\)-orders.
The closed reduction tests \(\sigma(P)(0)\) by the crystal
description; on constants \(\sigma\) is injective.

This identification on representations is equivariant over
\(\mathbf Q_q\), with the common scalar twist omitted. To see
descent, take an unramified extension containing \(\zeta_p\)
and the roots of unity of order \(2(q-1)\), so the resulting
local field over \(\mathbf Q_q\) is normal. Conjugation of the
model acts semilinearly on \(z\) by the unit which keeps
\(\gamma z\) invariant. Both specializations are preserved
because \(\gamma\Omega^{2qN-q}=q^n\). Conjugate finite flat
isomorphisms have the same reduction at the closed point of the
family. Apply uniqueness, which is unchanged by a finite
unramified extension. No assertion that the Galois action sends
\(\Omega\) to a constant multiple suitable for a strict frame
map is required. For the marking modulo \(\Pi\), the isomorphism
also agrees with J, Lemma 8.4 on \(q\)-torsion: that comparison
is the identity at \(v=0\) by its positive-order construction.
Its hypothesis holds since
\[
                 2qN-q> e q/(q-1)=2q^2.
\]
It carries the sections of §2 to their specializations. This
verifies the marking even when the residual characters on
\(G_B\) agree. Call the resulting local involution
\(\Delta^{\rm can}\) modulo \(\Pi^N\).

At the next step, the obstruction to lifting this involution
restricts to an unramified class over \(B\). In fact at degree
\(N\) the same contraction works after solving on constants.
The constant system \(X-U(0) X^{[q]}=b(0)\) is solvable over a
finite residue extension: over the algebraic closure the additive
map has identity differential and open image in a connected
vector group. Thus the comparison extends after a finite
unramified extension of \(B\), which proves the assertion.

For clarity, an **even** obstruction with unramified restriction
over \(B\) is also unramified over \(L\) at \(q\).
Over the maximal unramified extension of the completion of \(L\)
the adjunction of \(\nu\) has prime-to-\(q\) degree. The only
additional quotient in the extension used to reach \(B\) is
given by \((1+q)^{1/q}\), and the inertia still has the
nontrivial action on \(\mu_q\) over \(L\). Thus a character into
the trivial \(\mathbf F_q\) cannot be nonzero on this wild
quotient. This is the same conjugation argument as in
[cusp.md](cusp.md), §3.

### When the order is even

Over \(B\) Frobenius on \(\zeta_p\) is inversion, so the two
residual characters differ by the unramified quadratic, on
every coefficient factor. Therefore \(V_r^{G_B}=0\) for all
\(r\) and every global lift agrees with the local canonical
lift as long as both are defined. By §1 and the preceding
paragraph, all global obstructions through degree \(N\)
vanish. So does degree \(N+1\), which is odd. A solution
requires a lift over \(B\) modulo \(\Pi^{N+2}\).

### When the order is odd

Here we justify what replaces uniqueness. Work in one local
coefficient factor. Put \(E_0=W(k)[1/q](\lambda)\), the completion
of \(F(\zeta_q)\) at \(q\) in this case. On \(G_{E_0}\) the
two lines at \(z=0\) have characters with ratio \(\Psi\) valued
in the units of this coefficient field. Set
\[
           t=\min_{\sigma\in G_{E_0}}
                         v_\Pi(\Psi(\sigma)-1).
\]
Then \(t\) is odd, \(1\le t\le q-2\), and the first additive
digit of \(\Psi\) annihilates the principal units
\(U_{E_0}^q=1+\lambda^q\mathcal O_{E_0}\) under local reciprocity.

Here are details. Residual equality gives \(t\ge1\), and the
polarizations of both lines give \(\Psi\overline{\Psi}=1\)
where the bar inverts \(\zeta_q\); this forces odd first degree.
After the respective scalar twists of §2, the characters are
crystalline over \(E_0(\nu)\). On the principal units of \(E_0\)
the untwisted algebraic parts are products of embeddings with
the labeled Hodge exponents, by
[Conrad, Propositions B.3–B.4](https://math.stanford.edu/~conrad/papers/locchar.pdf).
Indeed on the tame quadratic extension both exponents above
each embedding are the same, so the product descends by the
norm, which is onto on principal units. The omitted scalar
twists are Kummer characters of rational units. They annihilate
\(1+\lambda^2\mathcal O_{E_0}\). For example the only possible
nontrivial extension is generated by \(b\), of valuation \(q-1\)
in the extension with integer valuation. A nontrivial conjugate
differs by an element of valuation \(q\). A uniformizer is
\(\lambda/b\), whose conjugate differs by an element of
valuation 2; the ramification break is 1.

For the ratio the exponent list over each residue embedding
is an odd function of the deck index, with entries \(0,\pm1\)
from §2. At least one such function is nonzero, since each orbit
has an active label. Permutations from changing the coefficient
embedding or using inverse embeddings do not affect this
description: on the tame indices they are multiplication by
a fixed unit or inversion followed by such multiplication.
At least one odd Fourier moment of degree \(l\) with
\(3\le l\le q-2\) is nonzero modulo \(q\). Otherwise Fourier
inversion on \(\mathbf F_q^\times\) leaves just a multiple
of the inverse character, impossible since a nonzero multiple
would take every nonzero value and the list uses only \(0,\pm1\).
On a principal unit \(1+u\lambda^l\), the coefficient in degree
\(l\) of the algebraic product minus 1 is exactly the sum of
these moments times the distinct residue embeddings of \(\bar u\).
These embeddings are linearly independent as functions on \(k\).
This proves \(t\le q-2\); on \(U_{E_0}^q\) all factors are
already 1 modulo \(\Pi^q\). This proves all the assertions.

Now let a global involution be given to level \(r\le N\).
On each coefficient factor where it differs from the canonical
one, let \(s<r\) be the first degree of difference. Its leading
part is off-diagonal, and \(s\) is a multiple of \(q-1\)
by tame inertia on \(\Pi^s\) and equivariance over
\(\mathbf Q_q\) of the canonical comparison. In the diagonal
coordinates at zero, commuting with \(G_{E_0}\) requires
\(s+t\ge r\). For \(r<N\), the actual obstruction over
\(E_0\) vanishes if the involutions agree or if \(s+t>r\).
If \(s+t=r\), the degree is odd and the two entries are
multiples of the first digit of \(\Psi\). This follows by
lifting the matrix in the comparison through \(r+1\) and
conjugating its two off-diagonal entries by the diagonal
characters.

These latter Kummer classes have zero valuation modulo \(q\).
In a field of absolute ramification index \(q-1\) containing
\(\mu_q\), an element of valuation prime to \(q\) gives a
cyclic extension with break \(q\). Indeed replace the radicand
by a power times a \(q\)-th power to make its valuation one,
then the root is a uniformizer whose conjugates differ from it
to valuation \(q+1\). Its character is nontrivial on
\(U_{E_0}^q\) by local reciprocity. This contradicts the
property just proved, also for any nonzero scalar coordinate.
Thus §1 lifts the involution globally through level \(N\).
At this level a difference from the canonical one is impossible,
since \(s\le N-(q-1)\) would imply \(s+t<N\). Its obstruction
at \(N\) is therefore unramified at \(q\) by the first part
of this section, and vanishes globally. A solution for odd
\(f\) requires a lift over \(B\) modulo \(\Pi^{N+1}\),
agreeing with the canonical lift modulo \(\Pi^N\).


## 6. The two leading equations

The generic involution required by §5 gives on the étale
Frobenius module a graph over the tail line. This uses
[Lau, Proposition 7.4 and §7.1](https://arxiv.org/abs/1012.4436)
as in [cusp.md](cusp.md), §6. We work over the field of norms
of the tower adjoining compatible \(q\)-power roots of
\(\Omega\). Over that tower the residual quadratic distinction
in the even case persists by total ramification. With column
conventions the equation is
\[
       \Phi_{11}P_j+\Phi_{12}
              =\sigma(P_{j'})(\Phi_{21}P_j+\Phi_{22}),
       \qquad qj'\equiv\pm j\bmod p .                         \tag{6.1}
\]
At degrees below \(N\) the graph is the integral one of §5
of weight at least \(2qN\). At degree \(N\) the graph correction
is integral, since a pole of maximal order would give a strictly
larger pole after Frobenius whereas the known error divided by the
common residual \(v^{2qh}\) is integral. In the even case at
degree \(N+1\) the pole order is at most two, since that
normalized error has order at least \(-2q\).

Write \(s=Y/\Pi\) for a formal weight variable, \(A(s),B(s)\)
as in §4, and put
\[
 r=2,\quad
 D_j=\sum_{b\in C_j}r_b-\sum_{h<b\le 2h}r_b
       =2H_{m(j)},\qquad
 H_m=\sum_{l=1}^m\frac{2}{2l-1}\ \in\mathbf F_q .
                                                               \tag{6.2}
\]
The graph in weight \(2qN\) is \(\Pi^N P_j^0(s)\), with
constant coefficient denoted \(x_j=P_j^0(0)\).
Set \(t_j=\rho_j x_{j'}^q\). At weight \(2q(N+h)\),
after formally removing \(\Pi^{N+h}\), terms of \(s\)-degree
at least \(h\) give
\[
       A(s)P_j^0(s)+C\,\frac{A(s)}{s-r}s^N
                      =B(s)t_j\quad(\deg_s\ge h).              \tag{6.3}
\]
As always omit the entire \(C\)-term when \(C=0\).
Indeed these terms are precisely the ones seen modulo
\(\Pi^{N+1}\). Terms of positive \(v\)-order from the graph
have increased weight under Frobenius. Since \(q-1\mid N\),
the remainder on division of \(A(s)s^N/(s-r)\) by \(A(s)\)
is \(A(s)/(s-r)\), and the constant of the quotient is \(1/r\).
Thus in both cases
\[
                         x_j=t_j-C/2 .                         \tag{6.4}
\]

For even order we also use degree \(N+1\). In relative weight
\(2(q-1)\) write the graph term as
\(\Pi^N v^{2(q-1)}P_j^*(s)\), allowing a simple pole in \(s\)
and denoting its coefficient by \(e_j^*\). It represents the
term \(\Pi^{N+1}v^{-2}\). Set \(d_j=\rho_j(e_{j'}^*)^q\).
At the first weight the right side of (6.3) is now
\(B(s)(t_j+d_j/s)\), and we retain degrees \(\ge h-1\).
At relative weight \(2(q-1)\) the equation in these degrees is
\[
     A(s)P_j^*(s)+\beta C\,\frac{A(s)}{s-r}s^N=B(s)d_j/s.
\]
These are the two weight extractions of [cusp.md](cusp.md),
§9. In particular \(v^{-2q}=Y^{-1}(1+v^{2(q-1)}+\cdots)\);
a \(v^{-1}\) pole feeds relative weight \(q\) under Frobenius.
No positive-order term can feed the second weight, since \(q\)
does not divide \(2(q-1)\). The first change of coordinate
from \(v^{2q}\) to \(Y\) has exactly relative weight \(2(q-1)\).
Coefficient carries have weight at least \(2q(q-1)\).
The omitted matrix errors of §3 and the nonlinear graph term
are beyond these weights. The use of the formal variable means
only comparison of the indicated coefficients, including if the
field has already been extended to normalize bases.

The coefficient of \(s^{h-1}\) in the two remainders now gives
\[
                  d_j=C-D_j t_j,\qquad e_j^*=d_j-\beta C .
\]
Consequently \(e_j^*-2\beta x_j=\rho_j(e_{j'}^*-2\beta x_{j'})^q\).
In the original bases this homogeneous system has no nonzero
solution. Otherwise it gives a nonzero morphism of the residual
étale lines by lifting the constants with positive-order
contraction, contrary to the distinction of the characters
in §5. Under an unramified change of the constant bases all
these graph coefficients transform by the same ratio, so the
vanishing persists in the normalized bases. It follows that
\[
            C=(D_j+2\beta)t_j,\qquad
            x_j=(1-H_{m(j)}-\beta)t_j .                         \tag{6.5}
\]
There is an inactive label \((p-1)/2\) since \(p>q\), and its
orbit contains an active one. If \(\beta\ne0\) then \(t_j=x_j=0\)
at the inactive label, and (6.5) propagates zero around that
orbit, contradicting the nonzero coefficient in the active row.
Hence \(\beta=0\).

## 7. The signed recurrence and the odd-order contradiction

For \(1\le j\le(p-1)/2\) put
\[
                 F_j=\frac{x_{j'}^q}{K(-1)^{j-1}},
                    \qquad F_{p-j}=-F_j .
\]
Extend \(m(j)=h-\lfloor qj/p\rfloor\) to \(1\le j\le p-1\);
it is odd under \(j\mapsto p-j\). Equations (4.1) and (6.4) give
\[
                 F_{[qj]_p}=(F_j-m(j))^q .                    \tag{7.1}
\]
Indeed for \(u=[qj]_p\) the sign obtained on raising \(x_j\)
to the \(q\)-th power is
\((-1)^{m(j)+h+j-1}=(-1)^{u-1}\); the change from \(u\)
to \(p-u\) reverses it. The equality is also valid at inactive
labels.

If \(f\) is odd, \(F_j\in\mathbf F_{q^f}\).
At an active label it equals \(2m(j)t_j/C\) by (4.1).
This ratio is defined over the original residue field: a constant
change of basis in (3.1) scales both \(t_j\) and \(C\) by
the ratio of the two source-basis scalars in that component,
as is seen in (6.1). Extend to the other labels by (7.1);
every orbit has an active label. Iterating (7.1) gives the necessary
condition for every orbit \(O\) of multiplication by \(q\)
on nonzero residues:
\[
       0=\sum_{j\in O}m(j)
         =\frac{f(q-1)}2-\frac{q-1}p\sum_{j\in O} j
                                 \quad\bmod q .                 \tag{7.2}
\]
Thus the sums of the least positive representatives on \(O\)
and on \(-O\) are equal modulo \(q\).

But \(q\nmid h^-(F)\) by extension and norm, since
\([L:F]=(q-1)/2\). By the relative class-number formula
([Washington, Theorem 4.17](https://doi.org/10.1007/978-1-4612-1934-7)),
\(\sum_{j=1}^{p-1}j\sigma_j^{-1}\) acts invertibly on the minus
group ring over \(\mathbf F_q\), where
\(\sigma_j(\zeta_p)=\zeta_p^j\). Indeed its determinant on the
integral minus lattice over \(\mathbf Z_q\) is the product of
the odd character sums; the factors relating it to \(h^-(F)\)
are units at \(q\). This determinant argument needs no residual
semisimplicity. Multiplying the indicated group ring element by
\((1-\sigma_{-1})\sum_{a\in\langle q\rangle}\sigma_a\) would
give zero by (7.2), even though this second element is nonzero
since \(f\) is odd. This proves the odd-order case.

## 8. The even-order arithmetic

By (4.1), (6.5) and \(\beta=0\), every active row has
\(H_{m(j)}\ne0,1\). Indeed zero is impossible since \(C\ne0\),
and 1 would give \(x_j=0\), propagating around its orbit.
Thus
\[
              F_j=\frac{m(j)}{H_{|m(j)|}}
                          \quad\text{if }m(j)\ne0.              \tag{8.1}
\]
Every orbit has an active signed label, so \(F_j\in\mathbf F_q\)
everywhere. Equation (7.1) becomes
\[
                     F_{[qj]_p}=F_j-m(j).                     \tag{8.2}
\]
We show that (8.1)–(8.2) are impossible for all \(p>q\ge5\).
Only these elementary equations are needed below.

### Wide intervals

If \(p>q^2\), the row with \(m(j)=1\) contains a label whose
successor has \(m([qj]_p)=2\). In fact take \(qj/p\) in
\[
          (h-1)+( (h-2)/q,\ (h-1)/q).
\]
The interval for \(j\) has length \(p/q^2>1\).
We have \(H_1=2,\ H_2=8/3\). Equations (8.1)–(8.2) would give
\(-1/2=3/4\), impossible unless \(q=5\), where \(H_2=1\)
is already excluded.

### Repeated residues

Now \(p<q^2\). Put \(L_0=\lfloor q^2/p\rfloor\), so
\(1\le L_0\le q-2\). For \(1\le k\le p-q-1\) the two labels
\(k,k+q\) have predecessors \(j,j'\) with
\(m(j)\equiv m(j')\equiv h+k/p\bmod q\). They therefore have
identical \(m\), since that function uses exactly the \(q\)
integers from \(-h\) to \(h\). Unless \(k\equiv p/2\bmod q\),
(8.1)–(8.2) imply \(F_k=F_{k+q}\).

Use the interval of integers
\[
                     L_0+1-h\le x\le h .
\]
For each \(x\) the block \(m(k)=x\) lies in \(1\le k\le p-q-1\):
the upper endpoint for \(qk/p\) is \(h-x+1\le q-1-L_0\),
strictly below \(q-q^2/p\). Each block is nonempty, since
\(p>q\), including the first block with \(k>0\). If \(p>2q\)
it contains at least two consecutive integers, so we can avoid
the exceptional residue. If \(p<2q\) there is at most one
exceptional \(k\) in the whole range. Discard that block if
necessary, and also discard \(x=0,L_0,L_0+1\). In every remaining
block choose an allowed \(k\), and put
\[
        y=m(k+q)=x-L_0-\epsilon_x,\qquad \epsilon_x\in\{0,1\}.
\]
Then \(x,y\ne0\) and
\[
                S(x)=S(y),\qquad S(x)=H_{|x|}/x.             \tag{8.3}
\]
The interval had \(q-L_0-1\) integers; after at most four
individual deletions there are at least \(q-L_0-15\) starts
of consecutive triples.

We give a degree bound on these starts. In signed indices
\(H_{|x+1|}-H_{|x|}=2/(2x+1)\) for \(-h\le x<h\).
Between consecutive blocks \(y\) increases by \(u=0,1,2\).
From (8.3) in both blocks, \(D_u(x,y)S(x)=N_u(x,y)\), with
\[
\begin{array}{c|l|l}
 u& D_u & N_u\\ \hline
0&2x+1 & 2\\
1&(2x+1)(2y+1)&2(2x+2y+3)\\
2&(2x-y)(2x+1)(2y+1)(2y+3)&
8(x+1)(y+1)(2x+1)-2(y+2)(2y+1)(2y+3).
\end{array}
\]
This follows by cross multiplication from
\[
 \frac{xS(x)+2/(2x+1)}{x+1}
     =\frac{yS(x)+\sum_{i=0}^{u-1}2/(2y+2i+1)}{y+u}.
\]
At \(u=1\) cancel \(x-y=L_0+\epsilon_x\ne0\) modulo \(q\).
The formulas never require division by \(D_2\).

For three bits \(a,b,c\) take
\(y=x-L_0-a,\ u=1+a-b,\ u'=1+b-c\).
Let \((D,N)\) be the corresponding pair at \(x,y,u\)
and \((E,M)\) that at \(x+1,y+u,u'\). Then
\[
             (xN(2x+1)+2D)E-(x+1)(2x+1)MD=0
\]
at the triple start. The degrees and leading coefficients in
lexicographic bit order by expansion are
\[
 \begin{array}{c|rrrrrrrr}
 &000&001&010&011&100&101&110&111\\ \hline
 \deg&4&4&5&4&7&5&7&4\\
 \text{lead}&32&16&-64L_0&-16&-64&64(L_0+1)&64&32 .
 \end{array}
\]
They are all nonzero modulo \(q\). Distinct starts give distinct
field elements. There are therefore at most 40 starts. We conclude
\[
                        q-L_0\le55.                           \tag{8.4}
\]
In particular if \(p>2q\) then \(q\le109\). Otherwise
\(t=p-q\) is even, \(2\le t\le108\), because
\(q-L_0=\lceil tq/p\rceil\) and \(q/p>1/2\).

### Short intervals

Suppose \(2\le t\le108\) is even and \(q>4t^2\).
For \(j=1,2,3,4\) we have \([qj]_p=p-tj\) and
\[
      m(j)=h+1-j,\qquad m(tj)=h+1-tj
\]
by \(t^2j<p\). Both are positive. Write \(U=H_h\) and
\(R_d=\sum_{i=1}^d1/i\). Then \(H_{h+1-j}=U+R_{j-1}\)
modulo \(q\). Equations (8.1)–(8.2) require a common root
of four quadratics
\[
       a(U+K)(U+R)-a(U+R)-b(U+K)=0,
 \quad a=2j-1,\ b=2tj-1,\ K=R_{j-1},\ R=R_{tj-1}.
\]
The denominators are prime to \(q\). The routine
**short_intervals** in [orbits.py](orbits.py) forms these
polynomials over the rationals, clears the denominators, and
checks that for every one of the 54 values of \(t\), the gcd
of the six pairwise resultants is nonzero and has no prime
factor above \(4t^2\). This rules out such a root.

### Finite remainder

The same script checks all \(q\le109,\ q<p<q^2\), then all
\(109<q\le4\cdot108^2\) with \(p=q+t,\ 2\le t\le108\)
even, \(q\le4t^2\) and (8.4). The numbers of prime pairs
are respectively 13,909 and 3,834. For each pair it exhibits
an active row with forbidden \(H\), or an active transition
violating (8.2) by exact multiplication modulo \(q\). This
finishes the arithmetic contradiction and the proposed theorem.

