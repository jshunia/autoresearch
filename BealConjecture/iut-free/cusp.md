# The opposite degeneration in the repeated-fifth problem

## Claim and status

**Proposed theorem.** Let \(p\ge29\) be a prime and let
\[
       F=\mathbf Q(\zeta_p),\quad F_0=F^+,\quad L=F(\sqrt5).
\]
Suppose \(\operatorname{ord}_p(5)\) is even and \(5\nmid h^-(L)\).
Then
\[
                 X^p+Y^p=Z^5,\qquad 5p\mid Z
\]
has no solution in coprime nonzero signed integers.

This is a research proof for review. The new and most delicate part is
the integral calculation at 5 in §§4–9. It is independent of IUT, of
a height bound, and of the class group of
\(M'=F_0(\zeta_5)\). In particular it addresses an obstruction that
can survive the projective descent. The label 'cusp' in the filename
refers to the degeneration \(X+Y=0\) on the base of the family. The
limiting Jacobian after base change has good reduction.

The comparison family is that of
[Jaswal, *The generalized Fermat equation \(x^p+y^p=z^5\) and relative
class numbers*](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf),
abbreviated J. His §§5–9 compare with a simple CM fiber for \(10p\mid XY\).
Here we try to lift a **splitting** at the other degeneration. Both
parts have rank one over the coefficient ring. The leading term of
the obstruction to splitting is odd in the coefficient uniformizer.
A global Kummer calculation excludes that term. It is essential in
proving the local assertion to allow morphisms on the generic fiber
that need not be integral on the Breuil module.

## 1. An involution and its obstructions

Use the Jacobian \(A\) of
\[
 W^5=D_p(R,-XY)-X^p+Y^p
        =\prod_{j\bmod p}(R-X\zeta_p^j+Y\zeta_p^{-j}).
\]
The Dickson normalization is \(D_p(t+a/t,a)=t^p+(a/t)^p\).
Write \(O'=\mathcal O_{M'}\otimes\mathbf Z_5\). Let \(\Pi\) be a
fourth root of \(-5\) in \(\mathbf Z_5[\zeta_5]\), acted on by the
Teichmüller character. We use the action of \(\zeta_5\) by the deck
map \(W\mapsto\zeta_5 W\). The choice of generator of the deck
group can also be changed throughout.

We recall the following facts from J, §§5.2–5.6, or the direct
argument in [two_primes.md](two_primes.md), §§1–2.

* \(T=T_5 A\) is free of rank two over \(O'\). The Galois action
  is semilinear for the natural action on \(O'\). Real multiplication
  comes from \(t\mapsto\zeta_p t\) and its inverse above
  \(R=t-XY/t\).
* On \(A[\Pi]\) the classes \(e_j\) of the indicated branch points
  minus infinity generate with relation \(\sum e_j=0\).
  The generator \(\zeta_p+\zeta_p^{-1}\) of the real order acts by
  \(e_j\mapsto e_{j+1}+e_{j-1}\), and Galois permutes indices by its
  action on \(\zeta_p\). On \(T/\Pi\) there is an additional common
  cyclotomic twist.
* \(T\) is unramified outside \(5,p\). At a prime dividing \(Z\)
  different from \(5,p\), the \(p\) finite points form disjoint pairs
  and one singleton in reduction. The pair separations have valuation
  \(5v_\ell Z\). Separating each pair by a tail and normalizing the
  cyclic cover gives compact type and good reduction of \(A\).
  This uses only that 5 and \(p\) are units there, including at 2.

There is an \(O'\)-linear involution \(\Delta_1\) on \(T/\Pi\)
given by \(e_j\mapsto e_{-j}\) with the twist left alone. On
\(\mathbf F_5[\zeta_p]\), viewed as the full cyclotomic algebra
\(\mathbf F_5[t]/\Phi_p(t)\), it is inversion of \(\zeta_p\).
Both eigenspaces are free of rank one over \(O'/\Pi\).
It commutes with \(G_{\mathbf Q}\).

Given a commuting lift \(\Delta_r\) modulo \(\Pi^r\), choose any
involution lift modulo \(\Pi^{r+1}\), by lifting the two summands.
The difference of the conjugates from the chosen lift is a cocycle.
It anticommutes with \(\Delta_1\) to leading order since both
involutions square to one. Its class vanishes precisely when a
commuting lift exists. Both off-diagonal modules in this degree are
\[
       V_r=\operatorname{Ind}_{G_{F_0}}^{G_{\mathbf Q}}
                       (\epsilon\,\omega^r),
\]
where \(\epsilon\) cuts out \(F/F_0\) and \(\omega\) is cyclotomic
modulo 5. Indeed the two residual lines are the even and odd parts
of the permutation module on \((\mathbf Z/p)^\times\), up to the
same twist. Their linear Hom over the even algebra is its odd line,
or the dual line, identified by the trace pairing. Multiplication
by \(\Pi^r\) supplies the displayed twist.

## 2. The prime \(p\)

Put \(S=X+Y\), \(m=v_p Z\). By Fermat's theorem and LTE,
\(v_p S=5m-1\ge4\). In \(\mathbf Q_p\) take \(s^2=-XY\) with
\(s\equiv X\bmod p\). The change \(R=sx\) gives, up to a common
scalar on the right,
\[
 y^5=D_p(x,1)-2-\delta,\qquad
 \delta=(X/s)^p+(s/X)^p-2 .
\]
A fifth-root scalar twist is harmless for splittings. In particular
all the pairs here are the pairs of **opposite** indices.

To see the splitting at this place, write \(\varpi_p=\zeta_p-1\).
On dividing the coordinates of the branch points minus 2 by
\(\varpi_p^2\) their residues are \(j^2\). Indeed \(X/s\) and
\(-Y/s\) are both 1 to depth at least \(5m-1\) in rational
\(p\)-adic valuation. These residues are distinct except for the
pairs \(j,-j\). The pair separations after this rescaling have
positive valuation. Over a finite extension separate each pair,
then normalize in the tame cover of degree 5. As in the local
calculation of [two_primes.md](two_primes.md), §2, there is one main
component with double branch multiplicities at the pairs, and a
two-point tail for each pair, with the attaching node ramified on
each side. The graph is a tree. The main component and the **sum**
of the tails are invariant under the full decomposition group.
Each has total genus \(p-1\).

The resulting projector onto the main Jacobian on the prime-to-\(p\)
Tate module is integral. It respects the coefficient action. Here are
details for the latter assertion and the marking. Over the extension
the real correspondences send the generic point of a main component
to main components. On the \(t+t^{-1}\) cover of the rescaled line put
\(t=1+\varpi_p z\). The action on the residue parameter is translation
by 1 and its negative. Thus the two image coordinates still have
nonconstant residue on the rescaled main line. At the generic point
of a tail the two images lie over the corresponding translated
indices. They are on tails or specialize to a fixed point of the
main component, since the rescaled main coordinates there are constant.
Equivalently one may compute the induced homomorphisms on divisors
of differences of general points of each component, lifting them to
sections after unramified extension. A vertical correction on a tree
contributes only attaching points to multidegree correction, common
to the two sections. There is no map from the main Jacobian to the
sum of the tails. Symmetry gives the reverse vanishing. On
\(\Pi\)-torsion the difference \(e_j-e_{-j}\) specializes to the tail,
while \(e_j+e_{-j}\) has zero tail part by the divisor of \(W\) in
the two-root model of the tail. The singleton supplies the class on
the main component. These assertions can be read in the product
identification of the Jacobian of a compact-type curve, using the
attaching points as origins. Hence the involution with these two
signs lifts \(\Delta_1\) and is invariant at \(p\).

The invariants of \(V_r\) at \(p\) vanish, because inertia contains
inversion of \(\zeta_p\) while fixing \(\zeta_5\). In particular
any commuting lift at this place agrees with the indicated involution
at every common level. The obstruction classes of §1 restrict to zero
here.

## 3. Global argument assuming the local calculation

Set \(n=v_5 Z\ge1\), \(f=\operatorname{ord}_p 5\). Write
\[
        B=\mathbf Q_{5^{f/2}}(\nu,2^{1/5}),\qquad \nu^8=-5,
\]
where the subscript denotes the unramified extension of degree \(f/2\).
The ramification degree of \(B\) is 40. Its unramified part contains
the real \(p\)-th cyclotomic field locally and does not contain
\(\zeta_p\). The extension generated by \(2^{1/5}\) over \(\mathbf Q_5\)
is totally ramified of degree 5 by shifting the variable by 2 and
using Eisenstein. The assertions on total ramification of the composite
follow from the coprime ramification indices. Also \(\nu^2\) generates
\(\mathbf Q_5(\zeta_5)\).

**Local assertion.** On \(G_B\) there is a commuting \(O'\)-linear
involution lifting \(\Delta_1\) modulo \(\Pi^{4n+1}\). There is
none modulo \(\Pi^{4n+2}\).

On \(G_B\) the two residual lines are distinguished by the unramified
quadratic character: Frobenius on \(\zeta_p\) acts by inversion.
Thus \(V_r^{G_B}=0\) for every \(r\). The involution of the local
assertion is unique at each level where it exists.

Suppose by induction that we have a global lift to level \(r\).
Apply Shapiro to either obstruction of §1 and restrict to \(G_L\).
These restrictions detect the class, by the degree \(4\) of \(L/F_0\).
They are anti-invariant under inversion of \(\zeta_p\) fixing \(\sqrt5\).
They vanish at \(p\) by §2 and are unramified outside \(5,p\).

* If \(r\) is odd, the restricted class belongs to
  \((L^\times/L^{\times5})^-\) by Kummer theory. Its valuations
  are zero modulo 5 off 5 by the preceding local conditions. They
  are also zero at 5 since inversion of \(\zeta_p\) fixes every
  prime of \(L\) over 5 by evenness of \(f\). The class group
  hypothesis then makes it the class of a unit. The anti-invariant
  unit quotient is zero, since a unit divided by its complex conjugate
  is a root of unity, and \(L\) does not contain \(\zeta_5\).
* If \(r\) is even and \(r\le4n\), the restricted class is an
  additive character with values in \(\mathbf F_5\). It is unramified
  at 5 as well. Indeed by uniqueness it vanishes after restriction to
  \(G_B\) before Shapiro. Over a completion of \(L\) above 5,
  pass to the maximal unramified extension. The additional tame
  extension adjoining \(\nu\) includes the fifth roots of unity.
  The only possible wild quotient here is from \(2^{1/5}\).
  On it tame conjugation acts through \(\omega\), nontrivial even
  over \(L\) since \(L\) has ramification index 2 at 5. No
  homomorphism from that quotient to the trivial representation can
  be invariant. This applies to every Shapiro coordinate. Thus the
  character factors through the minus class group and vanishes.

Consequently all the obstructions through \(r=4n+1\) vanish, contrary
to the last part of the local assertion. It remains to establish it.


## 4. A local family and its closed fiber

We work over the complete discrete valuation ring \(\mathcal O_B\)
and occasionally extend its residue field by an unramified extension.
Use \(s^2=-XY\) with \(s\equiv X\bmod 5\) now. Since 5 is prime to
\(p\), the equation gives \(v_5 S=5n\) (use the bijection on
\(\mathbf F_5^\times\) and the derivative at a unit). Thus
\(v_5((X/s)^p-1)=5n\) and the new \(\delta\) of §2 has valuation
\(10n\). We may omit the scalar \(s^p\) since a deck twist does not
affect \(O'\)-linear endomorphisms. We use the family
\[
       W^5=D_p(x,1)-2-c d^{10},\qquad
       c=\delta/5^{10n}\in\mathbf Z_5^\times .
                                                               \tag{4.1}
\]
The solution corresponds to \(d=5^n\). All fifth roots of units of
\(\mathbf Z_5\) belong to \(B\), by the unit logarithm and
\(2^4\not\equiv1\bmod25\).

Write \(\lambda=\nu^2\), choose an unramified fifth-adic integer
\(u_0\) equal to the Teichmüller lift of 2, and put
\[
  b=2^{1/5}/u_0-1,\qquad \omega_B=b^2/\nu^3 .
\]
Then \(b\) has valuation \(1/5\) and \(\omega_B\) has valuation \(1/40\).
Use
\[
 R=\mathcal O_B[[z]],\qquad
 d=\gamma z,\qquad \gamma=5^n/\omega_B^{40n-5}.
\]
Thus \(\gamma\) is a unit times \(\nu\). We will also use the
congruence
\[
        \lambda/\omega_B^{10}\equiv1+\omega_B^8
                               \pmod{\omega_B^{10}}.           \tag{4.2}
\]
In fact \(D=b^5/\nu^8\) is a unit and
\(D=-(2/u_0^5-1)/5+b+2b^2+2b^3+b^4\).
We have \(\omega_B^5=\nu D^2,\ \omega_B^8=bD^3\).
Reduction of \(D^{-4}\) proves (4.2) since the fourth power of
its constant term is 1 in the residue field.

### The compact-type model

The Jacobian of (4.1) extends to an abelian scheme over \(R\).
We give the construction since the thickness in the two variables
will matter. The critical points of \(D_p(x,1)\) are the pairs of
lists \(a_i,-a_i\), where \(a_i=\zeta_p^i+\zeta_p^{-i}\),
\(1\le i\le(p-1)/2\), with respective values \(2,-2\).
They are distinct even modulo 5 and their quadratic coefficients
are units. This follows from \(x=t+t^{-1}\) and the critical
values of \(t^p+t^{-p}\) at the nontrivial \(2p\)-th roots other
than \(-1\). The cover is smooth away from these neighborhoods,
including the usual normalized point at infinity (the partial
derivative in the base coordinate there after normalization is a
unit, using \(5\nmid p\)).

Étale locally at a positive critical point take
\(t=(x-a_i)\sqrt{(D_p(x,1)-2)/(x-a_i)^2}\). Then
\(t^2=W^5+cd^{10}\). Insert the chart \(W=d^2w,\ t=d^5T\)
with \(T^2=w^5+c\). This separates the main component and this
tail over \(z=0\). At their connecting node the completed chart
has parameters \(z_1z_2=d\): take \(W=z_1^2,\ w=z_2^{-2}\)
and \(t=z_1^5\sqrt{1+c z_2^{10}}\). The two signs of the square
root are identified by changing both parameters by a sign.
Thus this operation is valid also in residue characteristic 5.

At a negative critical point the local model is
\(t^2=W^5+4+cd^{10}\). On the positive tail just constructed the
model is \(T^2=w^5+c\). For each such chart write the equation
as \(t^2=W^5-\alpha^5\), with \(\alpha\) a unit in \(R\).
For the negative charts this uses the integral series
\((1+cd^{10}/4)^{1/5}\): \(v_5(\gamma^{10})=5/4\) and the
denominators of the binomial coefficients have valuation at most
\(5k/4\) in order \(k\). In these charts insert
\[
          W=\alpha(1+\lambda y),\qquad t=\nu^5 x'.
\]
The equation becomes
\[
   x'^2=\alpha^5\frac{(1+\lambda y)^5-1}{\lambda^5}.
\]
Its reduction is \(x'^2=\bar\alpha^5(y^5-y)\), a smooth
genus-two curve after adding its point at infinity. The attaching
chart, with \(U=W/\alpha-1\), follows from
\[
      t^2=\alpha^5\prod_{i=0}^4(U-(\zeta_5^i-1)).
\]
With \(U=z_1^2,\ 1/y=z_2^2,\ z_1z_2=\nu\), the remaining
factor after dividing by \(z_1^{10}\) is a unit with a square
root étale locally. These charts are the normalizations of the
modifications of the \(W\)-line separating the indicated discs
(blow up \((W,d^2)\) in the first operation, \((U,\lambda)\) in
the second). They glue to the unchanged smooth locus. More
explicitly the critical coordinate change is étale over the
\(t\)-line, and both base modifications and their normalizations
commute with that étale pullback. The only choice of local square
root changes \(t\) by a sign, which preserves the modifications.
They are proper and are isomorphisms off the centers. The nodal
charts give flatness including at the closed point.

In the closed fiber there are \(p-1\) genus-two components. All
remaining components have genus zero and the graph is a tree,
also by the genus sum \(2(p-1)\) and connectedness. Over \(z=0\)
in characteristic zero the graph is the star of §2. On the
characteristic-5 divisor the nodes from the first operation
remain, since \(d=\gamma z\) and \(\gamma\) reduces to zero. The
same genus sum applies there. Thus the connected
degree-zero Picard scheme is abelian by the compact-type description
of the relative Picard scheme. The endomorphisms extend by extension
of homomorphisms between abelian schemes over a normal base. We
will use the decomposition at \(z=0\) into main and tail parts,
denoted \(C,T_0\), also on the corresponding 5-divisible groups.
They have the coefficient action since, as in §2, the main
component maps under the Dickson correspondences to the main
component (a general base coordinate has nonconstant images).
The projector for this product is symmetric for the polarization.

Both parts at \(z=0\) become base changes from the **tame** ring
\(\mathcal O_{\mathbf Q_{5^{f/2}}(\nu)}\) after unit rescalings.
On the main part use \(W/\alpha_-\), \(\alpha_-^5=-4\), and on
every tail \(w/\alpha_+\), \(\alpha_+^5=-c\). All coefficients
after these changes, including the factors in the above smooth
charts, are tame. The real multiplication descends too, as it uses
the same deck coordinate on the two sides. The two roots are used
separately on the product only.

## 5. The first variation of the filtration

Label the embeddings of the real \(p\)-order by
\(j=1,\ldots,(p-1)/2\), and label the four deck eigenvalues on
differentials by \(\zeta_5^{-b}\), \(1\le b\le4\).
On the general curve the regular differentials
\[
    U_{j-1}(x/2)\frac{dx}{W^b},
    \qquad 1\le j<bp/5,\qquad
    U_{j-1}((t+t^{-1})/2)=\frac{t^j-t^{-j}}{t-t^{-1}}
\]
give a basis. The real eigenvalue on the displayed differential
is \(a_j\), as is seen by pulling back and using the rotation of
\(t\). The two indices \(j,p-j\) give the same real embedding.
On each tail \(dT/w^b\) with \(b=3,4\) is a basis. At \(b=1,2\)
the regular differentials of the main part are exactly the displayed
ones with \(j<bp/5\), by normalization at a double root.
Together with polarization, or the product decomposition of the
Tate module and the fact that every embedding acts, this gives
the following labels on the Lie algebras at \(z=0\).
\[
\begin{array}{c|c|c}
  j/p & C&T_0\\ \hline
 (0,1/5)&1,2&3,4\\
 (1/5,2/5)&2,4&3,4\\
 (2/5,1/2)&3,4&3,4
\end{array}                                                       \tag{5.1}
\]
Indeed at each embedding the two opposite deck labels on one
part have multiplicities summing to its coefficient rank.
That rank is one for each part: the real and deck fields act
jointly, their composite has degree \(2(p-1)\), and each part
has rational Tate dimension \(2(p-1)\). This also verifies the
assertion about the distribution of tail forms among the labels.

We need the derivative of the Hodge filtration only at \(z=0\).
At a separating node with smoothing \(z_1z_2=d\) its cross pairing
on two differentials, one on each side, is, up to a common sign,
the product of their values in the two coordinates multiplied by
\(d'(0)=\gamma\). In algebraic de Rham coordinates this follows by
transporting \(h(z_1)dz_1\) to the other punctured branch to first
order. Its principal part is \(-d h(0)dz_2/z_2^2\); the primitive
\(d h(0)/z_2\) pairs by residue with the differential on that
branch. There is no analytic period normalization in this rule.
See also [Hu–Norton, §5](https://arxiv.org/abs/1706.05366).

Of the tail forms only \(b=3\) can have nonzero value at infinity.
Thus only the pairing between \(b=2\) on \(C\) and \(b=3\) on
\(T_0\) occurs. It is nonzero at every \(j<2p/5\).
Here is the integral size calculation. Normalize the forms on
the main part and a tail as
\[
 \eta_j=\nu^{-5}\alpha_-^2 U_{j-1}(x/2)\,dx/W^2,\qquad
 \eta'_i=\nu^{-5}\alpha_+^3\,dT/w^3 .
\]
They are primitive on the respective good models and are defined
over the tame ring in the preceding trivializations. For the first
assertion restrict to the smooth charts of §4. The factor
\(\nu^5\) in the differential of the critical coordinate cancels;
the remaining differential is a nonzero regular differential of
the Artin–Schreier component times the indicated value of
\(U_{j-1}\) for a main component. To check integrality everywhere
one can also use the dualizing sheaf on the nodal model.
In a connecting chart of thickness \(\nu\) the critical
coordinate is \(z_1^5\) times a unit. Its differential relative
to the base, in the generator \(dz_1/z_1\), has the factor
\(z_1^5\) times 5 or a derivative in \(z_2\). In the product
\(\prod_{i=0}^4(1-(\zeta_5^i-1)z_2^2/\lambda)\) the coefficients
in degrees \(2,4,6,8\) have \(\nu\)-valuations \(6,4,2,0\).
This gives divisibility by \(\nu^5\) there. On the rational
normalization away from the inserted charts, the differential of
the old base parameter is divisible by 5 away from critical points,
by differentiating \(W^5=D_p(x)-2\) or \(w^5=T^2-c\).
It suffices to check the generic points of all vertical components,
since horizontal regularity is already known. At the negative
critical points the coefficients
\(U_{j-1}(-a_i/2)\) are units, by the roots-of-unity formula,
and similarly at all the positive ones.

In the characteristic-zero connecting chart \(z_1z_2=d\)
of §4, the values at the node are
\[
   \nu^{-5}\alpha_-^2\,5\,u_{ji},\qquad
   \nu^{-5}\alpha_+^3\,5\,u_i'
\]
with \(u_{ji},u_i'\) tame units, since the critical quadratic
coefficient is a unit. Thus the cross pairing is
\[
       \gamma\,\lambda^3 \alpha_-^2\alpha_+^3
             \cdot(\text{tame unit}) .                         \tag{5.2}
\]
Here \(25/\nu^{10}=\nu^6=\lambda^3\). The pairing is
real-multiplication linear by self-adjointness and horizontality.
In particular restriction to the \(j\)-part of the tails has
the same value on the projection of the chosen tail form.
At each \(j\), **some** tail projects to a generator, since these
forms generate and the projectors are integral. More precisely the
rank-one eigenline in question is over a discrete valuation ring,
and the projections generate it by surjectivity of the projector
on the label-3 lattice. The computation above applies to any such
choice, since all the individual node values are units after the
indicated division.


## 6. Windows and the integral coordinates

Here are the conventions for the local computation. Use the
**covariant** Breuil window of the 5-divisible group over \(R\)
\[
    \Phi: Q\longrightarrow Q^{(\sigma)},\qquad
    \mathfrak S=W(k)[[v,z]],\quad k=\mathbf F_{5^{f/2}},
    \quad v\mapsto\omega_B,\quad
    \sigma(v)=v^5,\quad \sigma(z)=z^5,
\]
with Witt Frobenius on \(W(k)\). Write \(E(v)\) for the Eisenstein
polynomial normalized to have constant term 5. The cokernel is killed
by \(E\). We use the window classification and compatibility with
the crystal in [Lau, §§6–7, in particular Proposition 7.1](https://msp.org/ant/2014/8-9/ant-v8-n9-p04-s.pdf).
In the basis of \(Q^{(\sigma)}\) the Hodge submodule is the image of
\(\Phi\) at \(v=\omega_B\), and its quotient is the Lie algebra.
The crystalline Frobenius matrix is \(\sigma(E\Phi^{-1})\).
Base change to \(z=0\) or \(z=v^{40n-5}\) is strict (cf. J,
Lemma 8.4). Quotient by \(\Pi^r\) computes the finite flat
group of \(\Pi^r\)-torsion. After inverting \(v\) on these torsion
modules the equation \(\Phi(x)=1\otimes x\) over the unramified
period ring computes the representation on
\(G_{B_\infty}\), \(B_\infty=B(\omega_B^{1/5^\infty})\),
with a compatible choice of roots. Here we use
[Lau, equation (1) and Proposition 7.4](https://arxiv.org/abs/1012.4436)
and the equivalence for étale Frobenius modules over the field
of norms. In particular a commuting involution on the generic
fiber must give one after inverting \(v\). Only in the direction
*from* integral endomorphisms *to* the full \(G_B\) do we use
finite flat classification.

Split the unramified coefficient factors of \(O'\) over \(W(k)\).
For each \(j\) above, the resulting ring is
\[
               W(k)[\Pi][[v,z]],\qquad \Pi^4=-5 .
\]
Frobenius fixes the coefficient variable \(\Pi\) and permutes
the factors through multiplication by 5 or its inverse on signed
indices. At \(z=0\) the two windows have rank one each over this
ring without \(z\). Indeed on the closed Dieudonné module, free
over \(W(k)\), the action of \(\Pi\) gives a torsion-free lattice
over \(W(k)[\Pi]\), of rank one by the height and the coefficient
action. Lift a basis by Nakayama and compare the underlying ranks
over \(W(k)[[v]]\), then do the same for the family with \(z\).
Use separate bases at \(z=0\) and any lifts of these in the family.

Choose a power series \(Y(v)\in W(k)[[v]]\) with
\(Y(\omega_B)=\lambda\), using the representative of degree below
40. With weight 1 on \(v\), 10 on \(\Pi\) and 40 on 5, (4.2) gives
\[
             Y(v)=v^{10}(1+v^8)+\text{terms of weight at least 20}.
                                                                  \tag{6.1}
\]
The map from the coefficient ring to the ground ring with deck
label \(b\) sends \(\Pi\) to \([-b]\lambda\), where brackets denote
Teichmüller lift and the ground and coefficient roots have been
chosen compatibly. Put \(r_b=[-b]^{-1}\), and
\(F_b=Y(v)-r_b\Pi\). Each \(F_b\) is a unit times a distinguished
polynomial of degree 10. Indeed its quotient maps onto
\(\mathcal O_B\) by \(v\mapsto\omega_B\) and the given coefficient
embedding, and both sides are free of rank ten over \(W(k)[\Pi]\).
Also \(\prod F_b=Y^4+5\) is a unit times \(E\).
By (5.1) and the Lie quotient, in each component at \(z=0\) the
matrix is
\[
      \Phi_j=\operatorname{diag}(a_j^* A_j,b_j^* B_j),\qquad
      A_j=\prod_{b\in C_j}F_b,\qquad B_j=F_3F_4,
                                                                  \tag{6.2}
\]
where \(C_j\) is the middle column of (5.1). The stars denote units,
unrelated to the earlier \(a_i\). They can be taken constant in \(v\):
divide out their constant terms and solve for the basis change
in \(1+vW(k)[\Pi][[v]]\) by iteration under \(\sigma\), which
increases \(v\)-orders by a factor of five. This works simultaneously
around each permutation orbit.

### Two derivative facts about this basis

We spell these out to control changes of coordinates which could
otherwise affect a wild term in the calculation.

1. The basis of \(Q^{(\sigma)}\) is horizontal in the \(z\)-direction
   at \(z=0\). Indeed the crystalline Frobenius is a \(\sigma\)-image
   and the derivative of \(z^5\) vanishes there. Horizontality of
   Frobenius gives the assertion after inverting 5 and hence
   integrally. Thus differentiating the image of \(\Phi\) gives
   exactly the Kodaira–Spencer map of §5, independently of the
   chosen lifts of the bases.
2. At \(z=0\) the same basis is horizontal for \(d/dv\) after reduction
   to \(k[v]/v^{10}\), with its coefficient algebra
   \(k[v,\Pi]/(v^{10},\Pi^4)\). For clarity work in the 5-adic
   divided power envelope in Lau's Proposition 7.1, with the
   integral connection of the crystal. The derivation extends by
   the divided power rule. Reduction to \(k[v]/v^{10}\) is defined
   by sending the positive divided powers of \(E\) to zero;
   \(E'=0\) in this quotient. Let \(N\) be the integral connection
   matrix, \(P=E\Phi^{-1}\) and \(H=\sigma P\). Horizontality gives
   \[
         N=-H'H^{-1}+5v^4 H(\sigma N)H^{-1}.
   \]
   We have \(H'=5v^4\sigma(P')\) and
   \(5H^{-1}=(5/\sigma E)\sigma\Phi\), where \(\sigma E/5\)
   is a unit of the divided power envelope. In the indicated
   reduction both \(\sigma P\) and \(\sigma\Phi\) are multiples
   of \(\Pi^2\), by (6.2) and the complementary factors of \(E\).
   The product \(\sigma(P')\sigma\Phi\) vanishes there as well:
   differentiate the two complementary factors in \(P\); each
   differentiated \(Y\) has \(\sigma(Y')=0\) by (6.1).
   Terms from a differentiated unit retain the two factors.
   This proves the second assertion.

In particular, for forms and pairings coming from the tame ring
of §4, the relevant coefficients in this basis, reduced modulo
\(\omega_B^{10}\), have zero derivative. Indeed in this quotient
\(\nu\) is a constant times \(v^5\): from the computation of
(4.2), \(\nu=\omega_B^5 D^{-2}\) with \(D\) constant modulo
\(\omega_B^8\). The derivation on this quotient annihilates the image of the
tame ring, so pullback from that ring has zero connection in this
direction. This last assertion only needs infinitesimal functoriality
on the quotient. The two maps to its dual numbers given by the identity
and by the derivation coincide on the tame base, and hence the crystal
identifies the two pullbacks of the tame module by the identity.
Likewise the differential rule on the divided power envelope follows
from the two maps to its dual numbers by giving the square-zero
direction the trivial divided powers, with the mixed terms fixed by
the divided power addition rule. At the quotient the derivation
respects the map killing the divided powers by the vanishing of
\(E, E'\) and of \(10v^9\) there. The only possible terms of zero
derivative in \(k[v]/v^{10}\) are a constant and a multiple of \(v^5\).

Here is the conversion between (5.2) and graph coordinates on
the crystal. Over \(\mathcal O_B\otimes_{\mathbf Z_5}\mathbf Z_5[\Pi]\)
the primitive generator of an individual eigenline with label \(b\)
in a free summand of rank one is the product
\[
          H_b(\Pi)=\prod_{a\ne b}(\Pi-[-a]\lambda)
\]
times its basis vector. At label \(b\) it evaluates to
\(\lambda^3\) times a constant unit. Modulo \(\omega_B^{10}\)
it is \(\Pi^3\). Hence if a primitive tame eigenvector is
written as a unit times this generator, that unit is constant
plus a multiple of \(v^5\) modulo \(v^{10}\), by the second
derivative fact. The same control applies to the perfect
pairing of two opposite generators **after removal of the
factor \(\lambda^3\)**. To see this directly, a perfect
involution-linear pairing in a free summand is a unit times the
functional taking the \(\Pi^3\) coefficient of a product with
one factor conjugated. This functional generates the trace
dual by the monic polynomial formula. The unit has coefficients
of zero derivative modulo \(v^{10}\); evaluation on the two
opposite generators gives the claimed factor and a unit whose
reduction is its constant-in-\(\Pi\) part times a constant unit.
The orientation of the pairing only affects constant units.

Thus the derivative of the filtration, as a graph in the two
crystal coordinates at deck label 2, from the tail Hodge line
to the core Lie line, is
\[
     \gamma\,\alpha_-^2\alpha_+^3\,u_j,\qquad
     u_j\bmod\omega_B^{10}\ \in k^\times+k\omega_B^5
                                                               \tag{6.3}
\]
when \(j<2p/5\). The Lie label on the core is 2 since the
tail differential has opposite label 3. There is a corresponding
reverse derivative at 3, and the remaining cross derivatives
vanish. For the reverse direction the same valuation is all we
will require. The primitive tame eigenvectors here may be viewed
in the covariant crystal by the principal polarization: its Hodge
submodule is the dual of the Lie module of the dual abelian
scheme, so it uses the opposite labels. This is the reason for
using the Lie labels, rather than the Hodge labels, in (6.2).


## 7. The specialized matrix to two relevant orders

Let \(N=4n\). We keep weights below \(10N+30\) in the two
nonconstant positions of the matrix specialized at
\(z=v^{10N-5}\). All the matrices below use the column convention
for the linear map \(Q\to Q^{(\sigma)}\).
The diagonal entries agree with (6.2) up to weight at least
\(10N-5\). By integral changes of bases in this specialized window
both off-diagonal entries can be made of weight at least \(10N+20\).
Divided by \(a_j^*\), the 12 entry then has the following form
modulo weight at least \(10N+30\):
\[
  g_j=C_j^* (1+\delta_j v^5+\beta v^8)
             \Pi\,(Y-r_{b_0}\Pi)Y^{N},                       \tag{7.1}
\]
where \(b_0\) is the other core label besides 2, so it is 1 in
row one and 4 in row two of (5.1). The coefficient \(C_j^*\)
has nonzero residue in both these rows. In row three the entry
is zero to this precision; put \(C_j^*=0\) and omit \(b_0\).
The \(\delta_j\) have residues in \(k\); \(\beta\) has residue
in \(\mathbf F_5\) and is the **same** for every component.
Constants in this formula may be lifted arbitrarily from the
residue field.

Here are details of the matrix calculation. It suffices to work
with the first \(z\)-derivative, since \(2(10N-5)\ge10N+30\)
for \(N\ge4\). Write \(h_j\) for the 12 derivative at \(z=0\).
At a root of a factor \(F_b\) of \(A_j\), the row corresponding
to the core has zero image in the Lie quotient. In a direction
where both \(A_j,B_j\) vanish, \(h_j\) vanishes because the
image of the whole Hodge module there has constant rank zero.
At a root where only \(A_j\) vanishes, the derivative is the
graph derivative times \(b_j^* B_j\), as follows by differentiating
the second column. Thus \(h_j\) vanishes modulo \(F_{b_0}\),
and modulo \(F_2\) it has value \(b_j^* B_j\) times (6.3).
If \(A_j=B_j\), both factors divide \(h_j\).
For rows one and two the elements \(B_j\) and \(F_{b_0}\) at
the embedding \(F_2=0\) are constant units times \(\lambda^2\)
and \(\lambda\), respectively. This proves
\[
 \frac{h_j}{a_j^*}
      = A_j H_j+F_{b_0}\Pi h_j^*(v),\qquad
 h_j^*(\omega_B)=\gamma\alpha_-^2\alpha_+^3
                \cdot(\text{unit constant plus a multiple of }
                      \omega_B^5\bmod\omega_B^{10}),
\]
where the last congruence is on the unit and \(h_j^*\) can be
taken over \(W(k)\) of degree below 40 by using the quotient
at \(F_2\). This identity uses divisibility by \(F_{b_0}\)
**before** division by \(F_2\); no comaximality is presumed.
The ratio of the two starred units at this embedding is constant
modulo \(\omega_B^{10}\). Multiplication by
\(v^{10N-5}\) now replaces \(\gamma\) by \((-1)^nY^N\)
to the needed precision. Indeed the two expressions have the
same evaluation since \(5^n=(-1)^n\lambda^N\); equivalently,
first represent \(\gamma\) by
\((-1)^n v^5(1+N v^8)\) modulo \(v^{15}\) using (4.2).
In this calculation a coefficient divisible by 5 has weight
at least 40. All the fifth roots of rational units in (6.3)
are Teichmüller units times rational principal units times an
integral power of \(1+b\), up to fifth roots of unity. Since
\(b=\omega_B^8 D^{-3}\), their common product contributes
\(1+\beta v^8\) after removing a constant unit.

The \(A_jH_j\) multiple is removed by a basis change in the
12 position with factor \(v^{10N-5}\). Its Frobenius transform
has weight at least \(5(10N-5)\) and can be ignored. Products
of two changes or of one change and the diagonal error also
have weight at least \(10N+30\). For the reverse entry the
same calculation interchanges the two parts and evaluates at
the opposite label. Only the lower bound on the weight is
needed. This proves (7.1).

## 8. The lift through level \(N+1\)

Work first integrally. The reduction modulo \(\Pi\) of each diagonal
entry is \(v^{20}\) times a unit and both off-diagonal entries
are divisible by higher powers of \(v\). An invariant line lifting
the tail direction is a graph \((P,1)\); its condition on the
\(j\)-component is
\[
    \Phi_{11}P_j+\Phi_{12}
      =\sigma(P_{j'})(\Phi_{21}P_j+\Phi_{22}),                \tag{8.1}
\]
where \(j'\) is the preceding component for the semilinear map.
Use also the reverse graph for the other line. We can solve (8.1)
successively modulo \(\Pi,\dots,\Pi^{N+1}\), with \(P\) of
weight at least \(10N\). At degree \(a<N\) the known error,
after division by \(\Pi^a\), is divisible modulo \(\Pi\) by
\(v^{10N+20-10a}\) by weight. Divide the linearized equation by
\(v^{20}\) times the first unit. It is
\[
           X_j-u_j(v)\sigma(X_{j'})=b_j(v),\qquad
                   v^{10N-10a}\mid b_j .
\]
For a positive exponent this is uniquely solvable on that power
of the ideal \((v)\), by geometric iteration. This also proves
the same statement for the reverse graph.

At degree \(N\) we must solve also on constants. We explain why
this is possible. The two residual lines at \(z=0\) restricted
to \(G_{B_\infty}\) are distinct at **every** coefficient factor.
Indeed (6.2) modulo \(\Pi\) describes the two lines. At the
solution, the coefficients \(a_j^*,b_j^*\) of the leading \(v^{20}\)
are unchanged and the residual matrix is equivalent to that at
\(z=0\): first remove the nondiagonal entries by the positive
order calculation and then the positive-order unit ratios by
the same contraction. Thus the two lines give the characters
on the solution, which up to common twist are 1 and the unramified
quadratic by §1. These remain distinct on \(G_{B_\infty}\)
because the tower is totally ramified. In particular the equation
\[
                 x_j=\rho_j x_{j'}^5,\qquad
                 \rho_j=\overline{b_j^*/a_j^*}                \tag{8.2}
\]
has only the zero solution on each orbit. Otherwise it would
give a nonzero morphism between the two lines, lifting the
constants by positive-order contraction. The same holds with
the ratio reversed. The system (8.2) is over a finite vector
space over \(\mathbf F_5\), hence the corresponding difference
operator is onto. This handles degree \(N\).

The graphs are complementary since at degree zero they differ
from the two coordinate axes by positive \(v\)-orders. They
give commuting idempotents on the finite flat group: after
diagonalizing \(\Phi\) the companion \(E\Phi^{-1}\) is diagonal
as well, since \(E\) is a non-zero-divisor modulo powers of
\(\Pi\). Choose the sign of their difference at each unramified
coefficient factor to match \(\Delta_1\), possible by the two
distinct characters just described. This proves existence in
the local assertion. The idempotents are already unique on
the generic fiber over \(B_\infty\) at this precision, by the
same character distinction applied at every grade.

## 9. The generic obstruction at level \(N+2\)

Suppose the involution lifts one step further. By uniqueness,
in the étale module its tail eigenspace has a graph satisfying
(8.1) and reducing to the graph of §8. At degree \(N+1\) the
correction to \(P\) may be a Laurent series. Its order is at
least \(-2\): the known error has \(v\)-order at least 10 after
division by \(\Pi^{N+1}\), by the weight bound. A pole of order
\(m>2\) of greatest order in the orbit would give a term of
order \(20-5m<10\) from Frobenius, which the other term, of
order at least \(20-m\), cannot cancel.

Extract weights \(10N+20\) and \(10N+28\) in (8.1). We give
the computation explicitly to include precisely this possible
pole. Write \(s=Y/\Pi\) for a bookkeeping indeterminate and in
the rest of this section use lower-case \(r_b\) for its residues.
Set
\[
 A(s)=\prod_{b\in C_j}(s-r_b),\qquad B(s)=(s-r_3)(s-r_4),
 \quad a=\sum_{b\in C_j}r_b,\quad b'=r_3+r_4,\quad r=r_2.
\]
Write \(C=\overline{C_j^*}\) and omit terms involving \(r_{b_0}\)
if \(C=0\).
At weight \(10N\) write \(P_j=\Pi^N P_j^{(0)}(s)\)
with a polynomial \(P_j^{(0)}\), and put \(x_j=P_j^{(0)}(0)\).
This is the expansion in \(Y\) using (6.1), so that a term of
weight \(10N+8\) uses \(v^8\Pi^N P_j^{(8)}(s)\), allowing a
simple pole in \(s\). Let \(e_j^*\) denote its \(s^{-1}\)
coefficient. It is the coefficient of
\(\Pi^{N+1}v^{-2}\) in the original variables. For the other
side set
\[
                 t_j=\rho_j x_{j'}^5,\qquad
                 d_j=\rho_j(e_{j'}^*)^5 .
\]

After division by \(\Pi^{N+2}\), at weight \(10N+20\) we get
the identity in **positive powers of \(s\)**:
\[
 A(s)P_j^{(0)}(s)+ C(s-r_{b_0})s^N
              = B(s)(t_j+d_j/s).                              \tag{9.1}
\]
Indeed modulo \(\Pi^{N+2}\) one drops the constant and negative
powers of \(s\). The pole contributes because
\[
           v^{-10}=Y^{-1}(1+v^8+O(v^{10}))
\]
to the precision used. At relative weight 8, after removing
\(v^8\), we similarly obtain
\[
 A(s)P_j^{(8)}(s)+\beta C(s-r_{b_0})s^N
              = B(s)d_j/s                                     \tag{9.2}
\]
in positive powers. To verify the separation of the two weights,
the terms of the diagonal matrices are polynomials in \(Y,\Pi\)
times units constant in \(v\), to the precision here. Their
discarded terms have weight at least \(10N-5\), and they multiply
a graph term of weight at least \(10N\), including the transformed
pole. The nonlinear product in (8.1) also has higher weight.
A correction \(v^{-1}\) feeds relative weight 5 after Frobenius.
No other term of relative weight 1 through 7 contributes at
weight 8, since the change of variable from \(v^{10}\) to \(Y\)
first differs in relative weight 8. In particular all the unknown
\(v^5\)-coefficients in (7.1) drop out. Coefficient carries in
the residue calculation have weight at least 40.

When \(C\ne0\), the remainder of
\((s-r_{b_0})s^N\) on division by \(A\) is \(s-r_{b_0}\),
because \(4\mid N\). The constant term of the quotient is
\(1/r\). The quotient of \(B/A\) is 1, and the polynomial part
of \(B/s\) has leading coefficient 1 in degree one.
Consequently polynomial division and the coefficient of \(s\)
in the remainder of (9.1) give
\[
        x_j=t_j-C/r,\qquad d_j=C-(a-b')t_j .                   \tag{9.3}
\]
In (9.2) the simple pole of \(P_j^{(8)}\) contributes \(e_j^*\)
to this coefficient of \(s\). Thus
\[
                         e_j^*=d_j-\beta C .                  \tag{9.4}
\]
The same formulas hold for \(C=0\) by direct division. In
particular
\[
       e_j^*-\beta r x_j
               =\rho_j(e_{j'}^*-\beta r x_{j'})^5 ,
\]
so \(e_j^*=\beta r x_j\) by (8.2). Returning to (9.3) gives
\[
            C=(a-b'+\beta r)t_j,\qquad
            x_j=(1-(a-b')/r-\beta)t_j .                        \tag{9.5}
\]

For \(p>25\) there is an integer \(2p/25<j<3p/25\).
Its signed orbit under 5 contains a row-one label and a row-three
label. If \(\beta\ne0\), at the row-three label \(C=0\) and
\(a=b'\), so \(t_j=x_j=0\) there. If \(\beta=0\), at the row-one
label
\[
                 a-b'=2(r_1+r_2)=r_2=r
                      \quad\text{in }\mathbf F_5 ,
\]
so \(x_j=0\) there. In both cases zero propagates around this
orbit by (9.5); then \(C=0\) even at the row-one label, contrary
to (6.3)–(7.1). This proves the claimed local obstruction and
finishes the proposed proof.

The last calculation uses the inverse deck indices \(r_b=(-b)^{-1}\)
and retains the \(v^{-2}\) possibility in the étale module. Treating
all generic morphisms as integral at the outset would leave a gap.

