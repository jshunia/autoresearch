# Rank one in the presence of a nonzero CM projection

This note supplies the global input of [cm27.md](cm27.md). It follows
the one-auxiliary-prime proof in the user's handoff, *technical/
A-opposite-characters.md*. We state it for a possibly noncyclic ring
class group to allow further applications. The points are on the usual
modular curve over $\mathbf Q$. The level prime may divide the ring
class conductor. No conclusion about the vanishing of individual
derivatives of complex $L$-functions is needed.

## 1. Statement

Let $p>3$ be a prime inert in the imaginary quadratic field $k$, let
$d$ be positive and prime to $p$, and let $H=H_{dp}$ be the ring class
field of conductor $dp$ over $k$. Put $G=\operatorname{Gal}(H/k)$ and
$n=|G|$. Take a CM point on $X_0(p)$ obtained from a source of
conductor $d$ and a cyclic isogeny of degree $p$. Its target has
conductor $dp$. Write $P$ for the divisor class of the point minus
$\infty$ in $J=J_0(p)$. Complex conjugation $c$ acts on $G$ by
inversion.

Let $A=A_f$ be a newform quotient of $J$ with coefficient field $K_f$.
For a character $\chi$ of $G$, take the eigenspace in
$$
 (A(H)\otimes_{\mathbf Z}\mathbf Q)\otimes_{K_f} L,\qquad
                        L=K_f(\mu_n).
$$
The action is linear over $L$, i.e. only the points are moved. Denote
projection by $U_\chi=n^{-1}\sum_{g\in G}\chi(g)^{-1}gU$, writing the
same symbols after mapping into $A$.

**Lemma.** If $\chi^2\ne1$ and $P_\chi\ne0$, this eigenspace has
dimension exactly one. If $cP=P$ and $Q\in J(H)$ is also fixed by
$c$, we have for all $\chi$
$$
   \log P_\chi\cdot\log Q_{\chi^{-1}}
      =\log P_{\chi^{-1}}\cdot\log Q_\chi .                 \tag{1}
$$
Here $\log$ is the abelian logarithm with any one fixed finite
embedding of $H$, extended linearly on formal coefficients. The
product is in the full rational weight-two cuspidal Hecke algebra
of level $p$ with the necessary scalar extensions.

### CM norm and reduction relations

The main theorem of complex multiplication applied to the pair of
lattices gives field of definition $H$ over $k$. Indeed the common
multiplicative stabilizer at finite places is the group of local
units of the order of conductor $dp$. For an auxiliary prime
$\ell\nmid dp$ inert in $k$, quotient both ends by corresponding
$\ell$-lines and call the resulting class $P_\ell$. We may omit
any fixed finite set of primes. The two orders now have conductors
$d\ell,dp\ell$. The new point is defined over $H'=H_{dp\ell}$.
By reciprocity,
$$
 B=\operatorname{Gal}(H'/H)
      \simeq\mathbf F_{\ell^2}^\times/\mathbf F_\ell^\times
$$
acts simply transitively on the $\ell+1$ lines. There is no further
unit quotient, since the units of the common order at conductor
$dp$ are just $\pm1$. The relative inertia at $\ell$ is all of $B$,
and the relative extension is unramified elsewhere. This follows by
taking the local unit images, which are unchanged away from $\ell$.
The trace and reduction relations are
$$
 \operatorname{Tr}_{H'/H}P_\ell=T_\ell P,\qquad
              \overline{P_\ell}=\Phi\overline P              \tag{2}
$$
at a place above $\ell$, where $\Phi$ is $\ell$-power Frobenius.
For the first use $T_\ell[\infty]=(\ell+1)[\infty]$. For the second,
the CM curve has supersingular reduction at an inert good prime.
Every $\ell$-kernel reduces to the unique subgroup of order $\ell$,
the Frobenius kernel, while the $p$-level is transported by the
quotient. These assertions use the usual CM reciprocity and inert
reduction theorems, as in Silverman, *Advanced Topics in the Arithmetic
of Elliptic Curves*, Ch. II. The argument concerns **additional**
inert primes and does not use a split Heegner hypothesis at the level.

## 2. Selecting a Kummer specialization

Suppose there is an independent vector $U$ of character $\chi$.
Then $P_\chi,cP_\chi,U,cU$ are independent, because $c$ interchanges
distinct eigenspaces. Choose a sufficiently large rational prime $t$
split completely in the normal closure of $L$, a reduction of $L$
at $t$ and the corresponding factor $\lambda\mid t$ of $K_f$.
Use the $\lambda$-summand $V$ of $A[t]$ and the corresponding
summand of $A(H)/t$. In what follows take $t$ away from $6ndp$, the
field discriminants, the index of the Hecke order, the torsion over
$H$, and the degree of a fixed polarization of $A$ with self-adjoint
coefficient field. Such a polarization can be obtained up to isogeny
from the usual polarization of $J$, since the rational newform
idempotents are Rosati invariant. The split summands of $A[t]$ are
orthogonal and the alternating pairing on $V$ is perfect with values
in $\mu_t$. Also omit the finitely many primes of bad denominators or
zero reduction of an independence minor in the Mordell–Weil module.
Thus the four vectors are still independent in the split summand.

For all sufficiently large such $t$ the residual image in each
two-dimensional split summand contains $\mathrm{SL}_2(\mathbf F_t)$,
by the Momose–Ribet theorem in
[Loeffler, Theorem 2.2.2](https://arxiv.org/pdf/1411.1789#page=6).
There are no nontrivial inner twists. A ramified character at the
level prime turns Steinberg into a twist with conductor exponent
at least two, and at any other prime ramification spoils the
unramified local representation. This also rules out a CM self-twist.
Over any solvable Galois extension, in particular either ring class
field, the image retains the perfect subgroup
$\mathrm{SL}_2(\mathbf F_t)$. Thus $A(H')[t]=0$ for every such
$\ell$, with the same choice of $t$.

The four Kummer classes can be evaluated arbitrarily on one element
of the absolute Galois group of $H(V)$. In fact restriction on
$H^1(H,V)$ is injective by inflation–restriction, since the central
element $-1$ acts by $-1$ on $V$. The joint image over $H(V)$ is an
invariant $\mathbf F_t$-subspace of $V^4$. If proper, a nonzero
scalar linear combination of the projections kills it by absolute
simplicity and semisimplicity of a direct sum of copies of $V$.
This contradicts independence under the Kummer injection.

Let $C$ denote the action of $c$ on $V$. Prescribe, in the stated
order, the values $v,0,w,0$ at $u\in G_{H(V)}$ and put $g=cu$.
By $g^2=(cuc)u$ the values at $g^2$ are $v,Cv,w,Cw$, for any
chosen $v,w\in V$. By Chebotarev choose an arbitrarily large good
prime $\ell$ with Frobenius $g$ in the finite Galois closure of the
torsion and division-point fields in use, choosing a place to realize
that element. Then $\ell$ is inert in $k$, with Frobenius $c$ in
$H/\mathbf Q$, so that the local residue degree is two. Since
$\det C=-1$ and $C^2=1$, we have
$$
                  t\mid(\ell+1),\qquad a_\ell(f)=0\bmod\lambda.
$$
At the selected place $V$ is locally trivial and the unramified
Kummer evaluations on Frobenius of the degree-two field are precisely
the four prescribed values at $g^2$.

## 3. A derivative and its local conditions

Fix a generator $\sigma$ of $B$ and let
$D=\sum_{i=1}^{\ell}i\sigma^i$. Work in the integral Hecke order of
$A$, and let $e$ be an element lifting the split idempotent modulo
$t^2$. Then $e a_\ell/t$ is integral in that order. With
$W_0=eDP_\ell$ we have by (2)
$$
    (\sigma-1)W_0=tR,\qquad
        R=\frac{\ell+1}{t}eP_\ell-\frac{e a_\ell}{t}P .
$$
These are genuine points. For $b\in B$ there is a unique $R_b$
with $tR_b=(b-1)W_0$, using sums of translates of $R$ and the
absence of $t$-torsion in $A(H')$. Thus $R_{bb'}=R_b+bR_{b'}$.

Choose $W$ with $tW=W_0$. The cocycle
$$
                s\longmapsto sW-W-R_{s|_{H'}}
                         \quad (s\in G_H)
$$
takes values in $A[t]$. Project it onto $V$ to obtain
$\kappa\in H^1(H,V)$. It pairs trivially with any global Kummer
class locally away from $\ell$ under the polarization and the local
invariant map, as follows.

* At each place of $H$ over $p$ one may take $t$ prime to the index
  of an open pro-$p$ subgroup of the compact group $A(H_v)$. This
  was a fixed finite exclusion. The local Kummer image is zero.
* Away from $p,t,\ell$, the restriction is a good-reduction Kummer
  class and the relative extension is unramified. Thus $\kappa$ is
  unramified and pairs trivially with the unramified Kummer image.
* Above $t$, on the preimage torsor $[t]^{-1}W_0$ use descent maps
  $W'\mapsto bW'-R_b$ for the local decomposition group in $B$.
  The extension here is unramified. All points used in the translations
  are integral sections by properness, so these maps descend the finite
  flat torsor through a finite étale extension of valuation rings.
  Its generic class is the displayed cocycle before projection. By
  the flat Kummer sequence the descended class is local Kummer,
  since $H^1$ of the good abelian scheme over the henselian valuation
  ring is zero by Lang's theorem on the residue field and smooth
  lifting. Project by $e$ and apply local Tate duality. This uses
  neither an étale $t$-torsion scheme at $t$ nor a relative degree
  prime to $t$.
* There are no real places.

At the chosen place over $\ell$, take an inertia lift of $\sigma$.
By good reduction, inertia fixes the reduction of $W$. Thus the
value of $\kappa$ there is the $V$-part of $-\bar R$ under
specialization. Write $K_\ell(P)$ for the local unramified Kummer
evaluation on $\Phi^2$. The Eichler–Shimura relation on the good
special fibre is $\Phi^2-a_\ell\Phi+\ell=0$. Applying
$\Phi^2-1$ to a $t$-division of $\bar P$ and projecting gives
$$
 K_\ell(P)=
       \frac{e a_\ell}{t}\Phi\bar P-\frac{\ell+1}{t}e\bar P .
$$
The equality uses $e$ on the torsion-valued left side, and the
right side is understood in the same summand. Since $\Phi^2\bar P
=\bar P$, applying $\Phi$ once more and using (2) identifies the
inertial value with $C K_\ell(P)$.

## 4. Global pairing and the logarithm

Transport the computation to the $n$ places by elements $a\in G$.
The derivative uses the same generator $\sigma$ at every place
because $H'/k$ is abelian. In the transported coordinates the input
points are $a^{-1}P$ and $a^{-1}cU$. The pairing with the unramified
class of $cU$ is a common **nonzero** scalar times
$$
             \langle C K_\ell(a^{-1}P),K_\ell(a^{-1}cU)\rangle .
$$
Indeed $V$ is locally trivial, $\mu_t$ is present, and the tame
ramified quotient of $H^1(H_v,\mathbf F_t)$ pairs perfectly with
the unramified line. A lift of $\sigma$ generates the exponent-$t$
inertia quotient because $B$ is totally ramified and $t\mid |B|$.
Transport identifies the primitive root used for the pairing and
the local invariant map. In particular no additional cyclotomic
weight appears.

Global reciprocity gives zero in the sum over all places. Since
$a^{-1}cU=\chi(a)cU$, summing picks out exactly $nP_\chi$. Thus
$$
                         0=n\langle Cv,Cw\rangle ,
$$
which is false for a suitable $v,w$. This proves the rank assertion.
Using only the opposite vector $cU$ avoids cancellation with the
reflected pairing.

For $c$-fixed $P,Q$, if $P_\chi=0$ then $P_{\chi^{-1}}=0$ as well.
Otherwise the dimension assertion gives $Q_\chi=bP_\chi$ for some
$b\in L$ and $Q_{\chi^{-1}}=bP_{\chi^{-1}}$ with the **same** $b$.
For $\chi^2=1$ the determinant is tautological. Apply the logarithm
linearly against each normalized eigenform, using the corresponding
coefficient embedding. There are no oldforms in weight two at prime
level. Identifying the Hecke algebra with the dual of the differential
space by $T\mapsto (f\mapsto a_1(Tf))$, multiplication is coordinatewise
at normalized eigenforms. This proves (1), including components on
which no rank bound was proved.

