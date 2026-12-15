# A comparison for two variable primes

This is a research proof to audit. It proposes an extension of
[Jaswal's fifth-power comparison](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf)
(J below). The new arguments include a comparison at the exponent prime
using \(X+Y\), the determinant from a degeneration of the Dickson curve
itself, and the changes needed in the integral local calculation as the
second prime varies. The proof uses the integral comparison methods of J,
especially J, §§6.5, 8.2 and 8.4–8.7. Its status depends on those
arguments and the adaptations below. No height or IUT input occurs.

**Proposed theorem.** Take distinct primes \(p,q\ge5\) and a primitive
solution in nonzero signed integers
\[
                         X^p+Y^p=Z^q,\qquad q\mid XY,\quad p\nmid Z .
\]
Put
\[
   M=\mathbf Q(\zeta_p,\xi),\quad \xi=\zeta_q,\quad
   M'=\mathbf Q(\zeta_p+\zeta_p^{-1},\xi),\quad
   K=\mathbf Q(\xi)^+,\quad L=K(\zeta_p).
\]
Then \(q\mid h^-(L)\), or the minus component of
\(\operatorname{Cl}(M')/q\) modulo the classes of primes above \(p\)
is nonzero. In particular such a solution requires
\(q\mid h^-(\mathbf Q(\zeta_{pq}))\).

We write \(h^-(D)=h(D)/h(D^+)\) for CM fields and take minus parts
under complex conjugation \(j\). The last implication uses extension
of ideals followed by norm in the two quadratic extensions, since
\(q\) is odd. The theorem allows \(p<q\). At \(q=5\) its conditions
on the bases do not require modularity. In particular there is no
supposition that \(2\) divides either summand or that \(p\mid XY\).

## 1. Curves and the residual comparison

Order the variables so \(q\mid Y\), hence \(q^2\mid Y\) by
[the Stickelberger calculation](repeated_fifth.md). Set
\[
 S=X+Y=s^q,\quad H=(X^p+Y^p)/S=t^q,\quad Z=st .
\]
Indeed \((S,H)=1\), since \(p\nmid Z\). Write \(\zeta=\zeta_p\)
and let \(D_p\) denote the Dickson polynomial defined by
\(D_p(z+\alpha/z,\alpha)=z^p+(\alpha/z)^p\). Use smooth projective
models of
\[
\begin{aligned}
 B_{X,Y}: \quad W^q &= D_p(R,-XY)-X^p+Y^p
                     =\prod_{i\bmod p}(R-r_i),&
 r_i&=X\zeta^i-Y\zeta^{-i},\\
 B_u:\quad W^q &=(1+u^p)^{q-1}\big(D_p(R,-u)-1+u^p\big),&
 u&=Y/X,\\
 B_0:\quad W^q &=R^p-1.
\end{aligned}
\]
The second curve is a family over \(1+u^p\ne0\).
The first two are identified at the solution by
\(R_{\rm sol}=XR,\ W_{\rm sol}=X^pW/Z^{q-1}\), and the third is the
fiber at zero. The difference
\(r_i-r_k=(\zeta^i-\zeta^k)(X+Y\zeta^{-i-k})\)
gives smoothness in characteristic zero. There are \(p+1\) totally
ramified points counting infinity. The genus is
\(g=(p-1)(q-1)/2\).

Each Jacobian has multiplication by \(\mathcal O_{M'}\) with Rosati
\(j\). The action of \(\xi\) is induced by \(W\mapsto\xi W\).
The action of \(\zeta^i+\zeta^{-i}\) is the correspondence
\[
       R'^2-(\zeta^i+\zeta^{-i})RR'+R^2+
              XY(2-\zeta^{2i}-\zeta^{-2i})=0,\qquad W'=W .     \tag{2}
\]
For the family replace \(XY\) by \(u\). To see the relations, pull
back by \(R=z-XY/z\), leaving \(W\) unchanged. On this double
cover \(z\mapsto\zeta z\) acts, and inversion \(z\mapsto-XY/z\)
interchanges it and its inverse. The pullback of (2) is the sum
of the two powers. The only possible unwanted eigenspace is the
trivial one for \(z\mapsto\zeta z\). Its part invariant under the
inversion vanishes, since quotienting by both actions gives a
rational curve with coordinate \(W\) (the other invariant is
\(z^p-(XY/z)^p=W^q+X^p-Y^p\)). Likewise the quotient by
\(W\mapsto\xi W\) is rational. The correspondence is symmetric,
the deck action has adjoint its inverse, and the two actions commute.
The fields are linearly disjoint with coprime discriminants. These
facts give the claimed integral action. At zero use the sum of the
automorphisms \(R\mapsto\zeta^{\pm i}R\), giving in fact full CM by
\(\mathcal O_M\). The dependence of (2) on the parameter gives
the specialization, since the degree-two divisor on the right varies
in the family over the affine locus.

Let \(T'\) and \(T_0\) be the \(q\)-adic Tate modules of the first
and third Jacobians. Use \(O=\mathcal O_M\otimes\mathbf Z_q\),
\(O'=\mathcal O_{M'}\otimes\mathbf Z_q\), and \(\varpi=1-\xi\).
The modules are free of rank two over \(O'\), with \(T_0\) of rank
one over \(O\), by the dimensions and the number field actions in
characteristic zero. Their \(G_K\)-actions are semilinear. The
polarizations give perfect skew-Hermitian pairings with values in
the inverse different, by trace duality.

On \(\varpi\)-torsion the points \([(r_i,0)-\infty]\) give generators
with the single relation that their sum is zero. For example a
principal divisor supported there is cut out by a deck eigenfunction,
of the form \(W^k h(R)\). Thus the coefficients at all the finite
branch points agree modulo \(q\), and the dimension is \(p-1\)
by freeness. The correspondence acts by adding the translates by
\(i\) and \(-i\) on the indices. Over \(M\) these sections trivialize
the \(\varpi\)-torsion on the connected family, hence their residual
Weil pairings are constant. As in J, Lemmas 5.2 and 5.12, this gives
an equivariant isometry modulo \(\varpi\), lifting as a lattice
isometry \(\phi:T'\to T_0\) without requiring equivariance of the lift.
In that argument use \(\varpi'=q/j(\varpi)\) in the residual pairing
and the trace on the inverse different modulo \(\varpi\).
The successive polar corrections use only invertibility of 2.

## 2. A direct degeneration argument

This section supplies the determinant equality, the good reduction
away from \(pq\), and the final obstruction. It avoids an auxiliary
hypergeometric determinant theorem.

At a simple zero of \(1+u^p\), exactly \((p-1)/2\) disjoint pairs
of branch points come together, leaving a singleton and infinity.
Indeed \(\zeta^i-u\zeta^{-i}=\zeta^k-u\zeta^{-k}\) for distinct
indices if and only if \(u=-\zeta^{i+k}\). Each pair separates to
first order in the local parameter \(t=1+u^p\).
This calculation works also in residue characteristic prime to \(pq\).

Here is the local model over the strict henselization, after adjoining
\(d\) with \(d^q=t\). Separate each pair by a tail, using
\(x=(R-r_i)/t\) there with the family branch point \(r_i\).
On the main component divide \(W\) by \(d^{q-1}\); on a tail
divide it by \(d^{q+1}\). The special main component is the cyclic
cover with one simple finite root, \((p-1)/2\) double roots and
infinity, after normalization. Each tail is
\(v^q=\alpha x(x-\beta)\), \(\alpha\beta\ne0\).
The node is totally ramified on both components since \((q,2)=1\).
For instance in local coordinates \(U V=t\) on the base at that node,
the main equation is a unit times \(U^2\) after removing the scalar;
extract the \(q\)-th root of the unit étale locally. The normalization
has coordinates \(U=u_1^q,\ V=v_1^q,\ u_1v_1=d\) by Bézout for \(2,q\).
This also works after specialization with arbitrary positive valuation
of \(t\), keeping the indicated node thickness. The model is of compact
type: the dual graph is a tree and the main genus and the sum of tail
genera both equal \((p-1)(q-1)/4\). Consequently the Jacobian has good
reduction over this base, with special fiber the product of component
Jacobians. This is the tame cyclic-cover construction, cf.
[Bouw–Wewers](https://arxiv.org/abs/1211.4459).

For the determinant, use this calculation at a geometric puncture of
the parameter line in characteristic zero. Inertia \(d\mapsto\xi d\)
acts on the two parts as opposite powers of the deck action,
\([\xi]\) and \([\xi^{-1}]\), in some order. These parts each have
rank one over \(M'\) on the rational Tate module. To justify the
marking, the inertia operator commutes with \(M'\) and with the deck
action, since all correspondences were defined before the ramified
extension over the geometric base. Its projector
\((I-[\xi^{-1}])/([\xi]-[\xi^{-1}])\) is a rational endomorphism
of the special Jacobian commuting with \(M'\); the denominator is an
isogeny. Its image and complementary image are abelian subvarieties
of dimension \([M':\mathbf Q]/2\), each carrying the unital field
action. On either piece the rational Tate module is therefore of rank
one at each coefficient embedding. The determinant is one on geometric
inertia at every finite puncture. These inertia groups normally generate
the geometric fundamental group of the punctured affine line in
characteristic zero. The rank-one determinant thus comes from the base
field, giving equality on \(G_M\) after specialization at \(u\) and 0.

For \(\ell\nmid pq\) with \(\ell\nmid Z\), the distinct roots and tame
model give good reduction of \(B_{X,Y}\) (use its own equation if
\(\ell\mid X\)). If \(\ell\mid Z\), then \(X\) is a unit and
\(t=Z^q/X^p\) has valuation divisible by \(q\). The preceding
degeneration gives good reduction of the Jacobian over an unramified
extension, hence over the original field. The same conclusions hold
for \(\ell=2\); the ramification indices in the cover are odd.

Finally \(H>1\). Indeed for \(A=\max(|X|,|Y|)\ge2\), using
\(|X+\zeta^i Y|\ge A|\sin(2\pi i/p)|\) gives
\(H\ge p(A/2)^{p-1}\). The case \(A=1\) is impossible.
Choose \(\ell\mid H\). Then \(\ell\nmid pqXY\), using \(q\mid XY\),
and \(\ell\equiv1\bmod p\) by the order of \(-X/Y\).
At a prime of \(M\) over \(\ell\) the tail components are individually
rational over the residue field, since all the branch points and the
collision pairs are rational there. In the displayed tail model one
can use a uniformizer power instead of \(d\), leaving a nonzero scalar
in the equation. A tail Jacobian has dimension \((q-1)/2\) and CM
by \(\mathbf Q(\xi)\) over the residue field. Thus it has Frobenius
eigenvalues in \(\mathbf Q(\xi)\), by the centralizer argument on
a rational Tate module.

No Frobenius eigenvalue of \(\operatorname{Jac}B_0\) at this place
is in \(\mathbf Q(\xi)\). The eigenvalues, up to roots of unity, are
the Jacobi sums for pairs of nontrivial characters of orders \(p,q\),
by the count for \(W^q=R^p-1\) and Hasse–Davenport. By the ideal
formula for Jacobi sums used in J, Proposition 5.11, the exponents at
conjugate primes are, up to simultaneous reversal of indexing,
\[
 n_t=\#\{d\in D_\ell:\ \langle -atd/p\rangle+
                      \langle -btd/q\rangle\ge1\},
 \qquad a\not\equiv0\bmod p,\quad b\not\equiv0\bmod q .
\]
Here \(D_\ell\) is the decomposition group in \(M/\mathbf Q\).
Its elements all equal \(1\bmod p\). Fix \(t\bmod q\) such that
\([-bt]_q=(q-1)/2\). Compare \(t\bmod p\) with
\([-at]_p=1\) and \(p-1\). The count is monotone in this change
and increases strictly at \(d=1\), since
\(1/p<(q-1)/(2q)<1-1/p\). This works also for \(p<q\).
Thus the ideal is not invariant under
\(\operatorname{Gal}(M/\mathbf Q(\xi))\).
It follows that \(T'\) and \(T_0\) cannot be isomorphic on \(G_M\).

## 3. A comparison at p with both summands allowed to be units

Put \(\lambda=\zeta-1,\ T=X-Y\), and use \(S=s^q\), a unit at \(p\).
Set
\[
       R=T+S\lambda V,\qquad W=s^p\lambda^{p/q} W_1 .
\]
The new roots have residues \(i\), because
\((r_i-T)/(S\lambda)\equiv i\bmod\lambda\). Thus over
\(\mathbf Q_p(\zeta,\lambda^{1/q})\) the smooth special curve is
\(W_1^q=V^p-V\), also the one at \(X=1,Y=0\).
On it the descent actions coincide, since \(s,S,T\) are rational.
The correspondence (2), divided by \(S^2\lambda^2\) after substitution,
reduces to
\[
           (V'-V)^2-i^2(T^2+4XY)/S^2=(V'-V)^2-i^2=0 .
\]
In this expansion
\(2-\zeta^i-\zeta^{-i}\equiv-i^2\lambda^2\bmod\lambda^3\).
The finite degree-two divisor on the affine chart therefore
specializes to the two translations, with ordinate fixed. This
identifies the RM markings on the two reductions; one can test on
differences of affine points and infinity. The deck actions and
polarizations also agree, giving a local \(O'\)-linear comparison
on Tate modules.

In fact \(\rho_0(g)\) is scalar in \(O'\) on the local group of
\(M\) at \(p\). It is already a multiplier in \(O\). The involution
\((V,W_1)\mapsto(-V,-W_1)\) commutes with the descent action of
this group, which on coordinates is the residue action times a deck
scalar, and it conjugates translation by 1 to translation by \(-1\).
It commutes with the deck group. It is therefore semilinear for
\(\sigma\), the involution in \(M/M'\). The multiplier belongs to
\(O'\). As a consequence the difference cocycle of **any** integral
\(O'\)-linear comparison is identically one on this local group.
Local restriction from \(L\) to \(M\) is injective on classes with
\(q\)-primary coefficients by the index at most two.

## 4. The successive obstruction groups

Suppose now that
\[
 q\nmid h^-(L),\qquad
 \big(\operatorname{Cl}(M')/(q,\,[\mathfrak P]:\mathfrak P\mid p)\big)^-=0.
                                                                  \tag{3}
\]
We describe the contradiction, subject to the local lemma below.
Let \(\rho',\rho_0\) be the two actions. Normalize the lattice
isometry \(\phi\) lifting the canonical identification so
\[
 U(g)=\phi\rho'(g)\phi^{-1}\rho_0(g)^{-1},\qquad
                U^*U=1,\quad\det_{O'}U=1,\quad U\equiv1\bmod\varpi.
\]
Indeed its initial determinant cocycle is trivial on \(G_M\) by §2.
Each grade of the principal units in \(O'\) is a twist of the
permutation module with basis \(\bar\zeta^i+\bar\zeta^{-i}\) under
\(\operatorname{Gal}(M/K)\), induced from a subgroup of order four.
It has zero \(H^1\) by Shapiro. Lift successively to express the
determinant as \(g(b)/b\) with \(b\equiv1\bmod\varpi\). Divide \(b\)
by the principal square root of \(b j(b)\), which is invariant, then
multiply \(\phi\) by the principal square root of the resulting unit.
This works even for \(q\mid p-1\).

The endomorphism lattice is \(O\oplus O\sigma\). For \(D\ge1\) suppose
all \(U-1\) have depth at least \(D\). Its digit of depth \(D\) is
a cocycle in the trace-zero skew lattice modulo the next depth.
Indeed \(U(gh)=U(g)(g\cdot U(h))\) under the conjugation action
through \(\rho_0\); to this precision the relation is additive and
both unitary and determinant conditions linearize.

The calculation of J, §§6.2–6.3 extends as follows. On \(T_0=O\) write
the pairing as \(\operatorname{Tr}(xj(y)\gamma)\), where
\(j(\gamma)=-\gamma\) and \(\gamma\) generates the inverse different
\(\varpi^{-(q-2)}O\). The diagonal skew trace-zero space consists of
\(x\) with \(j(x)=\sigma(x)=-x\), so is supported in even depths.
The off-diagonal lattice \(T\sigma\) is given by
\[
 T=\{\beta:\beta^\dagger=\beta\},\qquad
       \beta^\dagger=-\sigma(\gamma)\sigma j(\beta)/\gamma .
\]
Since \(q-2\) is odd, \(\varpi^{q-2}\gamma\) is fixed by \(j\)
modulo \(\varpi\), and \(j,\sigma\) agree on the residue algebra.
Thus the dagger at depth \(D\) is \(-(-1)^D\), giving full
off-diagonal pieces at odd depths only. The involution projectors
are integral since \(q\ne2\). The residual action on \(T_0/\varpi\)
is through a scalar cyclotomic twist and the permutation
\(\bar\zeta^i\mapsto\bar\zeta^{a i}\), where \(g(\zeta)=\zeta^a\);
this follows from the branch-point basis, as in J, Lemma 6.3.
Consequently the graded representations of \(G_K\) are
\[
 \begin{array}{ll}
 D\ {\rm odd}: &W=\operatorname{Ind}_{G_L}^{G_K}\mu_q,\\
 D\ {\rm even}:&\Theta=\operatorname{Ind}_{G_{L^+}}^{G_K}
                        \mathbf F_q(\chi_{L/L^+}),
 \end{array}                                                     \tag{4}
\]
since \(G_K\) acts on \(\xi\) by signs. No semisimple decomposition
of the full group ring is required. Multiplication by a uniformizer
of \(K\) at \(q\) raises depth by two.

**Local lemma at \(q\).** At even depth the class restricts to an
unramified class. At odd depth, identify the class under Shapiro and
Kummer theory, extending coefficients to \(k=\mathbf F_{q^f}\),
\(f=\operatorname{ord}_p q\). Use the induced coordinates from the
embeddings of the unramified coefficient algebra, as specified below.
The localizations at \(w\mid q\) lie in
\(F_w\subset k\otimes_{\mathbf F_q} L_w^\times/L_w^{\times q}\).
These spaces consist of unit classes, and the direct sum intersects
the \(j\)-fixed subspace trivially.

**Global conclusion from the local lemma.** At even depth use
Shapiro and the index two of \(G_L\) in \(G_{L^+}\).
The class is a minus homomorphism over \(L\) unramified everywhere
by §§2–3 and the local lemma, so zero by (3). At odd depth the
Kummer class has valuations zero modulo \(q\) everywhere, by the
unit condition at \(q\), the scalar comparison at \(p\), and
unramifiedness elsewhere. Its minus part vanishes. Indeed the
minus class group has no \(q\)-torsion by (3), and a unit divided
by its conjugate is a root of unity of order prime to \(q\) in
\(L\). Thus the Kummer class is real. The local lemma forces all
localizations at \(q\) to vanish. Those at \(p\) vanish by §3.

The last conditions (valuations, reality, local vanishing) descend
coefficient by coefficient to \(\mathbf F_q\). Each such class has
a representative in \(L^+\) by norm. Adjoining its \(q\)-th root
to \(M'\) gives an unramified extension split above \(p\), by taking
local norms from \(L/L^+\) at \(q,p\) and using the valuations
elsewhere. A nontrivial such extension would give a minus Artin
quotient excluded by (3). Hence each representative is already
a \(q\)-th power in \(L^+\) by norm, so the odd digit is also a
coboundary.

For a digit \(g\cdot z-z\) lift \(z\) to a trace-zero skew element
\(Z_0\) at that depth. Left multiplication by
\((1-Z_0/2)^{-1}(1+Z_0/2)\) preserves the isometry and determinant
and kills the digit. The product converges over all depths to an
equivariant isometry. This contradicts §2.

## 5. Residue characteristic q, the model and the CM weights

We give the local argument in detail since substituting a letter for
the number 5 in the comparison would miss several issues, in particular
the shallow even digits and the number of possible pole orders.

### 5.1. The model and the comparison modulo q

Put \(h=(q-1)/2\), \(F_*=\mathbf Q_{q^f}(\nu)\),
\(\nu^{(q-1)p}=-q\), \(\lambda=\nu^p\) and \(\pi_0=\nu^{2p}\).
Then \(\mathbf Q_q(\lambda)=\mathbf Q_q(\xi)\) by the usual tame
uniformizer calculation \((1-\xi)^{q-1}/(-q)\equiv1\bmod\varpi\).
The subfield \(\mathbf Q_q(\pi_0)=K_q\) has degree \(h\).
The local extensions used below have
\[
       L_w=\mathbf Q_{q^f}(\pi_0),\quad
       E=\mathbf Q_{q^f}(\lambda),\quad
       [F_*:E]=p,\quad [F_*:L_w]=2p .
\]
Here \(E\) is a coefficient field as well as a local field.
On \(B_u\) with \(v_q(u)\ge2\) put \(b=u/\nu^{2q}\),
\(R=\nu^q t\),
\(W=(1+u^p)^{(q-1)/q} (-(1-u^p)^{1/q})(1+\lambda w)\)
using principal roots. Then
\[
 \frac{(1+\lambda w)^q-1}{\lambda^q}
                  =(u^p-1)^{-1} D_p(t,-b).
\]
The left side reduces to \(w^q-w\), the right to \(-t^p\).
The weighted closure with weights \(q,p,1\) is smooth and proper,
with one point at infinity, as in J, Lemma 5.3 (coprime weights
and a unit leading coefficient). On the special fiber the deck
automorphism translates \(w\) by \(\overline{(\xi-1)/\lambda}\);
the correspondence (2) gives the sum \(t\mapsto\bar\zeta^{\pm i}t\).
The descent data scale \(t,w\) by \((\nu/g\nu)^q,\lambda/g\lambda\)
on coordinates under Galois on points. All are independent of \(u\).
This gives crystallinity over \(F_*\) and identical marked special
fibers.

Use J, Lemma 8.4, which is stated for any odd residue prime,
on the family obtained by replacing \(u\) by \(u z/\nu^m\) over
\(\mathcal O_{F_*}[[z]]\), with \(m=qp+1\). Its hypotheses hold:
\(m>q e(F_*)/(q-1)=qp\) and
\[
 2-\frac{qp+1}{(q-1)p}>\frac{2q}{(q-1)p}
        \qquad\text{since } (q-2)p>2q+1 .
\]
The inequality ensures integral coefficients in the displayed
model, with the scaled Dickson parameter in the maximal ideal.
The resulting curve is smooth by properness and the special fiber.
The distinguished sections in weighted coordinates are
\([\,\zeta^i-(uz/\nu^m)\zeta^{-i}:-1:\nu\,]\), corresponding to the
finite branch points. The correspondence, the deck automorphism and
the section at infinity specialize on both fibers by the displayed
equations, and the descent data send \(z\) to
\((g\nu/\nu)^m z\). As in J, Proposition 8.5, functoriality supplies
an isomorphism of the finite flat \(q\)-torsions compatible with
markings and descent data, inducing the prescribed residual
identification. In particular on the Galois modules there is a
local equivariant comparison **modulo \(\varpi^{q-1}\)**.
We only need the finite flat identification modulo \(\varpi\)
for the induction on integral models below.

### 5.2. Weights

The CM type of \(B_0\) is read from the differentials
\(R^{j-1}dR/W^i\), \(1\le i<q,\ 1\le j<pi/q\).
Index embeddings by \((t_p,t_q)\in(\mathbf Z/p)^\times\times
(\mathbf Z/q)^\times\). With our deck action the criterion is
\([t_p]_p/p<[-t_q]_q/q\). Write the CM Galois character on \(G_M\)
as \(\psi\) and \(\Psi=\psi/(\sigma\psi)\).
As in J, Lemma 6.1, the weight at an embedding indexed by \(s\)
is the difference of the two type indicators at \(s^{-1}\)
and \(\sigma s^{-1}\) (cyclotomic weight \(+1\)).
For a fixed residue component \(i\in\mathbf Z/f\), put
\[
 y_i=[r^{-1}q^{-i}]_p/p,
\]
where \(r\) corresponds to the chosen prime, with the labeling of
J, §6.5. Among the \(h\) embeddings of \(L_w\) over component \(i\)
the numbers of weights \(+1,-1\) on the off-diagonal character
\(\Psi^\flat\) are
\[
         n_i^+=\max(h-\lfloor q y_i\rfloor,0),\qquad
         n_i^-=\max(\lfloor q y_i\rfloor-h,0).
                                                                  \tag{5}
\]
Indeed the thresholds for \(+1\) are \(y_i<b/q\), and for \(-1\)
are \(y_i>1-b/q\), with \(1\le b\le h\). They repeat twice on
\(E\). There are no weights of both signs in any one component.
In the notation of J, \(\Psi^\flat\) is the action on \(T\) of
\(G_L\), where \(T\) is rank one over
\(\mathcal O_L\otimes\mathbf Z_q\), by descent for \(\dagger\)
on the rational space and torsion-freeness on the lattice.
It reduces to the cyclotomic character \(\omega_q\) by (4).
It is crystalline on \(G_{F_*}\), where it agrees with \(\Psi\).
After extending scalars from \(\mathcal O_{K_q}\) to
\(\mathcal O_{L_w}\), the unramified algebra
\(\mathcal O_L\otimes_{\mathcal O_K}\mathcal O_{L_w}\)
splits by all embeddings over \(K\). The resulting induced module
has the above character on the chosen summand. We use this
identification both globally and in restriction to local groups.

Two numerical facts used below now hold for every \(q\).
First \(d_w=\sum_i n_i^+<hf\), because the largest element of any
coset of \(\langle q\rangle\bmod p\) exceeds \(p/q\)
(multiply by \(q\) if not). Second, set \(s_1(i)=2pn_i^+\),
\(s_2(i)=2pn_i^-\). The unique rational cyclic solution to
\[
 a_{i-1}=q a_i+s_1(i-1)-s_2(i-1)
\]
is \(a_i=p(2y_{i-1}-1)\), since
\(q y_{i-1}-y_{i-2}=\lfloor qy_{i-1}\rfloor\).
In particular \(a_i\) is an odd nonzero integer with \(|a_i|<p\).
Conjugation \(j\) interchanges the positive and negative sets.

## 6. Proof of the local lemma

### 6.1. Integral input and uniqueness of the comparison on models

Use the general integral facts (K1)–(K4) of J, §8.4 at the odd prime
\(q\). These concern the contravariant Breuil–Kisin module of a
lattice in a crystalline representation, tensor products and duality,
height-one models for finite flat modules, their comparison on the
tower adjoining all \(q\)-power roots of \(\nu\), and passing to
subobjects and quotients. The external inputs here include
[Kisin's classification](https://doi.org/10.1007/978-0-8176-4532-8_7),
[Breuil, Theorem 3.4.3](https://doi.org/10.2969/aspm/03610051),
[Gee–Liu–Savitt, Lemma 2.2.3](https://arxiv.org/abs/1309.0527)
for the rank-one matrices, and
[the tame descent data](https://doi.org/10.1017/fms.2024.4).
We use the normalization of J. We describe the changes to the
calculation since finite flat models need not be unique in this
ramification range.

At a fixed prime over \(q\) split the two CM lines after extension
of the coefficient ring to \(\mathcal O_E\). Their characters on
\(G_E\) are \(\psi,\psi^\sigma\). For \(f\) even the coefficient
extension is unramified quadratic and its involution exchanges the
lines and shifts the residue components by \(f/2\). For \(f\) odd
the two primes of \(M\) over the prime of \(M'\) give distinct lines
without extending coefficients. The two lines have equal residual
characters over \(G_E\). In both cases the whole local group
\(\Gamma=G_{K_q}\) preserves the two lines semilinearly in the split
description. In the even case this uses \(x\otimes y\mapsto
(xy,\sigma(x)y)\) and commutativity of the field automorphisms.

Choose a crystalline character \(\chi\) of \(G_E\) with weights
one exactly where the difference of CM weights is \(-1\) and zero
elsewhere. Twist both representations by \(\chi/\psi^\sigma\).
The two CM characters become \(\Psi\chi,\chi\), with weights in
\(\{0,1\}\) and disjoint weight-one sets. The other representation
has the same labeled weight multisets by the determinant and original
weights in \(\{0,1\}\). Thus both twists have height one over \(F_*\).
The twist is made on the two free crystalline lattices. On lattices
of endomorphisms it cancels. More explicitly the untwisted module
tensored with the rank-one module of \(\chi\) equals the twisted
one tensored with that of \(\psi^\sigma\), inside the common étale
module, by integral tensor compatibility. This allows us to compare
lattices using the twisted height bounds while using the untwisted
pairing and descent data.

Use \(v\) for the Breuil–Kisin variable, to distinguish it from the
curve parameter \(u\). The CM matrix is diagonal with entries
\(A_1,A_2\), each a unit constant times the product of
\(v^p-\tau(\lambda)\) over its weight-one embeddings at the residue
component in question. Thus \(A_1 A_2\) divides
\(\mathcal E(v)=v^{(q-1)p}+q\); one entry is a unit on each component.
Reduction modulo \(\varpi\) gives monomials of degrees \(s_1,s_2\)
from (5). The rank-one bases have pure descent types for the order
\(p\) group over \(E\). The equal residual characters identify the
étale lines by \(v^{a_i}\) times a nonzero constant on component \(i\),
using the recurrence in §5.2. Indeed the ratio of their monomial
Frobenius matrices forces the recurrence on valuations of a
comparison, and the residual unit part is constant by iterating
Frobenius. The descent types therefore allow only powers divisible
by \(p\) in the diagonal entries of endomorphisms, and powers
congruent to \(a_i,-a_i\bmod p\) in the 12 and 21 entries.

Suppose a normalized local lattice isometry agrees with the Galois
action through depth \(D\) (that is, modulo \(\varpi^D\)), and
reduces to the canonical identification. We show by induction that
the induced comparison modulo \(\varpi^D\) identifies the finite
flat models over \(F_*\). The base at depth one was proved in §5.1.
Two lifts from depth \(r\) to \(r+1\) of the same lattice in the fixed
étale module differ by \(1+\varpi^r H\), where each entry of \(H\)
is a Laurent principal part on each component, as in J, §8.4.
Frobenius stability implies that
\(\varphi(H_{ab})\bar A_a-\bar A_b H_{ab}\) is integral.
A largest diagonal pole has order \(N\ge p\); the resulting pole
order \(qN\) cannot be canceled by another pole of order at most
\(N\) or absorbed by a degree at most \((q-1)p<qp\). So the
diagonal is zero. Write \(H_{12,i}=v^{a_i}\delta_i(v^p)\) and absorb
the constant of the comparison of residual lines in this expression.
Then with \(z=v^p\),
\[
    \varphi(\delta_{i+1})-\delta_i
       \in z^{[a_i<0]-s_2(i)/p}k[[z]] .
\]
A largest positive pole order \(N'\) would give a pole of order
\(qN'\), exceeding \(N'\) and \(q-1\). Thus the \(\delta_i\) are
integral. Only the monomial \(v^{a_i}\) at \(a_i<0\) can contribute.
The 21 entry similarly has at most \(v^{-a_i}\) at \(a_i>0\).

We detail why the signs excluding these entries do not change with
\(q\). An inertia element of \(\Gamma\) inverting \(\xi\) acts by
\((-1)^r\) on each permitted principal part at depth \(r\).
For the adjoint, in the even \(f\) case identify an endomorphism
defined over the smaller coefficient ring by its 12 entry, so that
the 21 entry is determined by the coefficient involution. In these
coordinates the adjoint acts by \((-1)^r\) as well. For \(f\) odd
it acts by this same sign on the two entries separately. To verify
the multipliers, each operation preserves the component after this
identification, is linear on the residual scalars, and preserves
descent type. The unit multipliers beyond their constants have
strictly positive exponents divisible by \(p\), so give integral
terms since \(|a_i|<p\). At depth zero the residual involution
\(\bar\sigma\) supplies all the nonzero monomials just found. It
exchanges the two étale lines, commutes with the residual local
action and is self-adjoint since \(\sigma(\gamma)/\gamma\equiv1\).
The compatibility of descent and duality with the étale module
therefore fixes the constants at \(+1\). More explicitly for even
\(f\) the adjoint in the 12 description uses \(\sigma j\), which
fixes the residue field. For odd \(f\) the lines are isotropic,
and the adjoint of the 12 entry \(b\) is \(-j(bh_{12})/h_{12}\)
with \(v_\varpi(h_{12})=-(q-2)\), odd, giving sign \(+1\) at zero;
the same applies to the other entry. Each new factor of
\(\varpi\) then contributes \(-1\) both for inertia and for the
adjoint. This is the principal-part calculation of J, Lemmas
8.9–8.10 and 8.13. It uses only tame descent and the single inertia
element, including when \(q\mid f\).

At odd \(r\) the required inertia invariance is impossible for a
nonzero difference. At even \(r\) self-duality of the two lattices
requires \(H+H^*=0\) modulo integral entries, which is impossible
for a nonzero self-adjoint difference. Here self-duality on the
torsion lattices is with the scaled trace pairing of J, §8.4, given
by \(\operatorname{Tr}(\varpi^{-r-1}h(x,y))\bmod\mathbf Z_q\)
at depth \(r+1\), so the first-order adjoint test is on
\(\varpi^r H\). This proves the induction. Untwisting and twisting
as above gives the corresponding identification of the twisted
modules.

### 6.2. What a leading digit can be

Use the resulting basis lifts on the twisted module of \(T'\).
The Frobenius matrix is
\[
            \operatorname{diag}(A_1,A_2)+\varpi^D Y,
                 \qquad \det=\text{unit}\cdot A_1 A_2 ,
\]
by the determinant equality on \(G_M\) and tensor compatibility.

For an odd digit use the preimage of the second line modulo
\(\varpi^D\) in the Galois lattice. On the contravariant module
replace the first basis vector by \(\varpi^{-D}\) times that vector.
Modulo \(\varpi^D\) the new matrix is lower triangular with diagonal
\(A_1,A_2\) and entry \(Y_{21}\). Lift that entry integrally, keeping
the exact diagonal entries. This gives a height-one module:
\(\mathcal E(v)\) times its inverse is integral since \(A_1 A_2\)
divides \(\mathcal E(v)\). Thus it gives a crystalline extension,
with the desired lines in the correct order. More explicitly the
second basis vector of the module spans the submodule giving the
quotient Galois character \(\chi\), and the functionals vanishing
on it give the subcharacter \(\Psi\chi\). In the Galois lattice
the latter is the line generated by \(\varpi^D\) times the first
lift, modulo \(\varpi^D\) times the new lattice. Its extension
class is the 12 entry of \((U-1)/\varpi^D\). The identification
on the tower of \(q\)-power roots of \(\nu\) identifies the extensions
over \(F_*\) by full faithfulness on finite flat representations.
Interchange the two lines for the 21 entry. This is the calculation
in J, Theorem 8.12(i) and Proposition 8.14, through the construction
of the lifts over \(F_*\).

Thus for \(B=\varpi^D O\sigma\) the off-diagonal class modulo
\(\varpi^{2D}\), restricted to \(F_*\), lifts to
\(H_f^1(F_*,B)\). To see the coefficient convention, for even \(f\)
the 12 entry identifies this lattice at a prime of \(M'\) with
\(\varpi^D\mathcal O_E(\Psi)\) over \(G_E\), while for odd \(f\)
the two entries give \(\Psi,\Psi^{-1}\) separately. As in
[the split comparison](split_comparison.md), average **only over**
\(\operatorname{Gal}(F_*/L_w)\) of order \(2p\), then project to
the skew summand. The projection \(Z\mapsto(Z-Z^*)/2\) commutes
with the local action and preserves the class since \(U^*U=1\).
Divide by \(\pi_0^{(D-1)/2}\) and reduce on \(T\) modulo \(\pi_0\).
After extending the unramified coefficient ring and evaluating on
the summand for \(w\), this gives the local Shapiro class in
\[
 F_w=\operatorname{im}\big(
    H_f^1(L_w,\mathcal O_{L_w}(\Psi^\flat))
     \to H^1(L_w,k(\omega_q))\big).
\]
The notation on the coefficient ring uses the fixed unramified
splitting field for the coefficients over \(K_q\). It is isomorphic
to \(L_w\). The argument works for all choices of \(w\).

For even \(D\ge q-1\), evaluate the determinant at each root of
\(A_1\) where \(A_1\) is not a unit. Then \(A_2\) is a unit, and
\(Y_{11}\) there has \(\varpi\)-valuation at least \(D\).
The distinct roots of \(\mathcal E\) have pairwise differences
of valuation \(1/p\), since their ratios are roots of unity of
order prime to \(q\). Interpolation of the remainder modulo
\(A_1\) loses at most \(((q-1)p-1)/p<q-1\).
Consequently \(Y_{11}\equiv b A_1\bmod\varpi\) on every component.
Use the preimage of the first Galois line modulo \(\varpi^D\).
The matrix in the module basis \(f'_1,\varpi^{-D} f'_2\) now has
21 entry \(\varpi^{2D}Y_{21}\), hence is upper triangular modulo
\(\varpi^{2D}\). The first submodule gives the quotient Galois
character on the first line, equal to
\((1+(U-1)_{11})\Psi\chi\) to that precision. Indeed the functionals
vanishing on \(f'_1\) contain the second lift multiplied by
\(\varpi^D\), since its unscaled value on \(f'_1\) is divisible by
\(\varpi^D\). They agree with that line by the equal ranks.
The quotient's matrix modulo \(\varpi^{D+1}\) is
\(A_1(1+\varpi^D b)\). The part of \(b\) in \(v k[[v]]\) is removed
by a change of basis using the convergent sum of its Frobenius
iterates. What remains is an unramified twist. Full faithfulness
again identifies the character over \(F_*\), so the diagonal
digit is unramified there, likewise for the other line. Its
restriction to inertia is therefore a coboundary over \(K_q\)
by the inertia index \(2p\).

For even \(D<q-1\), use instead the comparison modulo
\(\varpi^{q-1}\) of §5.1. Work modulo \(\varpi^{D+1}\).
If \(C\) is the ratio of \(\phi\) to that local comparison, then
\(C\equiv1\bmod\varpi\) and
\(U(g)=C(g\cdot C)^{-1}\) on \(\Gamma\). Normalize \(C\) to be
unitary and of determinant one without altering this identity.
Indeed \(C^*C\) is invariant since \(U\) is unitary, so right
multiply by \((C^*C)^{-1/2}\), then by the principal inverse square
root of the invariant determinant. The off-diagonal part of \(C\)
has depth at least \(D\). Otherwise its first digit has odd depth
by the rank-two adjugate identity in [the one-group argument](off_diagonal.md)
and is fixed by \(\Gamma\) since \(g\cdot C\equiv C\bmod\varpi^D\).
But \(W^\Gamma=0\) since \(\mu_q\not\subset L_w\).
On wild inertia the diagonal part of \(C\) is fixed by the field
action on \(O\), and multiplication of two off-diagonal terms has
depth at least \(2D\). Thus the diagonal digit vanishes on wild
inertia. On tame inertia it is a homomorphism to a \(q\)-group,
since inertia acts trivially on \(\Theta\). It is zero. This
treats all even depths, without using interpolation at a depth
where the denominator loss could be too large.

### 6.3. The local finite subspaces

We finish by verifying the two asserted properties of \(F_w\).
The argument follows J, Propositions 6.8 and 6.12, with the full range
of allowed pole orders for \(q\). For an unramified character \(\mu\)
congruent to 1 let \(F_{w,\mu}\) denote the same space with
\(\Psi^\flat\mu\) in place of \(\Psi^\flat\).
It has dimension \(d_w\) over \(k\): the residual character has
no invariants since \(\xi\notin L_w\), so the integral \(H^1\)
has no torsion, and its finite subgroup, defined by preimage from
the vector space, is saturated. The Bloch–Kato dimension formula
for a de Rham character gives the number of positive weights, since
there are no invariants. Here \(H_f^1\) is the finite local condition
defined using the crystalline period ring.

Let \(\pi\) vary through \(\pi_0\) times principal units in \(L_w\),
put \(F=L_w(\pi^{1/(2p)})\), and let \(F_\infty\) be obtained by
adjoining the successive \(q\)-power roots of that uniformizer.
As \(2p\) is a unit, \(F=F_*\) up to the choices of roots. Use the
field-of-norms restriction
\[
   {\rm res}_\pi:H^1(L_w,k(\omega_q))\longrightarrow
        k\otimes_{\mathbf F_q} k_0((v))/(\varphi-1),
                         \quad k_0=\mathbf F_{q^f}.
\]
Its kernel is the line \(k[\pi]\), by the cyclotomic Kummer kernel
on this tower (J, (6.2), using [Gee–Liu–Savitt, §5](https://arxiv.org/abs/1309.0527)).
Indeed restriction to \(F\) has prime-to-\(q\) degree, and over \(F\)
the kernel corresponds to the uniformizer whose successive roots
define the tower. The basis symbol \((i,N)\) denotes \(v^{-N}\)
at the indicated residue component of \(k\otimes k_0\).

The common image of the \(F_{w,\mu}\) is
\[
  S_\pi=\operatorname{span}\{(i,(2b-1)p):1\le b\le n_i^+\}.
                                                                  \tag{6}
\]
Here is the calculation. Twist the two rank-one characters by a
character of weight one exactly on the negative set as in §6.1,
now over \(L_w\). Their height-one matrices over \(F\) have
degrees \(s_1(i),s_2(i)\) as before. The two products of linear
factors are disjoint factors of the Eisenstein polynomial, so
every integral triangular off-diagonal entry gives a crystalline
extension over \(F\). The residual étale extension is given by
dividing this entry by the positive-line matrix times the
monomial comparing residual lines. In detail, in the notation of
J, Proposition 6.8(a), if
\(\varphi(\vartheta)A_- = A_+\vartheta\) on residual lines, then
a change by \(\vartheta x\) changes that entry by
\(A_+\vartheta(\varphi(x)-x)\). The exponent of \(\vartheta\) is
\(-a_i\), so every pole order \(0<N\le s_1(i)-a_i\) prime to \(q\)
occurs by choosing a suitable monomial on that component.
Invariants for \(\operatorname{Gal}(F/L_w)\) descend by averaging
since its order is \(2p\). On a pole of order \(N\) the invariance
condition is \(N\equiv p\bmod2p\), since the action on the
uniformizer is by \(\mu_{2p}\) and the residual twist is the sign
on this group. The same condition holds on all residue embeddings,
since the Frobenius powers permute the primitive \(2p\)-th roots.
Using \(|a_i|<p\) gives the orders in (6), all prime to \(q\)
since \(2b-1\le q-2\). These symbols are independent by pole
orders in the Artin–Schreier quotient. There are precisely \(d_w\)
of them, proving (6) and injectivity on every \(F_{w,\mu}\).
An unramified twist changes the lift constants but neither the
residual matrices nor the weights. Transport by \(j\) replaces
the positive sets by the disjoint negative sets. It follows using
(6) and injectivity that the direct sum of the \(F_w\) meets the
\(j\)-fixed part trivially, also when \(j\) exchanges places.

There is a short way to remove the possible valuation component.
Put \(V_\pi={\rm res}_\pi^{-1}(S_\pi)\), of dimension \(d_w+1\).
All \(F_{w,\mu}\) are contained in **every** \(V_\pi\). If two
differed their sum would be the whole \(V_\pi\) for every \(\pi\).
This common space would contain every \([\pi]\), hence the class
of \(\pi_0\) and all unit classes. This is impossible by
\(d_w<hf\) since the units modulo \(q\)-th powers have dimension
\(hf=[L_w:\mathbf Q_q]\). Thus all these twists have the same
finite image.

For completeness, let \(\delta=\chi_{\rm cyc}/\Psi^\flat\) be
the dual character. It is congruent to 1 and is nontrivial,
since not all weights of \(\Psi^\flat\) are \(+1\).
Take the minimal valuation \(a>0\) of \(\delta(g)-1\) in
uniformizer \(\pi_0\), and let \(\bar y=(\delta-1)/\pi_0^a\bmod\pi_0\).
The invariant class of \(\pi_0^{-a}\) modulo the integral dual
lattice has connecting class killed by \(\pi_0^a\), with reduction
\(\bar y\). Cup products of this class with integral \(H^1\)
vanish because \(H^2(L_w,\mathcal O_{L_w}(1))\) is torsion-free.
For the twist taking arithmetic Frobenius to \(1+\pi_0^a\),
the corresponding dual class reduces to \(\bar y-{\rm unr}\),
where \({\rm unr}({\rm Frob})=1\). The common finite image is
orthogonal to both classes and hence to \({\rm unr}\). By local
reciprocity this is exactly the zero-valuation condition.

This proves the local lemma and completes the proposed comparison.
The main items for independent verification are the integral
Breuil–Kisin comparison with descent and polarizations in §6.1,
and the integral lifting of extension classes in §6.2. The arithmetic
tests on class groups do not verify these geometric inputs.

