# The split exponent prime in the fifth-power comparison

**Status.** This note proposes an extension of the comparison method
of [Jaswal, *The generalized Fermat equation \(x^p+y^p=z^5\) and relative
class numbers*](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf)
(J below) beyond its stated hypothesis \(p\not\equiv1\bmod5\).
The proposed extension needs scrutiny of the transfers of J's local
arguments. In particular it is **not** a direct invocation of J's
Theorem 9.2. The results claimed here are paper deductions, with the
underlying comparison geometry and integral \(p\)-adic Hodge theory
taken from J and its references.

Let \(p\equiv1\bmod5\) be prime, \(K=\mathbf Q(\sqrt5)\),
\(M=\mathbf Q(\zeta_{5p})\), \(M'=\mathbf Q(\zeta_5,\zeta_p+\zeta_p^{-1})\),
\(L=K(\zeta_p)\). Denote complex conjugation by \(j\) and the nontrivial
element over \(M'\) by \(\sigma\), so \(L=M^{\langle\sigma j\rangle}\).
Let \(A_p(M')\) be the minus part under \(j\) of
\(\operatorname{Cl}(M')/5\) modulo the images of the primes over \(p\).

**Proposed criterion.** If \(5\nmid h^-(L)\) and \(A_p(M')=0\), the
equation \(a^p+b^p=c^5\) has no nonzero primitive signed solution with
\(10p\mid ab\).

For \(p\ge13\) a sufficient condition for excluding **all** solutions
of this signature is
\[
  5\nmid h^-(L),\qquad v_5(h^-(M'))=v_5(p-1),\qquad
  \left((1+\sqrt5)/2\right)^{(p-1)/5}\ne1\pmod p.             \tag{1}
\]
Indeed [the location result](repeated_fifth.md) leaves \(10p\mid ab\)
or \(5\mid c\). In the second case \(5\mid a+b\), so
[the split descent, Theorem 2](projective.md) applies. That note
also proves \(A_p(M')=0\) under the middle condition of (1).

## Outline of the comparison and scope of the modifications

Use the data in [the one-group note](off_diagonal.md) up to the
definition of the local conditions. We work here with the full
difference \(U-1\) and **both** graded pieces of J, Theorem 7.2.
The conditions at 5 need to be checked component by component.
The modifications are these.

1. Normalize the determinant by successive approximation in an induced
   module, since averaging over \(\operatorname{Gal}(M/K)\) is unavailable.
2. At \(p\) show that the local comparison makes the difference
   identically zero over the completion of \(M\), even on Frobenius.
3. At 5 use the comparison before the final averaging in J, §8.6.
   Average over an extension of degree \(2p\) **after** restricting to
   \(L_w\). This handles \(5\mid f=\operatorname{ord}_p5\) as well.
4. Use the split condition at \(p\) on the real Kummer class. This
   removes the forced minus classes of primes above \(p\) from the test.

Here are the proof details. In references to J with the old restriction
on \(p\), we refer to the indicated arguments, specifying how each
dependence on the restriction is handled.

### Geometry, good reduction and the residual comparison

Label the summands so \(5\mid b\). Then \(25\mid b\) by (3) of
[the location note](repeated_fifth.md). The curves are
\[
 D_u : Y^5=(1+u^p)^4\prod_{k\bmod p}(R-\zeta_p^k+u\zeta_p^{-k}),
 \qquad D_0:Y^5=R^p-1,
\]
and \(D_{b/a}\) identifies with
\(D_{\rm sol}:Y^5=D_p(R,-ab)-a^p+b^p\) by the change
\(R_{\rm sol}=aR,\ Y_{\rm sol}=a^pY/c^4\).
Here \(D_p\) is the Dickson polynomial.
Use \(T'=T_5\operatorname{Jac}D_{\rm sol}\) and
\(T_0=T_5\operatorname{Jac}D_0\) with their \(G_K\)-actions.
Write \(\varpi=1-\zeta_5\), \(O=\mathcal O_M\otimes\mathbf Z_5\)
and \(O'=\mathcal O_{M'}\otimes\mathbf Z_5\).

The quotient and correspondence of J, Proposition 5.1 and §5.3,
use the Bézout relation for \(5,p\), the involution interchanging
two pairs of branch points, and nondivisibility of the degree by
5. They apply verbatim. The points of the branch locus give the
canonical polarized residual identification by J, Lemma 5.2. In
particular the single relation on those points is removed by the
augmentation quotient for \(\mathbf Z/p\), which uses \(p\) invertible
modulo 5. The argument of J, §§5.6–5.8, supplies the following.

* Both representations are unramified outside \(5,p\). The model at
  a prime of \(c\) uses the branch exponents \(3p+5,2p,3p-5,-8p\)
  modulo \(5p\), a tame cover there. The first and third exponents are
  units modulo \(5p\), since \(p\ne5\). At 2 use \(2\mid ab\), so
  \(2\nmid c\). The auxiliary determinant specialization in Lemma 5.9
  uses the separate stable model of Proposition 5.6 at 2.
* The determinants over \(O'\) coincide on \(G_M\). The local
  exponents in Lemmas 5.8–5.9 are unchanged. The last deduction of
  \(\epsilon=-1\bmod p\) needs \(p\nmid10\).
* The modules are **not** isomorphic on \(G_M\). In J, Lemma 5.10
  and Proposition 5.11 a prime \(\ell\mid(a^p+b^p)/(a+b)\) exists
  and is \(1\bmod p\), with \(\ell\nmid10p\). At such a prime the
  stable model supplies an eigenvalue in \(\mathbf Q(\zeta_5)\) on
  the solution side. For the CM side the Jacobi-sum ideal argument
  compares the fractions \(1/p,1-1/p\) with the interval
  \([1/5,4/5]\). It requires \(p>5\), with no congruence on \(p\).

### Normalization without averaging

By J, Lemma 5.12(a,b), lift the residual identification to a
polarized \(O'\)-linear isometry \(\phi:T'\to T_0\).
Its determinant difference \(\delta(g)\) is a cocycle inflated from
\(H=\operatorname{Gal}(M/K)\) with values in \(1+\varpi O'\).
For each \(r\ge1\) we have
\[
 H^1\big(H,(1+\varpi^r O')/(1+\varpi^{r+1} O')\big)=0 .
\]
Indeed the graded space is \(O'/\varpi\) twisted by the \(r\)-th
power of the mod-5 cyclotomic character. The sums
\(\bar\zeta_p^i+\bar\zeta_p^{-i}\), \(1\le i\le(p-1)/2\), form a
basis. This follows either by reduction of the cyclotomic basis
\(\zeta_p,\dots,\zeta_p^{p-1}\) and taking invariants under inversion
or by the degree-\((p-1)\) cyclotomic relation. The basis is permuted
transitively with stabilizer of order four in \(H\). After twisting
we still have a module induced from that stabilizer, whose positive
cohomology vanishes by its order. Apply Shapiro's lemma.
Solve for \(\beta\) in \(\delta(g)=g(\beta)/\beta\) one digit at a
time, converging in \(1+\varpi O'\). As \(\beta j(\beta)\) is fixed,
divide by its principal square root. Then \(s=\beta^{1/2}\) is
unitary and \(s\phi\) is normalized, as in J, Lemma 5.12(c).

### Scalar action at the prime p

The proof of J, Proposition 5.5 applies at \(u\in p\mathbf Z_p\).
Its formula reducing the models to
\[
                              W^5=V^p-V                     \tag{2}
\]
uses \(\lambda=\zeta_p-1\), \(R=1+\lambda V\),
\(Y=\lambda^{p/5}(1+u^p)^{4/5}W\); all estimates there require only
\(p>5\). The endomorphism \([\zeta_5]\) is now defined over
\(\mathbf Q_p\) already. The correspondence \(\Phi_i\) still reduces
to the sum of translations by \(i,-i\), using the same family argument.
When \(p\mid a\), first use the symmetry of J, Lemma 9.1.
Thus there is a local \(O'\)-linear comparison as before.

We need more than bounded inertia. For \(g\) in the local group
\(G_{M_v}\), \(v\mid p\), the descent action in (2) is the residue
Galois action together with multiplication of \(W\) by a fifth root
of unity. Indeed \(g\) fixes \(\lambda\). This commutes with the
involution \(I:(V,W)\mapsto(-V,-W)\), which is defined over
\(\mathbf F_p\). The CM generator \(\zeta_p\) of the special fiber
of \(D_0\) acts by \(V\mapsto V+1\), as follows by substituting
\(R\mapsto\zeta_p R\). The involution \(I\) conjugates this generator
to its inverse and commutes with \(\zeta_5\). On \(T_0\), which is free
of rank one over \(O\), \(I\) is therefore \(\sigma\)-semilinear.
But \(\rho_0(g)\) is multiplication by an element of \(O^\times\)
commuting with \(I\). It belongs to \(O'^\times\).

It follows for **any** \(O'\)-linear comparison \(\phi\) that
\[
          U(g)=\phi\rho'(g)\phi^{-1}\rho_0(g)^{-1}=1
                   \qquad(g\in G_{M_v}).
\]
Indeed comparing \(\phi\) to the local equivariant isomorphism only
conjugates the scalar. Here \(\mu_5\subset\mathbf Q_p\) implies
\(M_v=L_{v|L}\). Under Shapiro, the resulting local classes on \(L\)
are zero at every prime over \(p\). This argument bypasses the
Sylow-subgroup step in J, Theorem 7.2.

### Local conditions in residue characteristic 5

The graded calculation in J, §§6.1–6.3 uses the étale quadratic
algebra \(O/O'\) and the two involutions. It is independent of
\(5\mid p-1\). In particular the degree-\(D\) digit of a normalized
\(U\equiv1\bmod\varpi^D\) is a cocycle in
\[
 \begin{array}{ll}
 D\ \text{odd}:& W=\operatorname{Ind}_{G_L}^{G_K}\mu_5,\\
 D\ \text{even}:& \Theta=\operatorname{Ind}_{G_{L^+}}^{G_K}
                                \mathbf F_5(\chi_{L/L^+}).
 \end{array}
\]
The permutation basis used here is the full regular basis before taking
the minus part in the second line. Only the order-two involution needs
to act semisimply. For local descriptions we use scalar extension to
\(k=\mathbf F_{5^f}\), identifying the induced summands by evaluation
at the embeddings, as in J, Proposition 6.6. Use the same identification
globally and locally. There is no division by \(f\) in the integral
splitting of the unramified coefficient algebra by its embeddings.

We spell out which parts of the local argument survive if \(5\mid f\).
Fix \(w\mid5\) in \(L\), so \(L_w=\mathbf Q_{5^f}(\sqrt5)\).
Write \(\tilde F=\mathbf Q_{5^f}((-5)^{1/(4p)})\). The ramification
index over \(K_5\) is \(2p\); the unramified degree is \(f\).

* The model, specialization and isomorphism modulo 5 of J, §§8.1–8.3
  use \(v_5(b/a)\ge2\), \(e(\tilde F/\mathbf Q_5)=4p\),
  \(5p+1>5e/4\) and the descent data on individual automorphisms.
  The lifting in Lemmas 8.3–8.4 is by uniqueness, without averaging.
  At \(D=2\), Lemma 7.1 thus applies unchanged. Its vanishing of the
  invariants at the first digit uses the order-two inertia action.
* In §§8.4–8.7 the recurrence of Lemma 6.2 uses \(5^f-1\), a 5-adic
  unit. The exponents \(a_i=p(2x_{i-1}-1)\) are odd and satisfy
  \(0<|a_i|<p\). The calculation of principal parts in Lemma 8.7
  and the sign calculation in Lemma 8.9 use the cyclic tame inertia
  actions and the adjoint, not a splitting into characters of the
  unramified Galois group. In particular the obstruction space in
  Lemmas 8.10 and 8.13 vanishes by a **single inertia element** at
  odd depth and by the adjoint at even depth. In the even \(f\)
  case the extra coefficient extension in this argument is unramified
  quadratic. Thus the lifting of isometries to torsion Breuil–Kisin
  modules in Propositions 8.11 and 8.14, by induction on the depth,
  still goes through.
* At even \(D\ge4\), use Steps 1–4 of J, Theorem 8.12(ii), or of
  Theorem 8.15 for odd \(f\). These work over \(\tilde F\). The
  digit is unramified there. Descent of this statement on inertia
  only involves index \(2p\), so the diagonal class is unramified
  over \(K_5\). There is no need for an integral comparison of the
  full diagonal Bloch–Kato group. In particular we do not use the
  prime-to-5 assertion about the decomposition group in the proof
  of J, Proposition 6.6(c).
* At odd \(D\), use Theorem 8.12(i) **up to the paragraph headed
  "Descent to \(K_5\)"**, and for odd \(f\) the two extensions in
  Proposition 8.14. The construction uses the two disjoint sets of
  weight-one embeddings. The product \(A_1A_2\) divides the
  Eisenstein polynomial componentwise, allowing the triangular lift
  with the chosen off-diagonal term. It produces the integral
  crystalline lift of the off-diagonal class over \(\tilde F\).
  In particular for the off-diagonal lattice
  \(B=\varpi^D O\sigma\) it produces a class in
  \(H^1_f(\tilde F,B)\) lifting the restriction of the cocycle
  modulo \(\varpi^{2D}\).
  Average that class under \(\operatorname{Gal}(\tilde F/L_w)\),
  of order **\(2p\)**. The reduction is invariant since it is
  restricted from \(K_5\). Restriction identifies \(H^1(L_w,B)\)
  with the invariants, and likewise for the finite quotient, since
  this index is prime to 5. The invariant lift is still in the
  finite local condition, as follows by restriction and corestriction
  after inverting 5. Project by the equivariant skew projection
  \(Z\mapsto(Z-Z^*)/2\) as in J. At odd depth \(D\) the skew part
  of \(B\) is \((\sqrt5)^{(D-1)/2}T\sigma\) in J's notation.
  Divide by this power of \(\sqrt5\) and reduce modulo \(\sqrt5\)
  on the lattice. This retains the leading digit.
  Finally take the evaluation component for the chosen embedding
  of \(L_w\), after unramified coefficient extension. On this
  summand the action is the character \(\Psi^\flat\) of J, §6.2.
  This is precisely the restriction and evaluation in the local
  Shapiro map. Hence the resulting Kummer class at \(w\) belongs
  to the space \(F_w\) of J, Definition 6.5. Do this for every \(w\).
  We require only these componentwise conditions, so no averaging
  over the unramified degree and no ascent from all these projected
  lifts to a single integral \(K_5\)-class are needed.

For clarity, two properties of the individual \(F_w\) are used below.
They contain only classes of units and have zero intersection with
the corresponding spaces for \(\Psi^\flat\circ j\). For the second
property use J, Proposition 6.8(a,b); the restriction to the field
obtained by adjoining a \(2p\)-th root of the uniformizer has degree
\(2p\) over \(L_w\). The positive and negative weight sets at each
residue embedding are disjoint. For the first property use the
unramified twists in J, Proposition 6.12. The local dimension argument
there uses \(d_w<2f\), since the largest element of a coset of
\(\langle5\rangle\bmod p\) is greater than \(p/5\), and uses
\(2p\) prime to 5 in the restriction. The variation of the unramified
character is over \(L_w\) itself. Neither argument requires \(f\)
prime to 5. Thus these local properties also apply in the present case.

### Global vanishing and conclusion

At an even depth the digit is everywhere unramified on \(L\) by the
local arguments. Shapiro and restriction over \(L/L^+\) identify it
with a minus homomorphism from \(\operatorname{Cl}(L)\) to
\(\mathbf F_5\). It is zero by \(5\nmid h^-(L)\).

At an odd depth use Shapiro and Kummer theory over \(k\).
The digit class \(x\in k\otimes L^\times/L^{\times5}\) has every
valuation zero modulo 5. This uses the unit property at 5 and the
unramified or zero class elsewhere. Its minus part vanishes, since
the 5-torsion in the minus class group of \(L\) is zero and a unit
divided by its conjugate is a root of unity of order dividing \(2p\).
Thus \(x\) is fixed by \(j\). For a place \(w\mid5\) the component
at \(j(w)\) is both in \(F_{j(w)}\) and in its counterpart for
\(\Psi^\flat\circ j\), by transport of structure as in J,
Proposition 6.13(a). Thus all localizations at 5 vanish. The
localizations at \(p\) already vanish by the scalar argument.

The conditions of having all valuations zero modulo 5, being real
and vanishing locally at \(5,p\) are defined over \(\mathbf F_5\).
Expand \(x\) on an \(\mathbf F_5\)-basis of \(k\). Each constituent
Kummer class has a representative in \(L^+\) by norm and division
by 2 in \(\mathbf F_5\). Such a representative gives an unramified
Kummer extension of \(M'\), split above \(p\). This follows by
local norm for the quadratic extension \(L/L^+\) at \(5,p\),
and by the valuations elsewhere. Its Galois group, if nontrivial,
would give a minus quotient of \(A_p(M')\), since the representative
is real. Hence the representative is a fifth power in \(M'\), and
by norm in \(L^+\). This proves \(x=0\) after coefficient extension
and therefore over \(\mathbf F_5\). This step avoids the decomposition
into all characters of \(\operatorname{Gal}(M/\mathbf Q)\) used in
J, Proposition 6.10.

At each step a vanishing class permits a Cayley correction, as in
J, Theorem 7.2, preserving determinant one and the isometry.
The corrections converge to a \(G_K\)-isomorphism, contradicting the
Frobenius test over \(M\). This completes the proposed argument.

## Elementary checks of (1)

Run [split_tests.py](split_tests.py). Use the four integral polynomials
of [the character calculation](off_diagonal.md), calling them \(B_s\).
The formula for their values remains valid when \(5\mid p-1\), since
before reduction the nontrivial characters are evaluated in characteristic
zero. Let \(h=(p-1)/2,\ P_h=(X^h-1)/(X-1),\ a=v_5(h)\). A sufficient
test is
\[
 \gcd(B_0,X^h+1)=\gcd(B_2,X^h+1)=\gcd(B_3,P_h)=1,\qquad
                \gcd(B_1,P_h)=X-1
                       \quad\text{over }\mathbf F_5.
\]
Indeed the first three gcds certify unit values. In the fourth,
1 is a root of multiplicity \(5^a-1\) in the reduction of \(P_h\),
so \(B_1(1)\) is divisible by 5 and \(B_1'(1)\) is a unit.
At every nontrivial \(5^a\)-th root \(z\), \(v_5(z-1)<1\), and
Taylor expansion gives \(v_5(B_1(z))=v_5(z-1)\). These valuations
sum to \(a\) since \(\prod_{z\ne1}(1-z)=5^a\) over these roots.
All other roots contribute zero valuation. The relative class-number
formula now gives exactly the first two tests in (1). This argument
accounts for repeated roots upon reduction.

Examples passing (1) include \(191,271\) (where \(5\nmid f\)),
\(71,311,331,431,491,811,911\) (odd \(f\) divisible by 5),
and \(1361,2141\) (even \(f\) divisible by 5). The test separates
the branches. At 61 the descent works but the test on \(L\) fails;
at 991 the comparison test works but the golden-ratio test fails.
These are failures of sufficient conditions only.

