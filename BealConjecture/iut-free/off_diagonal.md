# A one-Selmer-group criterion for the repeated fifth power

This is a proposed refinement of [Manvir Jaswal, *The generalized Fermat
equation \(x^p+y^p=z^5\) and relative class numbers*](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf)
([archival record](https://doi.org/10.5281/zenodo.23753739)), abbreviated J here.
The result is a paper argument relative to that preprint's local theorems,
the CM calculation and the construction of the comparison. In particular,
the difficult integral Breuil–Kisin results of J are inputs.
Only the even-order case is used in this note.

## The criterion

**Proposition 1.** Let \(p\ge7\) be prime, \(p\not\equiv1\bmod5\),
and suppose \(f=\operatorname{ord}_p5\) is even. In the notation of
J, Definition 6.5, suppose \(\mathrm{Sel}(W)=0\). Then there is no
primitive nonzero signed solution to
\[
                         a^p+b^p=c^5,\qquad 10p\mid ab.
\]
There is no hypothesis on \(\mathrm{Sel}(\Theta)\).

Here is the idea. Seek to conjugate the difference cocycle into the
diagonal subgroup. This only requires removing the off-diagonal entries.
At 5 we can eliminate the intervening diagonal digits by *local*
conjugations because \(f\) is even. At infinite precision the diagonal
cocycle on a subgroup becomes an everywhere unramified character with
values in a torsion-free group, so even a nonzero finite class group
does not allow it.

### Imported setup

We recall the data that matter for this proof. Use \(K=\mathbf Q(\sqrt5)\),
\(M=\mathbf Q(\zeta_{5p})\), \(M'=\mathbf Q(\zeta_5,\zeta_p+\zeta_p^{-1})\),
\(L=K(\zeta_p)\), \(\sigma=\sigma_m\) the nontrivial element over \(M'\)
and \(j\) complex conjugation. Thus \(L=M^{\langle\sigma j\rangle}\).
Let \(\varpi=1-\zeta_5\), \(O=\mathcal O_M\otimes\mathbf Z_5\),
\(O'=\mathcal O_{M'}\otimes\mathbf Z_5\). Depth means divisibility by a
power of \(\varpi\), simultaneously in all factors.

Order the solution with \(5\mid b\). By J, §9.1 (including Lemma 9.1),
all the inputs to the proof of its Theorem 7.2 hold irrespective of
which summands are divisible by \(2,p\). In particular \(25\mid b\)
and we may use its results at 5 with \(u_0=b/a\).
Take \(T',T_0\), the two 5-adic Tate modules with semilinear actions
\(\rho',\rho_0\) of \(G_K\) as in J, §§5 and 7. These are the Jacobians
of the curves of J, §9.1 and \(Y^5=R^p-1\), respectively.
By J, Lemmas 5.2 and 5.12 and the start of Theorem 7.2, there is a
normalized \(O'\)-linear isometry \(\phi:T'\to T_0\) lifting the
canonical residual identification. In
\[
  \mathscr E=\operatorname{End}_{O'}T_0=O\oplus O\sigma ,
  \qquad U(g)=\phi\rho'(g)\phi^{-1}\rho_0(g)^{-1}
              =A(g)+B(g)\sigma,
\]
we have \(U\equiv1\bmod\varpi\), \(U^*U=1\), \(\det_{O'}U=1\).
Here \(*\) is the adjoint for the form in J. With the action by
conjugation through \(\rho_0\) we have
\(U(gh)=U(g)(g\cdot U(h))\). Both summands of \(\mathscr E\) are
stable, multiplication respects the even/odd grading supplied by
\(O\) and \(O\sigma\), and on \(O\) the action is the ordinary field
action. The trace-zero skew-adjoint lattice in \(\mathscr E\) is
\(\mathrm{diag}\oplus T\sigma\), with both summands stable.
By J, Proposition 6.4, the first has graded pieces \(\Theta\) at
even depths and zero at odd depths. The second has \(W\) at odd
depths and zero at even depths.

Write \(\Gamma=G_{K_5}\). We use three local results exactly for the
**whole** difference \(U-1\) on \(\Gamma\) when it has depth at least
\(r\) there.

* At \(r=2\), its digit is a coboundary on \(\Gamma\) by J, Lemma 7.1
  and Proposition 8.5.
* At even \(r\ge4\), the diagonal digit is a coboundary by J,
  Theorem 8.12(ii). Equivalently one may use the unramified condition
  and the zero-dimensional unramified group for even \(f\) in
  Proposition 6.6(c).
* At odd \(r\ge1\), the class of its off-diagonal digit belongs to the
  local space \(\mathcal L_5\) defining \(\mathrm{Sel}(W)\), by J,
  Theorem 8.12(i) and Proposition 6.6(a).

A coboundary in the ambient endomorphism space here gives one in the
specified skew trace-zero piece. Use the equivariant projection
\(Z\mapsto Z_s-\tfrac12\operatorname{tr}(Z_s)1\), \(Z_s=(Z-Z^*)/2\),
then project to the relevant direct summand, as in J, Lemma 7.1.

### Removing off-diagonal entries

For **any** \(g\), the rank-two adjugate formula gives
\[
                 U^*=U^{-1}=\operatorname{tr}(U)1-U .
\]
Thus \(U-\tfrac12\operatorname{tr}(U)1\) belongs to the trace-zero
skew lattice exactly. In particular \(B(g)\sigma\in T\sigma\)
regardless of the depth of \(A(g)-1\).

Suppose all \(B(g)\) have depth at least an odd integer \(D\).
Their degree-\(D\) parts define a 1-cocycle \(x\) with values in
\(\operatorname{gr}_D(T\sigma)=W\). This follows by taking the
off-diagonal part of the cocycle identity, using \(A\equiv1\bmod\varpi\).
No condition \(A\equiv1\bmod\varpi^D\) is needed.

Away from \(5,p\) the two representations are unramified by J, Lemma 5.7,
so \(x\) is unramified there. At \(p\), use J, Proposition 5.5 and §9.1.
Locally \(U(g)=V\rho_0(g)V^{-1}\rho_0(g)^{-1}\) for an \(O'\)-linear
isometry \(V\), with no requirement on \(V\bmod\varpi\).
On inertia, \(x\) factors through the finite image of \(\rho_0\)
there and vanishes on a Sylow 5-subgroup since that subgroup acts by
scalars in \(O'\) (the argument at \(p\) in J, Theorem 7.2). Thus its
class on inertia is zero by restriction and corestriction.

At 5, temporarily replace \(\phi\) by \(C\phi\), for a **diagonal**
normalized isometry \(C\equiv1\bmod\varpi\). This changes \(U(g)\) to
\(C U(g)(g\cdot C)^{-1}\), preserving the off-diagonal depth and
**the digit \(x\)**. Starting with depth 1 of the whole local difference,
raise that depth successively to \(D\). At odd depths \(r<D\) its digit
is zero, because \(B\) is zero to this order and there is no diagonal
piece. At even depths the local results above express the digit as
\(g\cdot z-z\) for a class in \(\operatorname{gr}_r\mathrm{diag}\).
Lift it to \(Z\in\mathrm{diag}\cap\varpi^r\mathscr E\) and multiply
the isometry on the left by
\[
                   \operatorname{Cay}(Z)=(1-Z/2)^{-1}(1+Z/2).
\]
This is diagonal, unitary and of determinant one. It cancels the
degree-\(r\) difference because it is \(1+Z\bmod\varpi^{r+1}\).
All replacements retain the prescribed reduction. Now the odd-depth
local theorem at \(D\) applies to the whole difference, and shows that
the original \(x\) satisfies the local condition at 5.

We deduce \([x]\in\mathrm{Sel}(W)=0\). In the **original** comparison
write \(x(g)=g\cdot z-z\) globally, lift \(z\) to
\(Z\in T\sigma\cap\varpi^D\mathscr E\), and use the same Cayley
transform. At order \(D\) the correction to \(U\) is \(Z-g\cdot Z\)
since \(U\equiv1\bmod\varpi\), however shallow the diagonal difference
may be. This kills the off-diagonal digit. The next possible
off-diagonal depth is \(D+2\). Iterating from \(D=1\) gives a
convergent product of isometries because every new multiplier differs
from one by an element of increasing depth. In the limit \(B=0\).

### The diagonal limit

Now \(U=A\) takes values in \(O^\times\), with
\(A\sigma(A)=A j(A)=1\) by determinant and adjoint. Hence it takes
values in \(L\otimes\mathbf Q_5\), and more precisely in
\[
                     1+\sqrt5(\mathcal O_L\otimes\mathbf Z_5).
\]
Indeed the ramification index of \(M/L\) at 5 is two. This group is
torsion-free by the logarithm (\(1/2>1/(5-1)\)).
As \(G_L\) acts trivially on it, the restriction to \(G_L\) is a
continuous homomorphism.

That homomorphism is unramified. Outside \(5,p\) this was already
checked. At \(p\) both inertia images are finite by local comparison,
so the restricted image is finite and hence trivial. At 5 the local
diagonal adjustment above works to every finite depth, since \(B=0\).
Such an adjustment leaves \(A(g)\) **unchanged** for \(g\in G_L\)
because its multiplier \(C\) is diagonal with determinant and
unitary norm one, hence belongs to \(L\otimes\mathbf Q_5\).
Thus \(A\) is even trivial on a decomposition group of \(L\) at 5.
The same holds at conjugate places by the cocycle identity.
Class field theory makes the image a quotient of the finite class
group of \(L\). Therefore \(A|_{G_L}=1\), in particular \(U|_{G_M}=1\).
This contradicts J, Proposition 5.11. That proposition uses a prime
of \((a^p+b^p)/(a+b)\) whose existence is ensured by J, Lemma 5.10.
This proves Proposition 1.

## A sufficient test that permits a nonzero diagonal Selmer group

**Proposition 2.** Retain the restrictions on \(p,f\) in Proposition 1.
Suppose \(5\nmid h^-(M')\), \(v_5(h^-(L))=1\) and that there exists
\(\alpha\in L^\times\) with the following properties.

1. All valuations away from 5 are divisible by 5.
2. \(\alpha j(\alpha)\) is a fifth power.
3. \(\alpha\) fails to be a fifth power at some place of \(L\) above 5.

Then \(\mathrm{Sel}(W)=0\). In particular Proposition 1 applies even
though \(\mathrm{Sel}(\Theta)\ne0\).

**Proof.** Use the Kummer description of J, Proposition 6.6(b). Let
\(G\subset L^\times/L^{\times5}\) be the subgroup specified by the first
condition. Write \(G^\pm\) for the eigenspaces of \(j\), and use additive
notation for these classes. By J, Lemma 6.9, the minus part injects into
the 5-torsion of the class group with the primes above 5 inverted, since
\(f\) is even. Its dimension is at most one. Thus \([\alpha]\) spans
\(G^-\), and localization is injective there. It is injective on \(G^+\)
by J, Proposition 6.10 and \(5\nmid h^-(M')\).

Suppose \(x\in\mathrm{Sel}(W)\). We show that \(x^-\), its projection
to \(G^-\), is zero. Otherwise \(\operatorname{loc}_w x^-\ne0\) at
**every** \(w\mid5\), since \(G^-\) is a line stable under
\(\operatorname{Gal}(L/\mathbf Q)\), which acts transitively on the
places. We use the field-of-norms restriction and the local support
description in J, §6.5, Proposition 6.8(a). The following details
explain the use of residue components.

For a place \(w=\sigma_r^{-1}(w_0)\) choose \(\pi=\sqrt{-5}\) in the
notation of J and put \(F=L_w(\pi^{1/(2p)})\),
\(F_\infty=F((\pi^{1/(2p)})^{1/5^\infty})\), with compatible roots.
The residue field is \(k_0=\mathbf F_{5^f}\). Enlarge the coefficient
field \(k\) to contain \(k_0\) if needed. Restriction sends the local
Kummer class into
\[
           k\otimes_{\mathbf F_5}\big(k_0((u))/(\varphi-1)\big),
                  \qquad \varphi(z)=z^5 .
\]
Write \((i,N)\) for the class of exponent \(-N\) on residue component
\(i\in\mathbf Z/f\), corresponding to \(r5^i\bmod p\). For \(N>0\)
prime to 5 these components are independent. Indeed a Laurent series
\(z^5-z\) with a pole has pole order divisible by 5, and extension of
scalars preserves linear independence. A lift of the generator of the
unramified extension \(L_w/K_5\) fixing the displayed compatible roots
acts by cyclic shift of the components, preserving \(N\). To see this
choose the unramified Frobenius on \(\mathbf Q_{5^f}\), fixing
\(\sqrt5\) and those roots. The root extensions over \(K_5\) are
totally ramified by Eisenstein, so the choices are compatible. On
the field of norms it fixes \(u\) and acts by Frobenius on \(k_0\).
It fixes \(\mu_5\), which lies in the totally ramified quadratic
subextension over \(K_5\) generated by \(\sqrt{\pi}\).
In particular any nonzero eigenvector for this shift supported on
the \((i,p),(i,3p)\) has a nonzero entry at every \(i\).

For \(y_i=[r^{-1}5^{-i}]_p/p\), the restriction of \(x_w\) has support
only at \((i,p)\) with \(y_i<2/5\) and \((i,3p)\) with \(y_i<1/5\).
This is exactly J, Lemma 6.1(d) and Proposition 6.8(a).
Conjugation \(j\) on \(L_w\) is the shift by \(f/2\) because
\(5^{f/2}=-1\bmod p\), and it interchanges \(y_i\) and \(1-y_i\).
Thus the restriction of \(x_w^-\) has zero entries for every
\(i\) with \(2/5<y_i<3/5\). Choose \(w\) and \(i\) so this interval
is hit. The cosets as \(w\) varies cover all of
\((\mathbf Z/p)^\times\), and \((p-1)/2\) lies in the interval after
division by \(p\). At this \(w\) the restriction of \(x_w^-\) is a
shift eigenvector, by the global line property, so must vanish.
But the supports of the restrictions of \(x_w\) and \(j x_w\) are
disjoint. Their equality implies the restriction of \(x_w\) is zero,
and restriction is injective on its local space by J, Proposition
6.8(a). Hence \(x_w=0\), and, since \(j\) fixes \(w\), \(x_w^-=0\).
This contradiction proves \(x^-=0\). Now the disjoint supports (or
J, Proposition 6.8(c)) give \(\operatorname{loc}_5 x=0\). Injectivity
on \(G^+\) gives \(x=0\).

## Consequence for the full signature

For \(p\ge13\) satisfying Proposition 2, there is no primitive nonzero
solution of signature \((p,p,5)\). Indeed [the location argument](repeated_fifth.md)
reduces to \(10p\mid ab\) or \(5\mid c\). The former is impossible
by Propositions 1–2. In the latter case \(5\mid a+b\) because the map \(x\mapsto x^p\)
is a bijection of \(\mathbf F_5\). The real projective descent for
\(q=5\) applies with \(L_{\rm descent}=M'\) and \(5\nmid h^-(M')\).
See [the descent note](projective.md). In this last step
\(-1\in\langle p\bmod5\rangle\).

## Exact examples

In [class_tests.py](class_tests.py), let \(g\) be a primitive root
modulo \(p\), \(v_i=[g^i]_p\), and \(w\) the 5-adic Teichmüller lift
with \(w(0)=0\). Write \(\chi=\chi_p w^s\), \(X=\chi_p(g)\ne1\).
Form the polynomial with coefficient of \(X^i\) equal to
\[
     v_i/p\quad(s=0),\qquad
     \frac15\sum_{k=0}^4 k\big(w(v_i+pk)^s-w(pk)^s\big)
                       \quad(1\le s\le3).
\]
This evaluates to the primitive \(B_{1,\chi}\). For \(s>0\) group
the defining sum by residues modulo \(p\), use
\(\sum_{k=0}^4 w(v_i+pk)^s=0\), and subtract a constant coefficient
from every term since \(\sum X^i=0\). Integrality follows modulo 5
by summing the difference of \(k(v_i+pk)^s\) and \(k(pk)^s\), of
degree at most three. Compute \(w(t)\bmod5^{n+1}\) by \(t^{5^n}\).
For \(h=(p-1)/2\) test the gcd modulo 5 with \(X^h+1\) at \(s=0,2\)
and with \((X^h-1)/(X-1)\) at \(s=1,3\). These are square-free since
\(5\nmid p-1\).

The first pair accounts for all odd characters of \(L\), the second
for the odd characters of \(M'\) nontrivial on the \(p\)-factor.
The omitted characters of \(M'\) are precisely the odd characters of
\(\mathbf Q(\zeta_5)\) and contribute valuation zero together with
the root-of-unity factor (its class number is one). Thus the analytic
relative class-number formula, as in J, Theorem 6.11(c), shows that
if all four gcds are one except a single \(X+1\) at \(s=0\) or 2,
then \(5\nmid h^-(M')\). If the exceptional polynomial at
\(-1\) is nonzero modulo 25, also \(v_5(h^-(L))=1\).
Only the character \(X=-1\) can contribute positively.

At \(p=47\), \(f=46\), the gcds in order \(s=0,1,2,3\) are
\(X+1,1,1,1\), and the exceptional value is \(20\bmod25\).
These agree with J, Appendix B (C4), but are computed independently.
Use \(\alpha=(9+\sqrt{-47})/2\) in the quadratic subfield of
\(\mathbf Q(\zeta_{47})\). Its norm is \(2^5\), and its ideal and
its conjugate are coprime. At 5 the quadratic field is unramified of
degree two, and
\[
                   \alpha^{24}\equiv1+10\sqrt{-47}\pmod{25}.
\]
Every fifth power of a unit there has 24th power \(1\bmod25\).
Since \([L:\mathbf Q(\sqrt{-47})]=46\) is prime to 5, taking local
norms proves the required local failure in \(L\). Thus all the
hypotheses hold. This gives a proposed exclusion of \((47,47,5)\)
and of the signatures obtained by multiplying the three exponents by
arbitrary positive integers.

More generally let \(p\equiv3\bmod4\), take \(d=p\) for \(s=0\) and
\(d=5p\) for \(s=2\), and take
\(\alpha=(A+B\sqrt{-d})/2\) with \(A,B\) odd coprime,
\(A^2+dB^2=4m^5\), \((m,5d)=1\). Then conjugate ideals are coprime
by the trace and difference and their product is \((m)^5\). Both
quadratic fields occur in \(L\). For \(s=2\) the prime at 5 ramifies
in the quadratic field with \(v(5)=2\), and a fifth power of a unit
has fourth power in \(1+\mathfrak p^3\) by the binomial theorem.
In coefficient pairs this requires scalar part \(1\bmod25\) and
\(\sqrt{-d}\) coefficient \(0\bmod5\). The same local norm argument
applies. The program checks both kinds of certificate.


The exact witnesses below illustrate both local types, including
\(f<p-1\). These are examples of the criterion, with no claim that
they exhaust its range or are the first exclusions by any method.

| \(p\) | \(f\) | \(s\) | \(B_{1,\chi}\bmod25\) | \(A\) | \(B\) | \(m\) |
|---:|---:|---:|---:|---:|---:|---:|
|47|46|0|20|9|1|2|
|83|82|2|15|19|3|4|
|103|102|0|20|5|1|2|
|163|54|2|20|1419|13|14|
|223|222|2|15|1609|81|19|
|227|226|0|20|221|9|7|
|523|522|0|20|1155|17|13|

