# Removing unramified obstructions by forced scalar Frobenius

**Proposed theorem.** For \(p=17,37,53,109\), there is no solution in
nonzero coprime signed integers to
\[
                         X^p+Y^p=Z^5.
\]
The exclusion also holds when the exponents are replaced by positive
multiples. For each of these four primes the unramified obstruction to
the usual comparison is nonzero. The proof below addresses in particular
the three small examples in Remark 11.1 of
[Jaswal's class-number preprint](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf)
(J). As in [the one-group argument](off_diagonal.md) we take the
geometric, local comparison and modular inputs of J as hypotheses from
the literature. This is a paper deduction, subject to those inputs
and review. No IUT or height estimate occurs.

## A uniform refinement

Let \(p\ge13\) with \(p\not\equiv1\bmod5\). Keep the notation of
[the one-group argument](off_diagonal.md), so
\[
 M=\mathbf Q(\zeta_p,\zeta_5),\qquad
 L=\mathbf Q(\zeta_p,\sqrt5),\qquad
 M'=\mathbf Q(\zeta_p+\zeta_p^{-1},\zeta_5).
\]
Let \(\sigma\) invert \(\zeta_p\) and fix \(\zeta_5\).
Let \(\mathcal T\) consist of primes \(\ell\nmid 10p\) with
\[
 (\sqrt{N}+1)^2<p,\qquad
 v_2(\operatorname{ord}_p\ell)>v_2(\operatorname{ord}_5\ell),
 \qquad N=
 \begin{cases}
   \ell&\ell\equiv\pm1\bmod5,\\
   \ell^2&\ell\equiv\pm2\bmod5.
 \end{cases}                                                   \tag{1}
\]
One may use any subset of \(\mathcal T\).

**Criterion.** Suppose the minus part of \(\operatorname{Cl}(M')/5\)
modulo the classes of primes above \(\mathcal T\) is zero.
Suppose also that either

* \(5\nmid h^-(L)\), or
* \(f=\operatorname{ord}_p5\) is even, \(v_5 h^-(L)=1\), and there is
  an \(\alpha\in L^\times\) with valuations divisible by 5 away from
  5, \(\alpha j(\alpha)\) a fifth power and \(\alpha\) not locally a
  fifth power somewhere over 5.

Then the branch \(10p\mid XY\) is impossible.

**Proof of the forced-prime assertion.** For a solution in this branch,
take \(J^-\) and its characters from J, Propositions 2.3–2.4, as in
[the location lemma](repeated_fifth.md). At a prime \(\ell\) in (1),
if \(\ell\nmid XY\), this surface has good reduction. For every
\(\lambda\mid p\) the RM trace \(a_w\in\mathbf Z[(1+\sqrt5)/2]\) at
a fixed place \(w\mid\ell\) of \(\mathbf Q(\sqrt5)\) satisfies
\[
        |a_w|\le2\sqrt N\ \text{at both embeddings},\qquad
        a_w\equiv\pm(N+1)\bmod\lambda .
\]
For inert \(p\), or when the signs coincide at split \(p\), subtract
the corresponding signed integer. The nonzero difference has absolute
norm strictly less than \(p^2\) but is divisible by \(p\) in the ring
of integers, a contradiction.

At split \(p\) the common sign follows from the local types at 2 and 5.

Order and negate the inputs if necessary to have \(2\mid X\),
\(Y\equiv-1\bmod4\). The sign changes and interchange at worst
introduce a common quadratic twist of \(J^-\). In
[Chen–Koutsianas](https://arxiv.org/abs/2210.02316v2), Proposition
7.18, the same quadratic twist \(\chi_0\) works at 2 for all
coefficient primes. Its residual conductor exponent at 2 is at most 1.
Thus both diagonal characters of the twist are unramified at 2,
since the sum of their conductor exponents is even and at most 1.
By the proof of J, Proposition 2.4, they are
\(\theta,\theta\chi_p\) with \(\theta=1\) or \(\psi_1\), the sign
of \(\mathbf Q(\zeta_5)/\mathbf Q(\sqrt5)\).
At 5 the conductor exponent of the residual representation is 2
by Chen–Koutsianas, Theorem 7.1(2). If \(\theta=1\), inertia acts
unipotently, hence tamely because wild inertia is pro-5 and \(p\ne5\),
with at least one fixed dimension. This gives conductor at most 1.
Consequently \(\theta=\psi_1\) in all pieces. This proves the common
sign claim, so \(\ell\mid XY\).

**Scalar comparison.** Write \(S=X+Y=s^5\) by the coprimality of the
two factors of \(X^p+Y^p\) at \(p\nmid Z\). At a prime in (1),
the curve of J, §9.1
\[
 B: W^5=D_p(R,-XY)-X^p+Y^p
\]
reduces, after interchanging \(X,Y\) if necessary, to
\(W^5=R^p-S^p\). Here \(D_p\) is the Dickson polynomial.
The interchange is an isomorphism respecting the \(M'\)-action
by J, Lemma 9.1. Scaling \(R\) by \(S\) and \(W\) by \(s^p\) identifies
the reduction with \(B_0:W^5=R^p-1\). This also respects the
\(M'\)-action, by the homogeneous correspondence (5.2) of J with
\(XY=0\) and by the deck transformation. All reductions are good
at \(\ell\). Thus there is an \(O'\)-linear local isomorphism of
the Tate modules \(T'\) and \(T_0\), where
\(O'=\mathcal O_{M'}\otimes\mathbf Z_5\).

Let \(r=\operatorname{ord}_{5p}\ell\), \(F_\ell\) an arithmetic
Frobenius at \(\ell\) over \(\mathbf Q\). On \(T_0\) the operator
\(\rho_0(F_\ell^r)\) is multiplication by some
\(b\in(\mathcal O_M\otimes\mathbf Z_5)^\times\), by the full CM of
\(B_0\) defined over \(M\). Here we use the Tate action over
\(\mathbf Q\), semilinear for the ordinary Galois action on \(M\)
as is seen on the two automorphisms of the curve. By (1),
\(F_\ell^{r/2}\) acts on \(M\) by \(\sigma\). It commutes with the
\(r\)-th power, so \(\sigma b=b\) and \(b\in O'^\times\).
In particular
\[
        \phi\rho'(F_\ell^r)\phi^{-1}=\rho_0(F_\ell^r)
\]
for **every** \(O'\)-linear isomorphism \(\phi:T'\to T_0\).
The assertion holds over each prime of \(M\) above \(\ell\)
and on its entire decomposition group by unramifiedness.

**Elimination in the comparison.** Every odd-depth cocycle in the
proof of [Proposition 1](off_diagonal.md) is therefore zero on those
decomposition groups. Under Shapiro and Kummer this gives a class
\(x\in L^\times/L^{\times5}\) that is locally trivial over all
primes of \(M\) above \(\mathcal T\). Indeed the restriction to
\(G_M\) has all components zero on those groups and the Shapiro
map is evaluation on one component. The statement survives conjugations
in the iteration, even ones which do not agree with a chosen local
identification at \(\ell\).

When \(5\nmid h^-(L)\), J, Theorem 6.11(b) or Proposition 6.13(b)
places this class in \(\ker(\operatorname{loc}_5|G^+)\).
In the second case of the criterion, the argument in
[Proposition 2](off_diagonal.md) first gives the same inclusion.
Specifically, use its one-dimensional minus-space argument up to
and including the disjoint-support deduction
\(\operatorname{loc}_5 x=0\), leaving out any claim about injectivity
on \(G^+\). By the proof of J, Proposition 6.10, such classes pair
perfectly with \((\operatorname{Cl}(M')/5)^-\). For clarity, the
extension by a fifth root is unramified over \(M\), and as \(x\)
is real in \(L\), the Kummer character is fixed by \(\sigma\)
and anti-invariant under \(j\). The classes of primes over
\(\mathcal T\) pair trivially by local triviality. Passing between
\(M'\) and \(M\) here uses degree two, prime to 5, for both
extension and norm. The assumed quotient condition forces \(x=0\).

For even \(f\) the off-diagonal iteration and its diagonal limit
in [Proposition 1](off_diagonal.md) now work without change.
For odd \(f\) the hypotheses include \(5\nmid h^-(L)\), so
\(\mathrm{Sel}(\Theta)=0\) by J, Proposition 6.6(c).
Use the simultaneous iteration of J, Corollary 8.16 and §9.1,
with the same vanishing of the particular odd cocycles. Both
give the contradiction to J, Proposition 5.11. This proves the
criterion.


## Four examples that require a nonzero obstruction group

Here is all the relative class-number information needed. With \(g\)
the least positive primitive root modulo \(p\), write Bernoulli tests
as \((s,t,b)\) meaning that the test polynomial in
[class_tests.py](class_tests.py) for Teichmüller exponent \(s\)
has gcd \(T-t\) with the parity polynomial, and the value at the
Teichmüller lift of \(t\) is \(b\bmod25\). A dash means all relevant
gcds are 1. The last column is \((\ell,\operatorname{ord}_p\ell)\).

| \(p\) | \(g\) | \(f\) | \(L\) | \(M'\) | witness |
|---:|---:|---:|---|---|---|
|17|3|16|–|(3,3,20)|(3,16)|
|37|2|36|(2,2,20)|(1,4,10)|(19,36)|
|53|2|52|(2,3,10)|(3,4,5)|(19,52)|
|109|6|27|–|(3,4,10)|(19,36)|

The computations and their meaning are as in the
[one-group note](off_diagonal.md), using the relative class-number
formula. In particular \(v_5 h^-(M')=1\) in every row, so
\(\ker(\operatorname{loc}_5|G^+)\) is a line over \(\mathbf F_5\).
At the primes 37 and 53 also \(v_5 h^-(L)=1\).
The last column satisfies (1).

### Certifying the line by a Kummer class

Exhibit one real \(u\in L\) with valuations divisible by 5 off
5, locally a fifth power over 5 and not a fifth power at a prime
of \(M\) above the witness. It then spans the kernel and the
quotient condition follows from J, Proposition 6.10. In particular
the nonvanishing tests are on explicit units or virtual units.
We need no assumption about generation of a class group by small
prime ideals.

* At 17 let \(\zeta=\zeta_{17}\) and put
  \[
       u=\prod_{i=0}^{15}(1-\zeta^{3^i})^{[2^i]_5}.
  \]
  The exponents are unchanged by \(i\mapsto i+8\), so \(u\) is real.
  At 17 their sum is 40, and elsewhere the factors are units.
  In the quotient by \(\Phi_{17}(x)\), taking \(\zeta=x\), direct
  modular powering gives
  \[
       u^{5^{16}-1}=1\bmod25,\qquad
       u^{(3^{16}-1)/5}\ne1\bmod3 .
  \]
  Both 5 and 3 have order 16. At 5 the field \(\mathbf Q(\zeta)\)
  is unramified and the first test suffices by the logarithm.
  At 3 the residue degree of \(M\) is still 16, giving the required
  local failure.
* At \(37,53,109\), respectively, use
  \[
    u=68+5\sqrt{185},\qquad
    u=(7+\sqrt{53})/2,\qquad
    u=(261+25\sqrt{109})/2 .
  \]
  They are units, all of norm \(-1\) in the indicated quadratic
  fields. For the first, \(u^4\equiv1\bmod\mathfrak p^3\) over 5,
  where \(v_{\mathfrak p}(5)=2\). For the other two,
  \(u^{24}\equiv1\bmod25\) with 5 unramified. The logarithm gives
  local fifth powers in each case, since it is an isomorphism on
  principal units in these fields. At 19 the quadratic fields are
  all inert and \(u^{72}\bmod19\) is respectively
  \[
            2+11\sqrt{185},\quad7+11\sqrt{53},\quad
            2+11\sqrt{109}.
  \]
  Thus they are not fifth powers in that residue field. The
  additional degrees to the residue field of \(M\) are 18, 26, 18,
  prime to 5, so the failures persist by norm.

### The two auxiliary minus classes

At \(p=37,53\) use \(s=\sqrt p\), \(p=a^2+b^2\) with
\((a,b)=(1,6),(7,2)\) respectively. Put
\[
   d^2=-10(p+a s),\qquad T=\mathbf Q(s,d).
\]
This is a cyclic quartic CM field in \(L\). Indeed, its involution
over \(\mathbf Q(s)\) is complex conjugation and the nontrivial
automorphism of \(\mathbf Q(s)\) extends by \(d\mapsto 10 b s/d\),
whose square sends \(d\) to \(-d\). It ramifies only at 5 and \(p\).
For the only other odd candidate, 3 when \(p=37\), the valuations
of \(p+a s\) over 3 are 0 and 2, by norm and coprimality there of
the conjugates. At 2 put \(w=(1+s)/2\). The square \((d/2)^2\)
is a dyadic unit and is congruent modulo 4 to \((1+w)^2\) or
\(w^2\), respectively, so the quadratic extension is unramified
there by the integral quadratic equation for half the sum of the
two square roots. The ramification at 5 and \(p\) is tame, of
index 2 at 5. Kronecker–Weber and the conductor description thus
put \(T\) in \(\mathbf Q(\zeta_{5p})\) and in the field fixed by
inversion of \(\zeta_5\) alone.

For \(p=37\) take \(\theta=-(53+9s)/4-(3+s)d/8\).
For \(p=53\) take \(\theta=(33+17s)/2+(12-s)d\).
Their respective characteristic polynomials over \(\mathbf Q\) are
\[
 z^4+53z^3+1280z^2+1366z+3^{10},\qquad
 z^4-66z^3+24715z^2+1148482z+7^{10}.
\]
The zero root modulo 3 or 7 is simple. Hence exactly one embedding
over that prime yields positive valuation and the valuation is 10.
All other finite valuations are zero by integrality and norm.
Take \(\alpha=\theta/j(\theta)\). At 5 the quadratic field
\(\mathbf Q(s)\) is unramified of degree two, and \(d\) has valuation
one in \(T\), with 5 of valuation two. In both formulas for \(\theta\)
the coefficients of \(1,d\) are units there. Thus
\(\alpha-1\) has valuation one, making \(\alpha\) a non-fifth power.
The additional degree \([L:T]=(p-1)/2\) is prime to 5, so this
remains true in \(L\). This supplies precisely the second alternative
of the criterion.

### The branch with 5 dividing Z

By [the location lemma](repeated_fifth.md), the only other possibility
has \(5\mid X+Y\). Use [the projective descent](projective.md).
For \(17,53,109\) the \(s=0\) and \(s=1\) gcds are trivial. They
kill the minus 5-part for \(\mathbf Q(\zeta_p)\) and \(C_3\)
respectively, sufficient for the anti start and terminal step.
At 37, \(s=3\) is clear and the \(s=1\) gcd is only \(T+1\).
The involution of the paired test acts there by
\(T^9=(-1)^9=-1\). Thus \(C_1^-=C_3^+=0\). These component
deductions use the integral Stickelberger annihilator, as in
the handoff's character tests. In more detail, on the nontrivial
even \(p\)-part set \(T=\sigma_g^{-1}\), take \(m=5p\) and use
\((a-\sigma_a)\theta_m\) for \(a=1\bmod5,\ a=g\bmod p\).
On \(C_e\), projection of \(\theta_m\) gives the polynomial for
\(s=4-e\), up to a constant times the sum of all powers of \(T\)
which is zero there. The prefactor reduces to the invertible
\(1-T^{-1}\). The trivial \(p\)-part comes from \(\mathbf Q(\zeta_5)\)
of class number one. For \(s=0\) simply use \(p\theta_p\).
This finishes the examples.

An elementary replay is in [frobenius_tests.py](frobenius_tests.py).

