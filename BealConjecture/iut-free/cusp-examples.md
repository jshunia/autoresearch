# The signatures (113,113,5) and (313,313,5)

**Proposed consequence.** Each of these signatures, in any order,
is impossible for nonzero coprime signed integers. The same holds
for multiples of its entries. We use the paper proofs in
[cusp.md](cusp.md), [frobenius.md](frobenius.md), and the
[location lemma](repeated_fifth.md), with their stated inputs
and review caveats. In particular the new local obstruction at 5
is essential to the argument as given here. No abc estimate occurs.

Write \(p=113\) or 313, \(F=\mathbf Q(\zeta_p)\),
\(M=F(\zeta_5)\), \(M'=F^+(\zeta_5)\), \(L=F(\sqrt5)\).
The order of 5 modulo \(p\) is 112 or 8, respectively.
Here are the character tests of [class_tests.py](class_tests.py).
A pair in a column \(s\) means that the gcd is \(T-t\) and
the value of the Bernoulli sum at the Teichmüller lift of \(t\)
is \(b\bmod125\), with displayed pair \((t,b)\). A dash denotes
a constant gcd.

| \(p\) | \(g\) | \(s=0\) | \(s=1\) | \(s=2\) | \(s=3\) |
|---:|---:|---:|---:|---:|---:|
|113|3|–|(3,110)|–|–|
|313|10|–|(4,50)|–|(2,100)|

In particular \(5\nmid h^-(L)\) by the relative class-number formula.
The location lemma leaves either \(10p\mid XY\) or \(5p\mid Z\).
The second case is excluded by the opposite degeneration theorem
in [cusp.md](cusp.md). For the first we show that in
[frobenius.md](frobenius.md) a single rational prime \(\ell\)
suffices to kill the unramified obstruction.

At 313 we take \(\ell=11\), of order 78 modulo 313, which
satisfies (1) of that note. At 113 take \(\ell=17\), of order
112 modulo 113 and 4 modulo 5. The first inequality of (1) can be
replaced here by
\[
               2\cdot17 < 49=\min_{h\in\mathbf Z}|290-113h|.
\]
Indeed 113 is inert in \(\mathbf Q(\sqrt5)\). If the surface has
good reduction, the trace \(a\) in that proof at \(N=17^2\)
is congruent to \(\pm290\) modulo 113 in the real quadratic order.
Its two real values differ by at most 68. If it were nonrational
they would differ by at least \(113\sqrt5\). Thus the trace is
an integer, which the displayed inequality excludes. We obtain
\(17\mid XY\), the sole use of the size restriction in (1).

## Showing that the witness prime suffices

The space to detect is the real Kummer space in \(L\) dual to
\((\operatorname{Cl}(M')/5)^-\) with a cyclotomic twist, as in
[frobenius.md](frobenius.md). We use classes with valuations
divisible by 5 at every finite prime and locally fifth powers
above 5. At 113 this space is a line by the relative class-number
formula. At 313 the formula gives **order** \(5^4\) for the
minus part at 5 before reducing modulo 5. We need a dimension
bound, which we prove below.

For either \(p\), put \(s=\sqrt p\) temporarily and
\[
 d^2=k(p+a s),\quad T=\mathbf Q(s,d),\qquad
 (p,a,k)=(113,7,10),\ (313,13,2).
\]
This is a real cyclic quartic field inside \(L^+\). In fact with
\(b^2=p-a^2\), \(b=8,12\) respectively, we have an automorphism
sending \(s\) to \(-s\) and \(d\) to \(kb s/d\), of order four.
For \(k=2\) this gives the unique quartic field of conductor \(p\).
At odd primes other than \(p\) the only candidate for ramification
is 3 in the second row, which has valuations 0 and 2 in \(p+a s\)
by norm and coprimality. At 2 the quadratic subfield is split.
Choose a square root of \(p\) giving \(p+a s\equiv2\bmod8\).
Then \(2(p+a s)/4\equiv1\bmod4\), so the quadratic extension
is unramified, and the other factor gives the same square class
by the norm identity. The extension at \(p\) is tame. This proves
the conductor claim by Kronecker–Weber and the conductor formula.
Multiplication by 5 inside the radical in the first row gives a
subfield of the compositum with \(\mathbf Q(\sqrt5)\), as asserted.

Use \(u=(Y+Wd)/2\) with
\[
\begin{array}{c|c|c}
p&Y&W\\ \hline
113&1386+125s&(525+45s)/16\\
313&(-273857259+15479319s)/2&(-255055229+14416577s)/24 .
\end{array}
\]
These are units because \(Y\) is integral and \(W^2d^2=Y^2+4\),
so \(u^2-Yu-1=0\). Here are direct powering checks in the basis
\(1,s,d,sd\), with the first two congruences modulo 25:
\[
 \begin{array}{c|c|c}
 p&\text{at }5&\text{at }\ell\\ \hline
 113&u^{24}=1+5sd&u^{(17^4-1)/5}=4+7s+9d+sd\bmod17\\
 313&u^{624}=1&u^2=8+8s+4d+2sd\bmod11 .
 \end{array}
\]
At 113 the field at 5 has absolute ramification index 2, residue
degree 2 and \(d\) has valuation 1. At 313 it is unramified of
degree 4. Thus both give local fifth powers by the logarithm.
At the witness primes the displayed basis is integral and invertible
locally by the quadratic tower and its discriminants. The residue
degree in \(T\) is 4 at 17 in the first row (the order-four
Frobenius in the field of conductor 113 can only be multiplied
by an involution), and 1 at 11 in the second. Some prime over the
witness therefore gives a non-fifth power. Extension to \(M\)
preserves this since the further degrees are prime to 5.

At 313 also take
\[
       u'=(989+25\sqrt{1565})/2\in U=\mathbf Q(\sqrt{1565}).
\]
Its norm is \(-1\), its fourth power is 1 modulo the cube of
the prime at 5, and its square is \(7+4\sqrt{1565}\bmod11\).
So this too is locally a fifth power at 5 and fails at a place
over 11. The two witnesses live on distinct characters of
\(\operatorname{Gal}(L^+/\mathbf Q)\) by their opposite signs
under inversion of \(\sqrt5\), since \(u'\) has norm \(-1\).
The kernel of the simultaneous test at **all** places over 11
is stable under the whole group. The two nonzero tests therefore
prove injectivity once the dimension bound below is known.

## Bounding the rank at 313

Let \(T_g=\sigma_g^{-1}\) on the class group, where
\(\sigma_g(\zeta_p)=\zeta_p^g\) and \(\sigma_g\) fixes \(\zeta_5\).
The argument at the end of [frobenius.md](frobenius.md) identifies
the possible pairs \((T_g,\omega^e)\) on the minus class group
modulo 5 from the two gcds. They are
\((4,\omega^3)\) and \((2,\omega)\). The \(p\)-trivial part
vanishes. The acting group has order prime to 5. Dualizing and
twisting by \(\omega\) gives two possible Kummer characters,
of order two with a nontrivial \(\sqrt5\) sign, and of order
four with trivial sign. Thus each Kummer eigenspace descends to
\(U\) or \(T\), respectively. Indeed, invariance under the subgroup
fixing that field gives descent by taking a norm and inverting
the subgroup order modulo 5. The valuation condition descends
by the same argument.

We use \(5\nmid h(U)h(T)\), verified just below. It follows that
these descended Kummer spaces consist of units modulo fifth powers.
Each nontrivial character occurs with multiplicity one in the units
modulo fifth powers of its own field, by Dirichlet's unit theorem.
For this last inference the group orders are 2 and 4, the roots
of unity have order 2, and the group algebra splits over
\(\mathbf Z_5\) with integral idempotents. The multiplicities
therefore agree with those in the augmentation representation.
This proves the required upper bound two.

### Small class certificates

All the following finite checks are in
[cusp_tests.py](cusp_tests.py), including the table of norm witnesses.
For \(U\) the Minkowski bound is below 20. At the ramified prime
5 the ideal square is principal. At each split prime below 20
there is an integral element of norm \(\pm\ell^2\) not divisible
by \(\ell\). The inert primes are principal. Thus the class group
has exponent dividing two.

For \(T\) at 313 the discriminant is \(313^3\) by conductor and
discriminant. The bound \(4!\sqrt{313^3}/4^4<521\) applies.
Use the presentation
\[
              x^4+x^3-117x^2+450x-324=0.
\]
Indeed \(38-14x/3-2x^2/3\) has the degree-four characteristic
polynomial of \(d\), irreducible by the tower description above.
At \(\ell\ne313\) the residue degree \(r\) is the order of
\(\ell^{78}\bmod313\), and at 313 it is 1. For every non-inert
\(\ell\) with \(\ell^r\le520\), the script gives an element with
monic integral characteristic polynomial and constant term
\(\pm\ell^r\). Thus one prime, and by conjugacy every prime,
of that norm is principal. This proves \(h(T)=1\) and finishes
the proposed argument.
