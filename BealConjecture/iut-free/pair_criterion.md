# A whole-signature criterion with two independent prime exponents

The following is the combined implication of the local and projective
arguments and [the proposed two-prime comparison](two_primes.md).
Its status for the branch \(q\mid XY,\ p\nmid Z\) is that of the
comparison, which needs expert review. The other branches in this
note are independent of that argument.

Let \(p>q\ge5\) be primes. Use the Fermat quotient
\(Q_q(a)=(a^{q-1}-1)/q\bmod q\) for \(q\nmid a\). Suppose
\[
\begin{split}
 &p\not\equiv1\bmod q,\qquad q\nmid h^-(\mathbf Q(\zeta_{pq})),\\
 &Q_q(2)\ne0,\quad Q_q(p)\ne0,\quad
             (p-1)Q_q(2)+pQ_q(p)\ne0 \quad\text{in }\mathbf F_q.
\end{split}                                                       \tag{1}
\]
Then there is no primitive nonzero signed solution of
\(X^p+Y^p=Z^q\), subject to the comparison above. All positive
multiples of the respective exponents and all admissible signed
permutations are covered by absorbing extra powers in the bases.
The conditions are sufficient. No density estimate or claim that all
primes satisfy the tests is implicit.

## A short anti-logarithm argument including twin primes

We first prove an independent fact for \(p>q\), assuming only
\(q\nmid h^-(\mathbf Q(\zeta_p))\). If \(q\nmid XYZ\), then
\(X\equiv Y\bmod q^2\).

Indeed the quotient
\((X+\zeta_p Y)/(X+\zeta_p^{-1}Y)\) is a \(q\)-th power by the anti
start of [the projective argument](projective.md); its ideal root
is in the minus part, and the root-of-unity correction is harmless.
This step does not need \(q\mid X+Y\). Use the local logarithm from
the handoff, v35, on the unramified ring at \(q\), namely
\[
        \mathcal L(z)=\frac{\sigma_q z-z^q}{q\sigma_q z}\bmod q .
\]
It is additive on products of units and zero on \(q\)-th powers
by expansion modulo \(q^2\). Put \(a=X/Y\), \(x=a\bmod q\),
\(h=(a-a^q)/q\bmod q,\ \lambda=-x^{-1}\).
Then \(x\ne0,-1\) and
\[
 \mathcal L(a+\zeta_p)=\frac{P(\zeta_p)}{x+\zeta_p^q},\qquad
 P(T)=h+x\sum_{i=1}^{q-1}\lambda^i T^i/i .
\]
This follows by expanding the \(q\)-th power over the integers.
The denominators are units because \(p>q\).
Consequently the Laurent polynomial
\[
 P(T)(x+T^{-q})-P(T^{-1})(x+T^q)
                =\sum_{i=1}^q A_i(T^i-T^{-i})
\]
vanishes modulo \(T^p-1\) over \(\mathbf F_q\). It vanishes at
the cyclotomic quotient by the logarithm and at \(T=1\) by
antisymmetry. Multiplication gives
\[
          A_q=-h,\qquad
          A_i=(x^2\lambda^i-\lambda^{-i})/i,\quad 1\le i<q .
\]
If \(p>q+2\) there is no wrap into exponent 2, so \(0=A_2=(1-x^2)/2\).

If \(p=q+2\), the two equalities \(A_3=A_{q-1}\) and
\(A_4=A_{q-2}\) give, respectively,
\[
 (x^2-1)(x^2+3x+1)=0,\qquad
 (x^2-1)(x^4+2x^3+x^2+2x+1)=0.
\]
They are valid also for \(q=5\). Without \(x^2=1\) we would have
\(t=x+x^{-1}=-3\) and \(t^2+2t-1=0\), impossible since
\(9-6-1=2\). Thus always \(x=1\), and then \(h=0\) from the same
Laurent identity. This proves the lift. The argument uses the
actual anti root, so clearing the denominators is permissible here.
In contrast, if one knows only a Stickelberger multiple to be a
power, multiplication by these denominators need not commute with
the group-ring operation.

## The four branches

In (1) the minus class-number test descends to \(\mathbf Q(\zeta_p)\)
by the degree \(q-1\), and to the two index-two CM subfields in
the comparison by norm. Write \(S=X+Y,\ H=(X^p+Y^p)/S\) and
\(\delta=[p\mid Z]\). The factorization in the projective note gives
\[
 G=H/S^{p-1}
       =p^{\delta p}\left(\frac{t}{p^{\delta(p-1)}s^{p-1}}\right)^q .
\]

1. If \(q\mid Z\), then \(q\mid S\) by bijectivity of the \(p\)-th
   power on \(\mathbf F_q\). Apply [Theorem 1](projective.md), using
   its real start and all the minus characters. This includes
   \(\operatorname{ord}_q(p)\) odd greater than one.
2. If \(q\nmid XYZ\), the anti-logarithm argument gives
   \(G\equiv2^{1-p}\bmod q^2\). The displayed factorization thus
   forces \((p-1)Q_q(2)+\delta p Q_q(p)=0\), contrary to (1) for
   either value of \(\delta\).
3. If \(q\mid XY,\ p\mid Z\), the second lift of
   [the Stickelberger calculation](repeated_fifth.md) gives
   \(q^2\mid XY\). Thus \(G\equiv1\bmod q^2\), requiring
   \(Q_q(p)=0\).
4. If \(q\mid XY,\ p\nmid Z\), [the two-prime comparison](two_primes.md)
   gives the contradiction to the class-number condition.

## Arithmetic certificates

[The checker](pair_tests.py) evaluates the character test by elementary
polynomial gcds. Here are the details so the class computation does not
depend on a class-group oracle. Let \(g\) be a primitive root modulo
\(p\), \(v_i=[g^i]_p,\ 0\le i<p-1\). For \(0\le s<q-1\) and a
nontrivial character of the \(p\)-part with value \(x\) at \(g\),
the primitive Bernoulli number for its product with \(\omega_q^s\)
equals the evaluation at \(x\) of the polynomial with coefficients
\[
 b_i=\begin{cases}
 v_i/p,&s=0,\\
 \displaystyle\frac1q\sum_{k=0}^{q-1} k
           \big(w(v_i+pk)^s-w(pk)^s\big),&s>0,
 \end{cases}
\]
where \(w\) is the \(q\)-adic Teichmüller lift, zero at zero.
Group the Bernoulli sum by residue modulo \(p\), using the zero sum
of a nontrivial character and subtracting a constant from every
polynomial coefficient. Integrality follows since the difference
of the power sums after reduction has degree at most \(s\le q-2\)
in \(k\). Compute \(w(a)\equiv a^q\bmod q^2\). For \(s=0\) the
checker drops the unit denominator \(p\). With \(m=(p-1)/2\) the
odd characters are selected by \(T^m+1\) for even \(s\), and by
\((T^m-1)/(T-1)\) for odd \(s\); these have simple roots since
\(q\nmid p-1\). A gcd of 1 asserts all selected evaluations are units.
The remaining odd characters, trivial at the \(p\)-part, are tested
by \(q^{-1}\sum_{i=1}^{q-1} i w(i)^s\), except \(s=q-2\).
That last numerator is \(-1\bmod q\), so its single denominator is
canceled by the \(q\)-part of the number of roots of unity.
The analytic relative class-number formula
([Washington, *Introduction to Cyclotomic Fields*, Theorem 4.17](https://doi.org/10.1007/978-1-4612-1934-7))
therefore gives exactly the required test.

Examples of the different branches of the calculation:

| \(p,q\) | \(\operatorname{ord}_q p\) | \(\operatorname{ord}_p q\) | \(Q_q(2),Q_q(p),(p-1)Q_q(2)+pQ_q(p)\) | character test |
|---|---:|---:|---|---|
|17,7|6|16|2,3,6|passes|
|23,7|3|22|2,4,3|passes|
|47,7|6|23|2,2,4|passes|
|13,11|10|12|5,10,3|passes|
|19,17|8|9|13,4,4|passes|
|23,19|9|22|3,1,13|passes|
|29,23|11|7|17,7,12|passes|
|43,41|20|7|23,2,27|passes|

The negative controls \((19,7),(11,7)\) fail different lift tests
even though their character tests pass. At \((41,37)\) the
\(q\)-only character with \(s=31\) fails. At \((17,5)\) the failure
comes from the \(p\)-part with \(s=3\). The certificates do not
address the generality of the geometric proof.

