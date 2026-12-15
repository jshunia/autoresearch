# The signed quartic–cubic family

## A consequence of two CM comparison theorems

Using the proposed paper proofs in [cm27.md](cm27.md) and
[cm288.md](cm288.md), we obtain the
following family exclusion without any class-number, IUT, abc or
GRH condition.

Let $X,Y,Z$ be nonzero integers with $\gcd(X,Y)=1$, $|Z|>1$, and
suppose
$$
                         X^4+Y^3=Z^m,\qquad m\ge3 .
$$
Let $\mathcal P$ be the set of prime divisors of $m$ at least 17.
If $\mathcal P$ is nonempty, **one** of the following holds for
**all** $p\in\mathcal P$:
$$
       \left(\frac{3}{p}\right)=1,\qquad
       \left(\frac{6}{p}\right)=1 .                          \tag{1}
$$
In particular **no prime $p\equiv7,17\bmod24$ with $p\ge17$
can divide $m$**. This includes 17 itself. More explicitly,
the two surviving sets of residue classes modulo 24 are
$\{1,11,13,23\}$ and $\{1,5,19,23\}$.
Thus one prime from $\{5,19\}$ and another from $\{11,13\}$
modulo 24, both at least 17, are incompatible. The handoff's
simultaneous criterion had two further alternatives from the
two CM comparison curves.

The same claim for Beal triples applies to permutations and sign
choices of the three powers when one exponent is a multiple of 4,
one a multiple of 3, and the third has such a prime divisor.
One first moves the fourth power to the left with positive sign,
absorbing the signs into the cube and the odd prime power.

## Proof

Use [Freitas–Naskręcki–Stoll, *The generalized Fermat equation with
exponents $2,3,n$*](https://www.mathe2.uni-bayreuth.de/stoll/papers/genfermat-final.pdf)
(FNS), Proposition 2.4 and Lemma 2.3, for
$(a,b,c)=(X^2,Y,Z^{m/p})$. The Frey curve
$$
           E:y^2=x^3+3Yx-2X^2,\qquad
                   j(E)=1728Y^3/Z^m
$$
is independent of $p$. A twist $E^{(d)}$, $d\in\{\pm1,\pm2,\pm3,\pm6\}$,
has $p$-torsion isomorphic to that of one of the seven curves of
FNS Lemma 2.3. Use the unconditional local tables and symplectic
criteria of FNS. Their GRH assumption for a separate calculation
at exponent 11 is not used.

### Common curve and two CM alternatives

At $q=5,7$, a prime dividing $Z$ would give trace
$\pm(q+1)\bmod p$ by multiplicative reduction and Tate
uniformization, since $p\ne q$. This is impossible by the Hasse
bound and $q+1+2\sqrt q<17$. Thus both primes are good, and
$4\sqrt q<17$ makes the absolute traces agree as integers.
The following pairs are distinct.

| Cremona class | $|a_5|$ | $|a_7|$ |
|---|---:|---:|
| 27a | 0 | 1 |
| 54a | 3 | 1 |
| 96a | 2 | 4 |
| 288a | 4 | 0 |
| 864a | 1 | 3 |
| 864b | 2 | 3 |
| 864c | 2 | 1 |

In particular a single comparison class works for all of
$\mathcal P$. The point counts from the equations on p. 5 of FNS
are reproduced by [quartic_sieve.py](quartic_sieve.py).

For 27a, FNS Lemma 6.1 forces $p\equiv2\bmod3$.
The curve 27a1 has a short model $y^2=x^3-432$ and is a quadratic
twist of $E_0:y^2=x^3-2$ (twist parameter 6).
Hence [cm27.md](cm27.md) gives integral $j(E)$. By coprimality,
$Z^m\mid1728$, impossible since $m\ge17$ and $|Z|>1$.
This particular exclusion applies already to the full primitive
equation $a^2+b^3=c^p$, $|c|>1$, for this one comparison.

For 288a, FNS Lemma 6.1 forces $p\equiv3\bmod4$, so $p\ge19$.
The model of 288a1 is $y^2=x^3+3x$. Its projective comparison
applies to the untwisted Frey curve as well. By Table 1 in FNS
the possible 2-rows are 2 and 6, both with $2\nmid Z$.
This gives $v_2(j(E))\ge6$, so [cm288.md](cm288.md) forces
$j(E)=1728$, impossible since $X\ne0$. This exclusion too
applies already to $a^2+b^3=c^p$ with $abc\ne0$, $|c|>1$.

### Small-prime tests in the non-CM cases

The following checks reproduce the signed sieve of the handoff's
*technical/A-sextic-comparators.md*, §2. At each of
$q=5,7,11,13,17,19,23$, omitting $q=p$, take all traces of
$y^2=x^3+3Yx-2X^2$ for $X,Y\in\mathbf F_q$ with $X^4+Y^3\ne0$,
and add the two possible values $\pm(q+1)$. Retain a candidate
$(F,d)$ if $(d/q)a_q(F)$ occurs in the set modulo $p$. The
additional twist restrictions used before this test come from
FNS Tables 1–3, with $a=X^2$.

* For 54a the 2-row is 1 and $a\equiv1\bmod4$, so $d=1,-3$.
* For 96a the 2-row must be 5 since 3 is impossible for a square.
  The twist is even. In the 3-row 1 a square must be 1 modulo 9
  among the two displayed options. Thus $d=6$.
* For 864c the 2-row is again 5, requiring an even twist.
  For 864a and 864b the test permits all eight twists.

The full loops are in [quartic_sieve.py](quartic_sieve.py).
For $p=17,19,23,29,31$ and for exact integer equality the only
survivors are
$$
         (864\mathrm a,-3),\qquad(864\mathrm b,-6),\qquad
         (864\mathrm c,2)
$$
and, only at 17, $(96\mathrm a,6)$. For $p\ge37$, reduction of
this test modulo $p$ is the exact test since $24+2\sqrt{23}<37$.

At $p=17$ the extra 96a option is impossible. By FNS Theorem 4.1
as applied on p. 17 at 3, the two multiplicative discriminant
valuations are $-3$ and $2$ modulo 17. The required symplectic
sign is $(-6/17)=-1$. At 2 FNS Lemma 5.2 gives sign $+1$ since
$(2/17)=1$. A single isomorphism cannot have both signs.

### Remaining signs

Use FNS Lemmas 5.2 and 5.3. Row numbers refer to their Tables
1 and 2. A square cannot be 2 modulo 4 or $\pm3$ modulo 9.

| Curve and twist | 2-row | 3-row | sign at 2 | sign at 3 |
|---|---:|---:|---|---|
| 864a, $-3$ | 2 | 7 | $(2/p)$ | $(3/p)$ |
| 864b, $-6$ | 2 | 5 | $(2/p)$ | $(3/p)$ |
| 864b, $-6$ | 6 | 5 | $+1$ | $(3/p)$ |
| 864c, $2$ | 5 | 5 | $+1$ | $(3/p)$ |

The row is fixed by $X,Y$ and the common curve. Equality of the
two signs gives (1). For $p\equiv7,17\bmod24$ we have
$(2/p)=1$ and $(3/p)=(6/p)=-1$. Thus neither possibility holds.

The survivors in the table are non-CM curves; this argument
does not exclude those comparisons when the signs agree.
