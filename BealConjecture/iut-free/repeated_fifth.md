# The location of the primes 2, 5 and p in the repeated-fifth equation

**Research note.** Here and below, "primitive" means pairwise coprime nonzero
signed integers. This is a paper deduction from the imported results listed
below. It uses neither a class-number hypothesis nor an abc bound. It depends
on recent preprints. It does not assert that those inputs have been formally
verified.

## Statement

Let \(p\ge13\) be prime and suppose
\[
                       X^p+Y^p=Z^5.                         \tag{1}
\]
For a primitive solution, one of the following holds.

* \(50p\mid XY\).
* \(10\mid Z,\ p\nmid XY\). If \(p\not\equiv1\bmod 5\) then
  \(p\mid Z\) and every prime \(\ell\mid XY\) satisfies
  \[
    \begin{array}{c|c}
    \ell\bmod5 &\ell\bmod p\\\hline
    1 &1\\
    -1&-1\\
    \pm2&\ell^2=-1\pmod p .
    \end{array}                                             \tag{2}
  \]
  For \(p\equiv1\bmod5\), the bottom two rows still hold.

In particular, away from \(p\equiv1\bmod5\), the three primes \(2,5,p\)
all divide the same side, \(XY\) or \(Z\). This leaves open the allocation
between the two factors of \(XY\). When \(p\equiv3\bmod 4\) in (2), the
bottom row is empty.

## Inputs and conventions

Write \(K=\mathbf Q(\sqrt5)\), \(E=\mathbf Q(\zeta_5)\), and use arithmetic
Frobenius throughout. The two surfaces needed are
\[
 J^-=\operatorname{Jac}\big[y^2=x^5-5Z^2x^3+5Z^4x-2(X^p-Y^p)\big],
 \qquad J_D=\operatorname{Jac}[y^2=x^5+D].
\]
They have real multiplication (RM) by \(\mathcal O_K\) over \(K\).
We use the following precise parts of the literature.

1. [Chen–Koutsianas](https://arxiv.org/abs/2210.02316v2), Theorem 1.1
   and Lemma 7.5 with its proof. Exactly one of \(2,5\) cannot divide
   \(XY\). Outside \(10\), \(J^-\) has good reduction away from \(XY\)
   and purely toric reduction at primes of \(XY\).
2. [Jaswal, the exponent 11 paper](https://manvirjaswal.github.io/papers/x11-y11-z5/jaswal-xpypz5.pdf),
   Theorem 6.7 with its proof. For \(XY\) odd and \(5\nmid XY\), order the
   summands with \(X\equiv-1\bmod4\). This is possible since
   \(32\mid X+Y\). We have \(XY\equiv-1\bmod5\). For one \(D\in\{4,16\}\)
   the modules \(J^-[\lambda]\) and \(J_D[\lambda]\) are isomorphic as
   \(\mathcal O_K/\lambda\)-linear \(G_K\)-modules for every \(\lambda\mid p\).
   Indeed the alternatives in Theorem 6.7 are distinguished by a common
   scalar up to sign, with \(\kappa(16)=2\kappa(4)\ne\pm\kappa(4)\) in
   characteristic 5. The conductor exponent at \(\sqrt5\) is 3, so
   \(v_5(\Phi(-X^p-2Z))=1\), with \(\Phi(x)\) the quintic defining \(J^-\).
   For the last fact see also the next reference, Lemma 4.2.
3. [Jaswal, the class-number paper](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf),
   Propositions 2.3, 2.4, Theorem 3.8 and Propositions 3.9–3.10. When
   \(10\mid XY\), the semisimplification at **each** \(\lambda\mid p\)
   of the residual representation of \(J^-\) is
   \(\eta_\lambda\oplus\eta_\lambda\chi_p\), with \(\chi_p\) cyclotomic
   and \(\eta_\lambda\) a sign character unramified outside \(2,5,\infty\).
   The three results of Section 3 already exclude \(p\nmid XY\)
   except possibly \(p\equiv1\bmod5,\ p\mid Z\). In applying
   Proposition 3.10 the smallest split prime under consideration is 19.
   These inputs do not use the class-number assumptions of that paper's
   Theorems 1.1 and 1.2.

The comparison at the residue characteristic uses the low-ramification
uniqueness of finite flat models
([Raynaud, Théorème 3.3.3](https://doi.org/10.24033/bsmf.1779)).
Here every local field \(K_v\) at \(p\) is unramified, so \(e=1<p-1\).
For good reduction an unramified constituent of the generic \(p\)-torsion
gives an étale subquotient with the same character on the special fiber.
Indeed take schematic closures in the finite flat model and quotients,
then use the unique étale model of the unramified representation.
Moreover an isomorphism of the whole generic \(p\)-torsions extends
over the ring of integers. In particular the geometric \(p\)-rank and
the \(a\)-number agree. For the Jacobian of \(y^2=f(x)\) of genus two
the \(a\)-number equals two minus the rank of the Cartier–Manin matrix,
whose rank can be computed with the coefficients of \(x^{pi-j}\)
in \(f(x)^{(p-1)/2}\), \(1\le i,j\le 2\). This is the rank of one
Cartier operator, before iteration. In contrast, the \(p\)-rank uses
stable rank.

## An elementary improvement of the Stickelberger step

For distinct odd primes \(p,q\) and primitive
\(X^p+Y^p=Z^q\) we claim
\[
 \begin{array}{ll}
 X\equiv Y\bmod q &\Longrightarrow X\equiv Y\bmod q^2,\\
 q\mid XY         &\Longrightarrow q^2\mid XY.
 \end{array}                                                \tag{3}
\]
There is no congruence condition on \(p\bmod q\).
Write \(\zeta=\zeta_p,\ F=\mathbf Q(\zeta)\),
\(\sigma_k(\zeta)=\zeta^k\),
\(A=\sum_{k=1}^{p-1}k\sigma_k^{-1}\).
The ideal of \(\alpha=(X+\zeta Y)/(1-\zeta)^{[p\mid Z]}\) is a
\(q\)-th power. Indeed the \(p\) linear factors of \(X^p+Y^p\)
are pairwise coprime away from \(p\), and \(1-\zeta\) occurs with
valuation exactly one in \(X+\zeta Y\) when \(p\mid Z\). By
Stickelberger's theorem \(A\) annihilates the ideal class group.
Consequently \((\alpha/\bar\alpha)^A\) is a \(q\)-th power, since
a unit divided by its conjugate is a root of unity of order dividing
\(2p\). We can remove the denominator's contribution and any factors
in \(\mu_{2p}\). If the remaining ratio is \(1+qsT\bmod q^2\), we
get \(sAT=0\bmod q\). In fact the \(q\)-th root has residue 1 at
each prime above \(q\), by injectivity of Frobenius, and raising to
the \(q\)-th power then gives 1 modulo \(q^2\), as \(q\) is unramified.

For the first implication put \(Y/X=1+qs\) in \(\mathbf Z_q\). Then
\[
 \zeta^{-1}\frac{X+\zeta Y}{X+\zeta^{-1}Y}\equiv
 1+qsT\bmod q^2,\quad
 T=\frac{\zeta-1}{\zeta+1}
   =\sum_{j=1}^{p-1}(-1)^{j+1}\zeta^j .
\]
Jaswal's Proposition 4.4 uses the coefficient of \(\zeta\) in \(AT\),
namely \(-(p-1)/2\). A different coefficient always works. Put
\(r=2^{v_2(p-1)}\), \(h=(p-1)/r\), so \(h\) is odd. In the integral
basis \(\zeta,\ldots,\zeta^{p-1}\) the coefficient of
\(\zeta^{r^{-1}\bmod p}\) is
\[
 \sum_{j=1}^{p-1}(-1)^{j+1}[rj]_p
 = -r(p-1)/2 -p\sum_{j=1}^{p-1}(-1)^{j+1}
                    \lfloor rj/p\rfloor = r/2.                \tag{4}
\]
Indeed \(\lfloor rj/p\rfloor=\lfloor(j-1)/h\rfloor\) on this
range, giving \(r\) alternating blocks of odd length \(h\), and the
weighted sum of floors is \(-r/2\). Thus \(q\mid s\).

For the second implication switch summands so \(Y/X=qs\). Now
\(T=\zeta-\zeta^{-1}\). The coefficients of \(AT\) are the numbers
\(2k-p\), which include \(1\). This proves (3).

For (1) with \((XY,10)=1\), the condition \(XY\equiv-1\bmod5\)
forces \(X\equiv\pm Y\bmod5\). If \(5\nmid Z\), only the plus sign
is possible. By (3), \(X^p\equiv Y^p\bmod25\). Thus
\(Z\equiv Z^5\equiv2X^p\bmod5\), and \(-X^p-2Z\equiv0\bmod5\).
Every term in \(\Phi(-X^p-2Z)\) is divisible by 25, contradicting
the conductor. We have proved \(10\mid Z\) in this case. For
\(10\mid XY\) we get \(50\mid XY\) directly from (3).

## A good-reduction obstruction at the exponent prime

Let \(p\ge13\). A good reduction of the form \(y^2=x^5+d\),
\(d\in\mathbf F_p^\times\), cannot have an unramified sign constituent
in **each** of the two-dimensional RM pieces of the characteristic-zero
generic \(p\)-torsion over \(K_v\), \(v\mid p\). Here the assertion
concerns good models with RM specializing to the real subfield of the
usual fifth-root action (either identification of \(K\) is allowed).

For \(p\not\equiv1\bmod5\) the \(p\)-rank is zero. In fact only the
indices \(pi-j\) divisible by 5 can contribute to Cartier–Manin, giving
zero or a single off-diagonal entry. The finite flat observation above
suffices even for a single unramified constituent.

Suppose \(p\equiv1\bmod5\), hence \(p\ge31\). Now all the fifth-root
actions are defined over \(\mathbf F_p\). Frobenius \(\pi\) belongs
to \(E\) in \(\operatorname{End}^0_{\overline{\mathbf F}_p} J\).
Indeed this field acts by the automorphism \(x\mapsto\zeta_5x\),
whose norm operator vanishes since the quotient has genus zero. Its
centralizer is itself. This follows by faithfully representing the
endomorphism algebra tensored with \(\mathbf Q_l\), \(l\ne p\),
on the dimension-four rational Tate module. The module is free of
rank one over \(E\otimes\mathbf Q_l\), since all its field factors
act faithfully and their degrees add to four. Frobenius commutes
with that field. The Weil bounds give
\(\pi\bar\pi=p\) and \(\alpha=\pi+\bar\pi\in\mathcal O_K\), with
\(|\alpha|\le2\sqrt p\) at each real embedding.

By the finite flat observation, the étale subquotient on each piece
has Frobenius \(\epsilon_i=\pm1\) for \(i=1,2\). Apply
\(\pi^2-\alpha\pi+p=0\) there. The two reductions of \(\alpha\)
modulo the two primes of \(K\) are \(\epsilon_1,\epsilon_2\).
If the signs coincide, then \(\alpha-\epsilon_1\in p\mathcal O_K\);
its absolute norm is at most \((2\sqrt p+1)^2<p^2\), hence
\(\alpha=\epsilon_1\). Thus \(\pi\) generates an imaginary quadratic
subfield of the cyclic quartic field \(E\), which has only one
quadratic subfield, real. If the signs differ,
\(\operatorname{Tr}\alpha\equiv0\bmod p\) and
\(|\operatorname{Tr}\alpha|\le4\sqrt p<p\), so
\(\alpha=m\sqrt5\), \(m\in\mathbf Z\). Then
\(5m^2=1+kp\le4p\) gives \(0\le k\le3\). Reduction modulo 5
requires \(k\equiv4\bmod5\), a contradiction.

For \(10\mid XY\) the sole open possibility with \(p\nmid XY\)
from Input 3 has \(p\mid Z,\ p\equiv1\bmod5\). The reduction of
\(J^-\) has \(d=-4X^p\), and the RM correspondence specializes to
\(\zeta_5+\zeta_5^{-1}\) (see the correspondence below at \(Z=0\)).
The sign constituents from Input 3 contradict the obstruction. This
proves the first branch of the statement.

## Toric reduction and the support of XY

Assume now \(10\mid Z\). At \(\ell\mid XY\) the torus of \(J^-\)
over the residue field at a place \(w\mid\ell\) of \(K\) has a
character lattice of rank two. Its rationalization is one-dimensional
over \(K\), since RM acts on the torus and a unital field action is
faithful. Residue Frobenius acts with finite order commuting with RM,
hence by \(\epsilon\in\{\pm1\}\). By the uniformization of a purely
toric abelian variety, the Galois constituents at \(w\) on each
\(\lambda\)-piece of \(J^-[p]\) are
\[
                          \epsilon,\quad \epsilon\chi_p .     \tag{5}
\]
Here \(\epsilon\) denotes the unramified character with that
Frobenius value. More explicitly, the uniformizing torus contributes
its cocharacter lattice modulo \(p\) tensored with \(\mu_p\), and
the quotient is the period lattice modulo \(p\). Via the principal
polarization the latter is the character lattice of the torus.
The ranks over the local RM orders are one (torsion-free rank-one
lattices over discrete valuation rings). This argument works for
\(\ell=p\) as well, without treating \(\chi_p\) as unramified there.

If \(\ell=p\), the isomorphisms of Input 2 give the sign constituents
on \(J_D\), a good model at \(p\). This contradicts the preceding
obstruction. Thus \(p\nmid XY\).

Let \(N=\#k(w)\). When \(\ell\equiv-1\bmod5\) we have \(N=\ell\),
and when \(\ell\equiv\pm2\bmod5\) we have \(N=\ell^2\).
In both cases \(N\equiv-1\bmod5\), so Frobenius on \(J_D\) conjugates
\(\zeta_5\) into \(\zeta_5^{-1}\). It anticommutes with
\(\zeta_5-\zeta_5^{-1}\), invertible modulo \(p\), hence has trace zero
on each piece. Comparing (5) gives \(N\equiv-1\bmod p\).

When \(\ell\equiv1\bmod5\), \(N=\ell\) and Frobenius commutes with
the \(E\)-action. Assume \(p\not\equiv1\bmod5\). The quadratic
extension \(E/K\) is inert at every \(\lambda\mid p\), because the
order of \(p\bmod5\) is even. Thus \(J_D[\lambda]\) is one-dimensional
over the quadratic extension of \(\mathcal O_K/\lambda\), and
Frobenius is multiplication by an element of that extension. Its
characteristic polynomial has a root in the ground field by (5), so
the multiplier is already in the ground field. Its two eigenvalues
coincide. Equation (5) gives \(\ell\equiv1\bmod p\). This proves (2).

## Forcing the exponent prime into Z

Suppose \(p\not\equiv1\bmod5\). Equation (2) gives
\((XY)^2\equiv (XY/5)=1\bmod p\) using the Legendre symbol, and
\(X^4\equiv Y^4\equiv1\bmod p\). Therefore \(X^2\equiv Y^2\bmod p\).
When \(p\equiv3\bmod4\), every prime of \(XY\) is \(1\) or \(-1\)
modulo 5, with **the same sign** modulo \(p\). Hence \(XY\equiv-1\bmod p\)
by \(XY\equiv-1\bmod5\), and \(X,Y\) individually have residues
in \(\{1,-1\}\). This gives \(p\mid Z\).

Suppose \(p\equiv1\bmod4,\ p\nmid Z\). We must have \(X\equiv Y\bmod p\).
Then \(J^-\) has good reduction at \(p\) with equation
\[
             y^2=f(x)=x^5-5Z^2x^3+5Z^4x.                     \tag{6}
\]
Input 2 gives an isomorphism on the full \(p\)-torsion, by summing
the RM pieces at a fixed \(v\mid p\).

* For \(p\equiv\pm2\bmod5\), the Cartier–Manin matrix of \(J_D\)
  has rank exactly one. Of \(p-1,p-2,2p-1,2p-2\) exactly one is
  divisible by 5, and the corresponding binomial coefficient is
  nonzero modulo \(p\). For (6) put \(n=(p-1)/2\) and choose
  \(t^2=5Z^4\) over the algebraic closure. Then
  \(f(t/x)=t^3x^{-6}f(x)\), so the coefficients of degrees
  \(j,6n-j\) in \(f^n\) vanish together. As \(n\) is even, only the
  diagonal entries can occur, and \(p-1,2p-2\) are paired.
  The rank is zero or two. This contradicts equality of \(a\)-numbers.
* For \(p\equiv-1\bmod5\) both \(K\) and \(\mathbf Q(i)\) split at
  \(p\). The automorphism \((x,y)\mapsto(-x,iy)\) of (6) is defined
  over \(\mathbf F_p\), squares to the hyperelliptic involution and
  commutes with the RM. Indeed the correspondence for
  \(\omega=\zeta_5+\zeta_5^{-1}\) is
  \[
        x'^2-\omega xx'+x^2+Z^2(\omega^2-4)=0,\quad y'=y
  \]
  (Input 3, proof of Proposition A.2(a)). This is unchanged under
  simultaneous negation of \(x,x'\) and multiplication of both
  ordinates by \(i\). Thus \(K(i)\) embeds, with all actions defined
  over \(\mathbf F_p\). The same centralizer argument shows that
  Frobenius belongs to this quartic CM field. Its valuations at primes
  over \(p\) are integers, nonnegative, summing in conjugate pairs
  to one. Two of its four conjugates are units, so the reduction is
  ordinary, contradicting the \(p\)-rank zero of \(J_D\).

These exhaust \(p\not\equiv1\bmod5\) and prove the assertion.

