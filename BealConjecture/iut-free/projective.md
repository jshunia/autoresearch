# Projective descent with a moving pair of indices

This develops the projective descent of the handoff, v37,
`technical/D-projective-descent.md`, itself based on
[Jaswal, Theorems 4.5–4.6](https://manvirjaswal.github.io/papers/xp-yp-z5/jaswal-xpypz5-class-numbers.pdf).
The first change treats odd order greater than one for \(p\bmod q\).
The second treats a subset of the split case at \(q=5\) using reciprocity
and the classes of the primes above \(p\).

## Statements

Let \(p,q\ge5\) be distinct primes. Put \(S=X+Y\) and suppose
\[
                X^p+Y^p=Z^q,\quad (X,Y)=1,\quad XYZ\ne0 .
\]
Assume \(q\mid S\). This is equivalent to \(q\mid Z\) if \(p\nmid q-1\).
Set \(F=\mathbf Q(\zeta_p)\), \(F_0=F^+\), \(\xi=\zeta_q\),
\(K=F(\xi)\), \(L=F_0(\xi)\), \(E=L^+=F_0\mathbf Q(\xi)^+\).
In this note \(K,L\) have the meanings in the handoff, so for \(q=5\)
the present \(L\) is \(M'\) of [the one-group criterion](off_diagonal.md).
Let \(\tau_a\) fix \(F\) and send \(\xi\) to \(\xi^a\). Use \(C_e\)
for the \(a^e\)-eigenspace of the \(\tau_a\) on
\(\operatorname{Cl}(L)/q\), and \(C_e^{\rm sp}\) for its image after
quotienting out the classes of the primes above \(p\). Define
\[
 J=\{e:1\le e\le q-2,\ e\text{ odd},\
       q\equiv3\bmod4\ \text{or}\ e\equiv3\bmod4\}.
\]
For \(p\equiv1\bmod4\) choose \(d^2=-1\bmod p\) and let \(\rho\)
send \(\zeta_p\) to \(\zeta_p^d\) and fix \(\xi\). On \(L\) this is an
involution. Superscripts \(+,-\) on the \(C_e\) denote its eigenspaces.

**Theorem 1.** Suppose \(p\nmid Z\) or \(p\not\equiv1\bmod q\).
Either of these sets of class conditions excludes the solution.

* \(\operatorname{Cl}(F)[q]^-=0\) (minus for complex conjugation)
  or \(C_1=0\), together in either case with \(C_e=0\) for all
  \(e\in J\).
* \(p\equiv1\bmod4,\ C_1^-=0,\ C_e^+=0\) for all \(e\in J\).

In particular \(5\nmid h^-(L)\) suffices at \(q=5,\ p\not\equiv1\bmod5\).
Here \(h^-(L)=h(L)/h(E)\).

**Theorem 2.** For \(p\equiv1\bmod q,\ p\nmid Z\), there is no solution
if \(p\not\equiv1\bmod q^2\) or \(C_1=0\).
For \(q=5,\ p\equiv1\bmod5,\ p\mid Z\), there is no solution if
\[
 C_1^{\rm sp}=C_3^{\rm sp}=0,\qquad
               \eta=(1+\sqrt5)/2\notin\mathbf F_p^{\times5}.       \tag{1}
\]
Either root for \(\sqrt5\) gives the same test. A sufficient criterion
for the two vanishing conditions in (1) is
\(v_5(h^-(L))=v_5(p-1)\). It also implies \(C_1=0\).

## Kummer observation

Use valuations of \(K\) throughout, normalized to integer value groups.
At \(Q\mid q\) the ramification index over \(\mathbf Q\) is \(q-1\),
at \(P\mid p\) it is \(p-1\). If \(R\in E^\times\) has valuations
divisible by \(q\) and \(v_Q(1-R)\ge q+1\) at every \(Q\mid q\),
then \(L(R^{1/q})/L\) is unramified. Indeed the logarithm gives a
local \(q\)-th root in \(1+Q^2\), and \([K:L]=2\) allows descent by
norm. Away from \(q\), divide by a local \(q\)-th power to reduce to a
unit and use the étale equation. If \(v_P(1-R)>0\) at every \(P\mid p\),
the extension also splits completely there by Hensel's lemma.

If nontrivial this gives a cyclic quotient of order \(q\) of
\(\operatorname{Cl}(L)/q\), or of the corresponding quotient with
the primes above \(p\) killed in the split situation. For a base
automorphism \(\gamma\) carrying \(R\) to \(R^\epsilon\) with
\(\epsilon=\pm1\), its action on this quotient is
\(\epsilon\omega(\gamma)\), where \(\gamma(\xi)=\xi^{\omega(\gamma)}\).
This follows by conjugating the Kummer automorphism multiplying the
root by \(\xi\), and by equivariance of Artin reciprocity. Only the
subgroup preserving \(R\) up to inversion is used. In particular all
possible characters are odd in the \(q\)-factor. If the relevant
components vanish, \(R\) has a unique real \(q\)-th root in \(E\)
by norm and oddness of \(q\).

## Starts and the first part of Theorem 2

Let \(\delta=[p\mid Z]\), \(n=v_q(Z)\). By LTE,
\[
 v_q(S)=qn,\quad v_p(S)=qv_p(Z)-\delta,\quad
 S=p^{\delta(q-1)}s^q,\quad (X^p+Y^p)/S=p^\delta t^q .
\]
The ideal of \((X+\zeta_p^iY)/(1-\zeta_p)^\delta\) is a \(q\)-th
power for every \(i\ne0\bmod p\). Indeed away from \(p\) the
linear factors are pairwise coprime. At \(p\), \(X+\zeta_p^iY\)
has valuation \(\delta\) in \(K\).

For the anti start of Theorem 1 take
\[
                   u^q=(X+\zeta_pY)/(\zeta_p X+Y).
\]
Under the minus condition on \(F\) the ideal root is principal.
Taking the ratio to the conjugate removes the unit up to a root of
unity, hence a \(q\)-th power since \((q,2p)=1\). This proves the
square of the ratio is a \(q\)-th power and hence the ratio itself.
We have \(u\in F,\ u\bar u=1\), and the valuations of \(1+u^q\)
are \(N=(q-1)qn\) at \(q\), \(M=(p-1)v_p(S)-\delta\) at \(p\),
and multiples of \(q\) elsewhere. Use the identity
\(1+u^q=S(1+\zeta_p)/(\zeta_pX+Y)\).

For the real start use \(N_i(\theta)=-(\theta^i-\theta^{-i})^2\)
and put
\[
 B_i=S^2/N_i(\zeta_p)-XY
     =\frac{(X+\zeta_p^{2i}Y)(X+\zeta_p^{-2i}Y)}{N_i(\zeta_p)},
 \qquad R_0=B_1/B_b .
\]
Take \(b=2\), or \(b=d\) for the paired condition, or any
\(b\ne0,\pm1\bmod p\) when using \(C_1=0\).
At \(p\), \(v_P(B_i)=2\delta-2\) is independent of the index.
The valuations of \(R_0\) are multiples of \(q\), and
\(1-R_0=S^2(1/N_b-1/N_1)/B_b\) has valuations
\(N=2(q-1)qn\) at \(q\), \(M=2((p-1)v_p(S)-\delta)\) at \(p\),
and multiples of \(q\) elsewhere. Here \(1/N_b-1/N_1\) has
valuation \(-2\) at \(p\) and is a unit off \(p\), by factoring
the difference of the two \(N_i\)'s into two root differences.
All \(\tau_a\) fix \(R_0\), and in the paired case \(\rho\) inverts it.
The Kummer observation gives \(u=-R_0^{1/q}\in F_0\), using \(C_1=0\)
or \(C_1^-=0\) as appropriate, or \(C_1^{\rm sp}=0\) if \(p\mid Z\).
In the paired case \(\rho u=u^{-1}\).

When \(p\equiv1\bmod q,\ p\nmid Z\), reduction of \(R_0\) at \(p\)
gives \(b^2\) in \(\mathbf F_p^\times\). Choose \(b\) primitive.
This is not a \(q\)-th power and rules out \(C_1=0\) for a solution.
Also, reduction of \(t^q=(X^p+Y^p)/S\) modulo \(q^2\) gives
\(t^q\equiv p X^{p-1}\bmod q^2\), by expanding \(Y=S-X\).
Since \(q\mid p-1\), this requires \(p\) to be a \(q\)-th power
modulo \(q^2\). As \(p\equiv1\bmod q\), it follows that
\(p\equiv1\bmod q^2\).

## Terminal step

In each step \(N=v_Q(1+u^q)>2q\) at every \(Q\mid q\), and outside
\(pq\) the valuations of \(1+u^q\) are multiples of \(q\).
At \(P\mid p\) we allow the valuations \(M_P\) to vary, keeping
\(M_P\ge0\). For \(q\equiv1\bmod4\) fix \(c^2=-1\bmod q\).
Use two nonzero indices \(i,j\) distinct up to sign modulo \(q\),
with \(j=ci\) if \(q\equiv1\bmod4\). Put
\[
 A_i(u)=\frac{(1+u)^2}{N_i(\xi)}-u
       =\frac{(\xi^i u+\xi^{-i})(\xi^{-i}u+\xi^i)}{N_i(\xi)},
 \quad R=A_i/A_j,\quad
 1-R=\frac{(1+u)^2(1/N_j-1/N_i)}{A_j}.
\]
All factors are nonzero since \(1+u^q\ne0\), and \(R\in E\),
also for the first anti input by considering \(A_i/u\).
For the paired hypothesis \(\rho R=R\) since \(A_i(u^{-1})=u^{-2}A_i(u)\).
In the quarter-character case \(\tau_c u=u\) or \(u^{-1}\),
so \(\tau_c R=R^{-1}\). This restricts the Kummer quotient to
characters \(e\equiv3\bmod4\), since \(c^e=-c\).

At \(q\), \(u\equiv-1\bmod Q\) and \(v_Q(1+u)\ge2\) by ramification
over \(E\) or \(F\). Binomial expansion gives \(v_Q(1+u)=N-(q-1)\).
Each \(A_i\) is a unit and \(v_Q(1-R)=2(N-q)>2q\).
Outside \(pq\), if \(u\) is a unit the linear factors
\(\xi^k u+\xi^{-k}\) of \(1+u^q\) are pairwise coprime locally,
and each valuation is divisible by \(q\). At poles of \(u\),
\(v(A_i)=2v(u)\), and at zeros \(v(A_i)=0\). Thus outside \(pq\)
both \(R\) and \(1-R\) have valuations divisible by \(q\).

### Choosing indices above p for Theorem 1

When \(M_P=0\), all linear factors are units, since \(u\) cannot
have a pole. When \(M_P>0\), the residue of \(-u\) is a \(q\)-th
root of unity. If it is 1 the noncentral factors are units and
\(v_P(1-R)=2M_P\). This happens automatically if
\(f=\operatorname{ord}_q p\) is even. Indeed the residue field in
\(E\) then has degree \(f/2\), and the one in \(F\) degree one.
In the case \(p\nmid Z\), all \(M_P\) start and remain zero.

Suppose \(f>1\) is odd. The first input belongs to \(F\), so that
the same central conclusion holds at the start. In subsequent steps
\(u\in E\), which has exactly \((q-1)/(2f)\) primes above \(p\).
At each one at most **one** of the \((q-1)/2\) signed indices can
be bad, meaning that its \(A_i\) is not a unit. Indeed \(u\) is
integral there, the linear factors are pairwise coprime, and \(A_i\)
belongs to \(E\), so the bad signed index does not depend on the prime
of \(K\) chosen above it. At most a fraction \(1/f\le1/3\) of the
signed indices is bad at any prime. We can choose two good indices,
and when \(j=ci\) is required we can choose an entire pair since
\(i\mapsto ci\) is fixed-point-free on signed indices. Make the
choice anew at every step. Now \(v_P(R)=0\) everywhere above \(p\).
At noncentral residues \(v_P(1-R)=0\), and at central residues the
new valuation is \(2M_P\). This closes the local induction.

### The split case for Theorem 2

Use only the real start, \(q=5,\ c=2\). Here \(M=2((p-1)v_p(S)-1)\)
is positive and prime to 5. We show that if \(M_P=M\) at all primes
over \(p\), then every residue of \(u\) is \(-1\). This makes
\(v_P(1-R)=2M\) everywhere, so the induction stays in the same case.

There are four primes of \(L\) at \(p\), cyclically permuted by
\(\tau_2\) and conjugate in pairs. Suppose \(u\ne-1\) in the residue
field at \(P\), so one noncentral factor \(\xi^i u+\xi^{-i}\)
vanishes. Because \(\tau_2 u\) equals \(u\) or \(u^{-1}\), at
\(\tau_2 P\) the vanishing index is \(\pm2i\), a different signed
index. At the conjugate \(\bar P\) it is \(-i\). Consequently
\[
     \phi_i=\frac{\xi^i u+\xi^{-i}}{\xi^i-\xi^{-i}},
       \qquad D_i=\phi_i/\phi_{-i}\in L^\times
\]
has normalized \(L\)-valuations \(M/2,-M/2\) at \(P,\bar P\), and
zero at the other two primes. The factor two is the ramification
index of \(K/L\) at \(p\), since \(M\) used \(K\)-valuations. Off \(5p\) all its
valuations are divisible by 5. At 5 we have
\(\phi_i=-1+\xi^i(1+u)/(\xi^i-\xi^{-i})\), so \(D_i\equiv1\)
to depth at least \(N-5\ge6\) and \(D_i\) is a local fifth power.

Apply the product formula for the fifth Hilbert symbol to
\(D_i,\eta\) over \(L\). At primes off \(5p\) the symbols are trivial
by the tame formula since \(\eta\) is a unit. At primes over 5 they
are trivial by local fifth powering. At the two remaining primes
\(P,\bar P\), the symbols are equal. Indeed conjugation sends
\(D_i\) to its inverse, fixes \(\eta\), and inverts the value in
\(\mu_5\). Each is nontrivial by the tame formula since the residue
field is \(\mathbf F_p\), the valuation is prime to 5 and
\(\eta\) is not a fifth power there. Their product cannot be 1.
This proves the central assertion.

### Descent and strict decrease

The local verifications now give a \(q\)-th root by the Kummer
observation. In the split argument \(v_P(1-R)>0\) at every \(P\mid p\),
so only \(C_3^{\rm sp}\) is needed at the terminal step.
Use \(u'=-R^{1/q}\in E\). In the paired case \(\rho u'=u'\),
and when \(q\equiv1\bmod4\), \(\tau_c u'=u'^{-1}\), by uniqueness
of real roots.

Count primes of \(K\) outside \(pq\) with \(v(1+u^q)>0\). For the
new input precisely the primes with \(v(1+u)>0\) survive. This
follows from the displayed formula for \(1-R\), including at poles of
\(u\) or zeros of \(A_j\). Once \(u\) is real the count strictly
decreases. Indeed consider the chosen good signed index \(i\).
If no prime outside \(pq\) divides \(A_i\) where \(u\) is a unit,
then \(\phi_i/\phi_{-i}\) is a global unit, with \(\phi_i\)
defined by the same formula for arbitrary \(q\). At \(p\) this uses
the choice of good indices, at \(q\) the expansion at \(-1\), and
at poles the cancellation of equal valuations. All its complex
absolute values are one, since \(u\) is totally real. Thus it is a
root of unity. Its congruence to 1 modulo \(Q^2\) implies it equals
1 by the local logarithm. This contradicts
\(\phi_i-\phi_{-i}=(\xi^i+\xi^{-i})(1+u)/(\xi^i-\xi^{-i})\ne0\).
The count therefore cannot continue indefinitely. This proves the
exclusions.

## Why the relative class-number test works in the split case

For \(q=5,\ p\equiv1\bmod5\), write \(B=\mathbf Q(\xi)\),
\(n=(p-1)/2,\ a=v_5(n)\).
In \(L/B\) each of the four primes above \(p\) is totally ramified
of degree \(n\). Label the primes of \(L\) by
\(P_i=\tau_2^i P_0\) for \(0\le i<4\), and use indices modulo 4.
Their classes have order dividing \(n\) since \(B\) has class number
one. We claim that the 5-primary minus class group generated by these
primes has order at least \(5^a\), already in character 3.

To see the relations, suppose \(\prod_i P_i^{b_i}=(z)\) and choose
a generator \(\sigma\) of \(\operatorname{Gal}(L/B)\).
Then \(v=\sigma(z)/z\) is a unit and \(v/\bar v\) is a root of unity.
At all four primes a common uniformizer from \(F_0\) gives the same
tame character \(t\) for \(\sigma\), of order \(n\) in
\(\mathbf F_p^\times\). Hence \(v/\bar v\) reduces at \(P_i\) to
\(t^{b_i-b_{i+2}}\). The only roots of unity in \(L\) have order
dividing 10. The fifth roots reduce at \(P_i\) to the corresponding
values at \(P_0\) raised to \(2^{-i}\bmod5\). Projecting
\(\mathbf F_p^\times\) onto its 5-part now shows that the vector
\((b_i-b_{i+2})_i\bmod5^a\) belongs to the character-1 line (its
entries are a multiple of \(5^{a-1}\) times \(2^{-i}\bmod5\)).
In particular its projection onto character 3 is zero.

Equivalently, the map from the four formal prime generators over
\(\mathbf Z_5\) to the 5-primary class group is injective on their
character-3 line modulo \(5^a\). Here use the Teichmüller lift of
2 for the eigenvalues. To justify passing to 5-primary relations,
a vector killing only the 5-component can first be multiplied by an
integer prime to 5 to kill the remaining components. Then approximate
5-adic coefficients modulo \(5^a\), since the classes are killed by
\(n\). The operator \(1-\tau_2^2\) on character 3 multiplies by 2.
This proves the claim. If \(v_5 h^-(L)=a\) that line accounts for
the full minus part, proving the last assertion of Theorem 2.

