# A uniform obstruction to the Eisenstein CM comparison at 3

## Result and its inputs

Let $p\ge17$ be prime, $p\equiv2\bmod3$. Let $E_0:y^2=x^3-2$.
Suppose $E/\mathbf Q$ admits a Galois-equivariant projective linear
identification of its $p$-lines with the $p$-lines of $E_0$.
Under the opposite-character identity in §1, the following is impossible:
$$
                  j(E)\ne0,\qquad v_3(j(E))\ge6 .              \tag{A}
$$

Consequently the $27\mathrm a$ comparison for the signed equation
$$
 X^4+Y^3=Z^m,\quad XYZ\ne0,\quad |Z|>1,\quad
 \gcd(X,Y)=1,\quad p\mid m
$$
is excluded throughout this inert range, given the global
inputs below. In particular this treats the handoff's
$p\equiv17\bmod24,\ p\ge41$ progression without any further
tests depending on the exponent. There is no bound on the number or
multiplicities of the primes of $Z$. The argument concerns one
comparison curve. Other modular comparisons still require analysis.

This is a proposed paper proof, with a finite arithmetic certificate
for the Hecke lemma. The global identity used is the one in
*technical/A-opposite-characters.md* in the supplied handoff.
The application to powers also uses the signed comparison argument
in *technical/A-frey-divisibility.md* §2 and
[Freitas–Naskręcki–Stoll](https://www.mathe2.uni-bayreuth.de/stoll/papers/genfermat-final.pdf)
(FNS). No IUT, height cutoffs or GRH enter. The method at 3 is
different from the auxiliary tests at 13 and from the calculation on
the bad fibre at $p$ in [bad_prime.md](bad_prime.md).

## 1. Logarithmic identity and indexing

Write $k=\mathbf Q(\sqrt{-3})$, $F=H_{3p}$ the ring class field of
conductor $3p$, $G=\operatorname{Gal}(F/k)$, $n=p+1$, $N=n/3$.
By the class number one of $k$ the local unit description of $G$ is
$$
  \left(\frac{(\mathcal O_k/3)^\times}{(\mathbf Z/3)^\times}
  \times \frac{\mathbf F_{p^2}^\times}{\mathbf F_p^\times}\right)
       \big/(\mathcal O_k^\times/\{\pm1\}).
$$
The group of units in the denominator maps isomorphically to the
first factor, of order three. Thus $G$ is cyclic of order $n$, and
inertia at 3 over $k$ is its subgroup of order three. Complex
conjugation acts on $G$ by inversion. By CM reciprocity the action on
the lines of $E_0[p]$ over $k$ is the regular action of $G$ on the
projective line. One can also see the full field from the pairs
below with source of conductor 3, for which there are no extra
automorphisms.

Choose a generator of $G$ and use additive indices $i\bmod n$.
Denote translation by $N$ by $\tau$, and by $n/2$ by $\sigma$.
Start the $E_0$ lines at a complex-conjugation-fixed line.
Use $P_i$ for the points on $X_0(p)$ with source $E_1=E_0/H$,
where $H$ is the rational 3-line with $x=2$, transporting the lines
by the 3-isogeny. Its invariant is $s_1=-12288000$ and it has CM
by the order of conductor 3. Use $Q_i$ for the points with source
$E$ and the lines from the projective comparison. Both orbits are
defined over $F$. We use the same symbols for their classes minus
infinity in $J=J_0(p)$.

Let $S=H^0(X_0(p)_{\mathbf Z_3},\Omega^1)$ and $\mathbb T$ be the
full cuspidal weight-two Hecke algebra over $\mathbf Z_3$. Identify
$\mathbb T$ with $S^*$ by $T\mapsto(f\mapsto a_1(Tf))$. This is
perfect by $q$-expansion, since $a_m=a_1\circ T_m$ and the smooth
special fibre is geometrically connected. Prime-to-3 auxiliary
markings can be used on the moduli charts below. At the supersingular
point no order-three automorphism fixes a $p$-line, by inertness.
In particular this calculation does not require passing through
a wild stabilizer on the coarse marked curve.

Set $L^P_i=\log_J P_i$ and $L^Q_i=\log_J Q_i$, as functionals on
$S$, with one fixed embedding above 3. The global input is
$$
 \left(\sum_i z^{-i} L^P_i\right)\left(\sum_i z^i L^Q_i\right)
  =\left(\sum_i z^i L^P_i\right)\left(\sum_i z^{-i} L^Q_i\right)
             \qquad (z^n=1).                                \tag{1}
$$
This holds in the characteristic-zero Hecke algebra after extending
scalars. It follows from the handoff's rank-one implication applied
to every newform factor. On a character where the CM point is
nonzero, the CM and comparison projections are proportional and have
the same ratio on the inverse character, since complex conjugation
acts on points with the coefficients held fixed. Where it is zero the
opposite CM projection also vanishes. We do not assume any particular
CM projection is nonzero. The expansions below will detect one.

## 2. One marked chart for all three curves

Use valuation $v(3)=1$, $\rho^2=-3$, and an unramified coefficient
field large enough for the special markings. In characteristic three
there is just one supersingular invariant. Use the family
$$
 \mathcal E_w:\quad y^2=x^3+w x^2-x,\qquad
      j(w)=256\,\frac{(w^2+3)^3}{w^2+4}.                    \tag{2}
$$
Here $w$ is a parameter of the deformation with a chosen special
identification. Indeed one translates a selected root of the cubic
to zero and rescales the coefficient of $x$ to $-1$ by a fourth
root. Choices with specified special values lift uniquely, since
the cubic is separable on the special fibre and 2 is invertible.
Alternatively use this construction with an ordered 2-torsion
marking and a further tame level. The family covers the disc of
potentially good curves reducing to this invariant over
$\overline{\mathbf Q}_3$. Each marked $p$-line of
$\mathcal E_*=\mathcal E_{w=0}\bmod3$ lifts uniquely across the
formal disc, since $p\ne3$.

All three source curves reduce to this supersingular curve. For
$E_0$ one has $w=\pm\rho$. For $E_1$, $v(s_1)=1$ gives $v(w)=1/6$
and
$$
               \overline{w^6/3}=-1,\qquad
               \overline{w^3/\rho}=\epsilon\in\{1,-1\},      \tag{3}
$$
since $s_1/3\equiv-1\bmod3$ and $256/4\equiv1\bmod3$.
For $E$ condition (A) gives a choice $w_0=\pm\rho$ such that
$$
                   w=w_0+\delta,\qquad
          \infty>t=v(\delta)\ge3/2.                         \tag{4}
$$
Indeed $v(w^2+3)\ge2$ forces $v(w)=1/2$, and one of
$w-\rho,w+\rho$ has valuation $1/2$. This is the only use of (A).

The projective automorphism group of $\mathcal E_*$, meaning its
automorphisms modulo $\{\pm1\}$, is $S_3$. On $x$ the automorphisms
are $x\mapsto\pm x+b$ for $b\in\mathbf F_3$ with corresponding
scalings of $y$. The order-three group acts freely on $p$-lines.
In the indexing from $E_0$ its two generators give $\tau,\tau^{-1}$.
This follows either by specializing the CM automorphisms or by the
wild inertia at 3. Its centralizer in $\operatorname{PGL}_2(\mathbf F_p)$
is the nonsplit torus of order $p+1$: the two eigenvalues are
conjugate and the eigenlines cannot be interchanged by a centralizer
element since their ratio has order three. Thus the torus gives the
regular cyclic indexing of the special lines. An involution in
the automorphism group inverts this torus and acts on indices by
$i\mapsto h-i$ for some $h$.

This description also controls the two transported markings. The
map on $p$-torsion to $E_1$ specializes to the degree-three isogeny
of supersingular curves, a relative Frobenius up to isomorphism. It
normalizes the order-three group. For $E$, a choice of good models
gives an identification of special $p$-lines by smooth proper
specialization. The comparison intertwines the two projective wild
inertia actions. Inertia on the marked good special curve acts
through automorphisms by uniqueness of the good model and trivial
action on the residue field. Its wild image on the lines has order
three, the unique group of that order in $S_3$. Hence the
identification normalizes that same cyclic subgroup. The normalizer
acts on the line indices by $i\mapsto h\pm i$, since it preserves
or interchanges the two eigenlines and therefore acts on the
torus by identity or inversion. These changes of origin and
orientation will be allowed independently on the two arrays.


## 3. Special slopes and the change of 2-torsion root

For $f\in S$ write its pullback at the $i$th special line as
$$
             (s_i+a_i w+b_i w^2+\cdots)\,dw.                 \tag{5}
$$
These are integral functionals over an unramified extension. Write
$S_i=\bar s_i$ for their leading reductions. We need three properties:
$$
   S_{i+N}=S_i,\qquad S_{h-i}=-S_i,\qquad
                  \bar b_i=T_3 S_{i+n/2}.                   \tag{6}
$$
Here $h$ in the second identity corresponds to $x\mapsto-x$.
This involution is lifted by $w\mapsto-w$, giving the minus sign.
The order-three automorphism has tangent 1, giving the first identity.

For the third identity use the Cartier operator on regular
differentials. On differentials defined over $\mathbf F_3$ it agrees
with $T_3$ by $q$-expansion, since $T_3$ extracts the coefficients
at multiples of 3 on reduction. In parameter $w$, the constant
coefficient of the Cartier image is $\bar b_i^{1/3}$. Cubing the
constant term at the $i$th line of a form defined over $\mathbf F_3$
transports it by Frobenius on the special lines. This Frobenius
commutes with the translations $x\mapsto x+b$ and squares to
$[-3]$, by the point count $\#\mathcal E_*(\mathbf F_3)=4$.
It gives the half-turn in the torus. In fact $1+2\tau_{\rm aut}$
for the order-three endomorphism $\tau_{\rm aut}$ also squares to
$-3$ and is purely inseparable of degree three, and their quotient
is an automorphism commuting with $\tau_{\rm aut}$. Equivalently
the Frobenius has trace zero and determinant 3 on $p$-torsion and
cannot be scalar. This proves the third identity first on rational
forms and then by linear extension.

For every nonzero differential $f$ on the special fibre,
the sequence $S_i(f)$ is nonzero. Indeed vanishing at all these
lines would make the quotient of the weight-two form by Hasse,
also of weight two, regular everywhere. In this coordinate Hasse
is $w$ up to a unit, from the coefficient of $x^2$ in the cubic,
so the zeros are simple on the marked chart. The quotient is regular
also at the cusps and zero there. It must be zero on the proper
curve. This reasoning uses the Kodaira–Spencer identification on
a fine auxiliary level, so it also applies at the lines fixed by
a tame automorphism.

To compare three lines related by $\tau$ we can hold the line fixed
and use $w,T(w),T^2(w)$ in the same chart. Indeed change the selected
root to one of the other two. If $r^2+wr-1=0$, translation by $r$
and rescaling give
$$
                T(w)=\frac{3r+w}{\sqrt{wr-2}} .              \tag{7}
$$
Choose the root of the denominator congruent to 1 at the special
point. The procedure is defined over the unramified integers and
induces the cyclic rotation of the special 2-torsion roots. Its cube
is the identity on the parameter. This follows by lifting the
permutation on 2-torsion, since an isomorphism preserving all the
roots in their original order and the specified special scaling
leaves $w$ fixed. Reversing the rotation replaces $T$ by its inverse,
given by the other choice of $r$. In particular
$$
         T(w)-w\equiv c w^2+O(w^3)\pmod3,\qquad c=\pm1
                                                        \tag{8}
$$
with integral series, and $T$ fixes both $\pm\rho$. This last fact
also follows directly by squaring (7) at $w^2=-3$ and choosing the
root near 1. Its derivative at either fixed point is a primitive
cube root of unity, by finite order and nonidentity in characteristic
zero. The choice of $T$ is made separately in the two orbits so that
it computes the shift $i\mapsto i+N$ while holding the line fixed.
The integrals are taken after this chart change, so the start and
end lie in the same residue disc.

## 4. The first surviving digits of the projections

For $\theta\in\mu_3\setminus\{1\}$ put
$$
       D^R_\theta(i)=\sum_{a=0}^2\theta^{-a} L^R_{i+aN},
                        \qquad R=P,Q.
$$
The sum of the weights is zero. Thus all its entries can be evaluated
by differences of local primitives of (5) in the disc. This follows
from pullback of invariant differentials by the Abel map and the
abelian logarithm on a residue disc. The series converge at the
stated positive valuations, including the terms with denominators
divisible by 3.

### CM orbit

Here $v(w)=1/6$. Put $d=T(w)-w$ and $e=T^2(w)-2T(w)+w$.
By (8),
$$
     \overline{d/w^2}=c,\qquad \overline{e/w^3}=2c^2 .
$$
For the second equality expand $(T-1)(w+d)-(T-1)(w)$, where
$T-1$ denotes $T(w)-w$. The constant term cancels and the linear
coefficient of $T-1$ is divisible by 3.

For a primitive $I$ of (5) set
$$
          U=I(w+d)-I(w),\qquad
          V=I(w+2d+e)-2I(w+d)+I(w).
$$
With $s_i,b_i$ indexed by the actual special line, we get
$$
 \bar U=-c\bar b_i,\qquad
             \overline{V/\rho}=2\epsilon(S_i-\bar b_i).     \tag{9}
$$
Indeed in expanding $I(w+d)-I(w)$ the term of index $k$ has
order at least $k/3-v_3(k)$. Only $k=1,3$ can have order at
most $1/2$. Its cubic term is $b(w)d^3/3$ with
$b(w)$ the quadratic Taylor coefficient of the differential
at the translated origin. Here $b(0)=b_i$ and the coefficients of
$w,w^2$ in $b(w)$ are divisible by 3, being multiples of
$\binom32,\binom42$. Thus $b(w+d)-b(w)$ has order greater than
$1/2$. In $V$ the linear terms give $s_i e$ to the indicated
precision, since the correction from the change of the constant
coefficient has order at least $2/3$. For the cubic terms,
$((d+e)^3-d^3)/3$ contributes only $e^3/3$ at that precision.
Now (3) gives (9).

Since $D^P_\theta=(\theta-1)U+\theta V$ we obtain, for either choice,
$$
        v(D^P_\theta)\ge1/2,\qquad
       \overline{D^P_\theta(i)/\rho}= A S_i+B T_3 S_{i+n/2},
       \qquad A\in\mathbf F_3^\times,\quad B\in\mathbf F_3.  \tag{10}
$$
Here $A=2\epsilon$ and $B=-2\epsilon-c\,\overline{(\theta-1)/\rho}$.
Valuation inequalities for a functional mean the inequality on
every integral test form. Only $A\ne0$ and $B/A\in\{0,\pm1\}$
will be used.

### Comparison orbit

Let $\zeta=T'(w_0)$ with the chart convention for $Q$. Then
$$
 \overline{D^Q_\zeta(i)/(3\delta)}=S_i,\qquad
            v(D^Q_{\zeta^{-1}})\ge t+2.                    \tag{11}
$$
Indeed the linear terms at $w_0$ sum to $3\delta$ times the constant
coefficient of the differential for the first projection, and to
zero for the opposite projection. The quadratic terms have order at
least $2t+1/2$: modulo $\rho$ their coefficients in the sum are
zero, since $(T^a)'(w_0)\equiv1$ and the quadratic coefficients of
$T^a$ at $w_0$ reduce to $ac$, for $a=0,1,2$. The integral
coefficients of (5) evaluated near $w_0$ are in the unramified
integers with $\rho$ adjoined. Terms of index $k\ge3$ have order
at least $kt-v_3(k)\ge t+2$. The same bound holds upon composing
with $T^a$, by integrating its integral pullback differential.
This proves (11) even at $t=3/2$.


## 5. Retaining the ramification in the character algebra

We show that (1) is incompatible with a residue homomorphism
$\lambda:\mathbb T\to\overline{\mathbf F}_3$ satisfying
$$
                          \lambda(T_3)^2\ne1 .               \tag{12}
$$
The normalized eigenform $f_\lambda$ is the nonzero differential
given by the perfect pairing with $\lambda$, so that
$\lambda(S_i)=S_i(f_\lambda)$. Here $\lambda$ is extended linearly
over the residue coefficient field after a fixed embedding.

Work first in characteristic zero, modulo $Z^N-\zeta$. Equation (1)
at every root of this separable polynomial gives
$$
 \left(\sum_{i=0}^{N-1} Z^i D^P_{\zeta^{-1}}(i)\right)
 \left(\sum_{i=0}^{N-1} Z^{-i}D^Q_\zeta(i)\right)
 =
 \left(\sum_{i=0}^{N-1} Z^{-i}D^P_\zeta(i)\right)
 \left(\sum_{i=0}^{N-1} Z^i D^Q_{\zeta^{-1}}(i)\right).       \tag{13}
$$
There is no character averaging denominator in (13).

Let $K$ be a large unramified extension of $\mathbf Q_3$ with
$\rho$ adjoined, allowed to enlarge its unramified part. Then
$FK/K$ is totally ramified of degree three with group generated by
$\tau$ after choosing a place of $F$. Each $D^R_\theta(i)$ has
character $\theta$ under this group. This holds on a $\mathbf Z_3$
basis of the Hecke algebra because logarithms commute with Galois
and all weights are in $K$.

Choose a scalar $b$ by evaluating one $D^Q_\zeta(i)$ on an integral
rational test differential with nonzero special slope at that line.
Such a choice exists by §3. Then $v(b)=t+1$ by (11), and $b$ has
character $\zeta$.
The nontrivial eigenspaces of $FK/K$ have unit generators.
Indeed the projective line field over $k$ is $F$. Translate $x$ on
$E_0$ by $r=\sqrt[3]{2}$ and scale by a square root of $\rho r$.
This gives (2) at $w=-\rho$. The additional square root affects only
a quadratic twist and hence has no effect on projective lines. As
the chart at $-\rho$ has good reduction, projective $p$-lines are
unramified over the field with $r$ adjoined. Since the projective
inertia over $k$ has order three, after finite unramified enlargement
$FK=K(r)$. Its eigenspaces have generators $r,r^2$.
Consequently $t+1=v(b)$ is a half-integer. In particular the
following power of $\rho$ is well-defined.

Put $b'= \rho^{2t+3}/b$. Then $v(b')=1/2$ and its character is
$\zeta^{-1}$. Divide the first and second factors on the left by
$b'$ and $b$ respectively. The two normalized arrays are separately
defined over $\mathcal O_K$ by character cancellation. On the
right every product of coefficients, after division by
$\rho^{2t+3}$, is invariant and has valuation at least 1 by (10)
and (11). Therefore the left product vanishes **modulo 3** inside
the integral Hecke algebra with these coefficients. This uses the
monic relation $Z^N=\zeta$, whose constant term is a unit. The
two arrays reduce modulo the maximal ideal to the ones in (10),
(11), up to nonzero constant factors. These reductions can be
computed in a common extension without needing $\delta\in K$.

Now apply $\lambda$ on the Hecke factor, retaining
$\mathcal O_K/3$ on the scalar factor. With the residue field
extended to $\overline{\mathbf F}_3$, this gives the ring
$$
 \frac{\overline{\mathbf F}_3[\rho,Z,Z^{-1}]}
       {(\rho^2,\ Z^N-1-c'\rho)}
       \simeq
 \frac{\overline{\mathbf F}_3[Z,Z^{-1}]}{((Z^N-1)^2)},
              \qquad c'\ne0 ,                              \tag{15}
$$
since $\zeta=1+c'\rho\bmod3$. The element $\rho$ is still present
as a nilpotent. This is why testing only geometric characters in the
residue field would be insufficient.

Put $S(Z)=\sum_{i=0}^{N-1}S_i(f_\lambda) Z^i$, using one common
indexing of the special lines. This is nonzero by §3 and the repeat
under $\tau$. Modulo $Z^N-1$, the second normalized factor is a
unit times $S(Z)$: rotations give monomials and reversal gives
$S(Z^{-1})=-Z^{-h}S(Z)$ by (6). The first factor is likewise
a unit times $S(Z)$, since the additional multiplier is
$$
                     A+B\lambda(T_3) Z^{N/2},
$$
with $A\ne0$ and $B/A\in\{0,\pm1\}$. This is a unit by (12) as
$(Z^{N/2})^2=1$ in this last quotient.

Write $N=3^a M$, $3\nmid M$. Since $\deg S<N$, at some $M$th
root of unity its order of vanishing is $d<3^a$. Both normalized
factors have exactly this order at that root, even after lifting
from $Z^N-1$ to (15), since the difference of any two lifts has
order at least $3^a$. Their product has order $2d<2\cdot3^a$ and
cannot be zero in (15). This contradicts (13).

## 6. A uniform Hecke lemma by finitely many trace equations

**Lemma.** For every prime $p\ge17$ with $p\equiv2\bmod3$ there
is a residue homomorphism as in (12).

If not, $T_3^2-1$ is nilpotent in the finite-dimensional commutative
Hecke algebra modulo 3. So is its product with each $T_m$. The
Hecke multiplication formulas $T_3^2=T_9+3$ and
$T_9T_m\equiv T_{9m}\bmod3$ give, for the integer traces on the
weight-two cuspidal space,
$$
                         t(9m)-t(m)\equiv0\bmod3             \tag{16}
$$
for every $m$. This uses no residual multiplicity-one assertion.

We use the Eichler–Selberg formula in
[Knightly–Li, *Traces of Hecke Operators*, pp. 376–377](https://www.charlesli.org/math/papers/tracesexcerpt.pdf).
Write $H(D)$ for the sum over all classes of positive definite
integral binary quadratic forms of discriminant $-D$, including
imprimitive ones, weighted by $2/|\operatorname{Aut}_{\mathrm{SL}_2}|$.
If $p\nmid m$ and $4m<p^2$, the formula gives
$$
 12t(m)=p[\text{$m$ square}]-6\sum_{d\mid m}\min(d,m/d)
         -6\sum_{u^2<4m}H(4m-u^2)\left(\frac{u^2-4m}{p}\right).
                                                                  \tag{17}
$$
In fact at level $p$ the local elliptic multiplicity is
$1+(\frac{u^2-4m}{p})$ since the index dividing the conductor
cannot contain $p$ when $4m<p^2$. The hyperbolic sum has two cusp
terms and the weight-two correction is $\sigma_1(m)$. Subtract
the zero trace at level one to get (17).

For $17\le p\le8100$ take $m$ successively from $1,2,4,5,6$ and
use (17) only if $p\nmid m$ and $36m<p^2$. The numbers first
contradicting (16) are respectively $355,104,38,16,1$. For $p>8100$
use the 66 indices in [t3_trace.py](t3_trace.py), all at most 225.
In the difference of (17) at $9m,m$ the square term cancels.
For each fixed residue of $p$ modulo 24 the symbols for $-1,2,3$
are known. All remaining prime arguments $q$ of Legendre symbols
are at most $36\cdot225=8100$. Treat their signs as independent
unknowns shared across all the equations. At each step extend each
surviving assignment in all possible ways on the newly needed
arguments, and retain it if the difference of the right sides in
(17) is zero modulo 36. The following are the exact stopping data.

| $p\bmod24$ | Equations used | Sign variables | Largest list before filtering | Survivors |
|---:|---:|---:|---:|---:|
| 5 | 64 | 100 | 1064 | 0 |
| 11 | 45 | 71 | 172 | 0 |
| 17 | 43 | 69 | 396 | 0 |
| 23 | 66 | 102 | 492 | 0 |

The script computes $6H(D)$ by enumerating reduced forms
$-a<b\le a\le c$, keeping $b\ge0$ when $a=c$. The weights are 3
at $[a,0,a]$, 2 at $[a,a,a]$ and 6 elsewhere. All calculations are
integer operations. At every stage a prime satisfying (16) would
supply a surviving assignment by restriction. Thus the empty lists
exclude **every** prime above the cutoff. This proves the lemma,
and completes the contradiction in §5.

## 7. Application to the signed equation

For $a=X^2,b=Y,c=Z^{m/p}$ in FNS, the row with comparison $27\mathrm a$
requires $3\nmid Z$ and row 3 or 5 of their Table 2. Row 3 requires
$a\equiv\pm3\bmod9$, impossible for a square. Row 5 gives $3\mid Y$.
The Frey invariant is $1728Y^3/Z^m$, so it satisfies (A). The
comparison with $E_0$ is projective, since $27\mathrm a$ has a
member related to $E_0$ by twisting and a rational 3-isogeny.
FNS Lemma 6.1 forces inertness. The handoff's signed small-prime
and symplectic sieve forces this comparison when $p\ge41$ and
$p\equiv17\bmod24$. The argument is unchanged when $p$ is one
of several prime divisors of $m$. It does not rely on the additional
divisibility of a Frey point in the handoff.

