# A logarithmic saving in deterministic integer factorization

Joseph M. Shunia  
Independent researcher, Ann Arbor, Michigan, United States.  
[jshunia@gmail.com](mailto:jshunia@gmail.com)  
December 16, 2026

## Abstract

The complete prime factorization of a positive integer $N$ can be
computed deterministically in
$\exp(O((\log N)^{2/3}(\log\log N)^{1/6}))$ bit operations. This saves a
factor of $(\log\log N)^{1/6}$ in the exponent of the deterministic two-thirds
bound from the Cogentic order extractor. To select its polynomial
coefficients, we count exactly the assignments for which several
affine values are squarefree products of prescribed small primes.
In an interpolation of the counting network, terms shared by two
groups of vertices can be indexed by a short binary word. A second
contraction sums over those words with only a linear number of wires.


**2020 Mathematics Subject Classification:** 11Y05 (primary), 11N25, 68Q25 (secondary).


**Keywords:** integer factorization, number field sieve, smooth numbers, exact counting.

## 1. Introduction

We study the worst-case bit complexity of computing the complete prime
factorization of a positive integer $N$ deterministically. Cogentic's
two-field construction finds a proper divisor of every composite $N$
in $\exp(O((\log N)^{3/4}))$ bit operations [1, Theorem 1.1].
With a different choice of parameters, gldanoob [2, 3]
obtains complete factorization in
$\exp(O((\log N)^{2/3}(\log\log N)^{1/3}))$ bit operations. The dominant
cost in this bound is finding a pair of sieve polynomials that yield
enough smooth relations. We accelerate that search by counting the
coefficient choices that satisfy simultaneous smoothness conditions.

**Theorem 1.1.** There is a uniform deterministic multitape Turing machine that
returns the primes and multiplicities in any positive integer $N$.
Its worst-case bit complexity as $N\to\infty$ is

$$
\exp\!\left(O\!\left((\log N)^{2/3}(\log\log N)^{1/6}\right)\right).\tag{1.1}
$$

The arithmetic input is a nonnegative score on the four coefficients
that specify the two sieve polynomials. Its mean over a finite box
of coefficients tends to zero, and a score below one guarantees a
verified multiple of the order of a chosen base modulo $N$. These
properties use the two-field extraction and moment estimates in the
cited works, including the Dirichlet critical-line theorem of
Alpöge [4]. We choose the coefficients one bit at a time
by conditional averaging. Evaluating each average requires exact
counts of the completions for which several affine values are
squarefree products of allowed primes.

Rudich and Rousseau [5] and Shunia [6] used
multiplication networks to count possible divisors. Here the counts
concern sieve coefficients and affine values of bit length
$O(W)$, where $W\asymp(\log N)^{2/3}(\log\log N)^{1/3}$.
We partition each increasing prime-factor list into $m$ blocks,
verify the blocks locally, and combine their products in a
multiplication tree. The resulting network has $O(W\log m)$
arithmetic wires and $O(W)$ wires connecting it to the block checks.

We adapt the Cauchy interpolation of OpenAI [7, Appendix D]
to partition the arithmetic network into $m$ groups. Each term of
the resulting expansion prescribes powers of variables exchanged
between pairs of groups. For each pair we fix the total weight
and represent the choice of powers by its rank among tuples of that
weight. The rank words use $O(W)$ bits in all, with
$O(W/\sqrt m)$ bits incident to each group. These bounds make it
possible to sum the terms in a second network using the
degree-sensitive contraction of Liu, Zhang, and Ren [8, Lemma 5.2].

## 2. The exact counting problem

For an integer $Y\ge4$, a product condition on a signed integer
requires its absolute value to be positive, squarefree, and supported
on an allowed set of primes in $(\sqrt Y,Y]$. The empty product is
allowed. Each condition can have its own band and allowed set.

**Theorem 2.1.** Fix the dimension of an integer box and the number of tests.
The tests may constrain selected binary digits of the box coordinates
and impose a fixed Boolean combination of sign, interval, congruence,
and product conditions on integer affine forms. Suppose the box
coordinates, coefficients, moduli, and affine values have $O(W)$ bits,
and for each product condition
$h=\lceil\log_2 Y\rceil\le W^{9/10}$. Suppose membership of a prime in its
allowed set is decidable from the given data in
$2^{O(h)}\operatorname{poly}(W)$ bit operations. Then the number of
assignments passing the tests can be computed deterministically in

$$
2^{O(W/(\log(W+2))^{1/6})}\tag{2.1}
$$

bit operations. The constants may depend on the fixed dimension and
number of tests and on the constants in the size and membership bounds.

Translate each box coordinate to an unsigned word and impose its
range by comparison. By expanding complements as $1-I$, where $I$
is the indicator of an elementary condition, it suffices to count
conjunctions. The number of such counts depends only on the number of
tests. Enlarge $W$ by a constant so that the absolute values in the
product tests are less than $2^W$. Throughout the counting proof
$\log_2$ is used for binary logarithms and $\ln$ for natural logarithms.

Put

$$
\lambda=\lceil\log_2 W\rceil,\qquad
 r=\lfloor\lambda^{1/3}\rfloor,\qquad m=2^r,\qquad
 u=\left\lfloor\frac{\lambda}{100r}\right\rfloor,\qquad
 a=2u,\qquad Q=2^a .\tag{2.2}
$$

We work with $W$ sufficiently large for these parameters to be
positive and use direct counting for bounded $W$. In particular
$m,Q=W^{o(1)}$ and $r^2=O(u)$.

### 2.1. A network with a unique extension

A tested value has at most $\lceil 2W/(h-1)\rceil$ prime factors,
since each prime in its band has logarithm exceeding
$(\log_2 Y)/2>(h-1)/2$. Enumerate the possible number of factors for each
condition. For a fixed number of factors, divide the increasing list
into $m$ successive blocks whose lengths differ by at most one, with
the longer blocks first. The prescribed number of primes in a block
is $O(1+W/(mh))$. A block product therefore has $O(W/m+h)=O(W/m)$ bits,
using $mh=o(W)$.

A block predicate receives the product and its least and greatest
prime. For instance, $1001=7\cdot11\cdot13$ with two blocks gives
the triples $(77,7,11)$ and $(13,13,13)$. For an empty block
require the triple $(1,0,0)$. For a nonempty block divide the
claimed product by primes through $Y$.
Check the number of prime factors, their eligibility, their
multiplicities, the endpoints, and that the remaining cofactor is
$1$. An entry costs $2^{O(h)}\operatorname{poly}(W)$ time, including
membership tests. Compare the greatest prime of each nonempty block
with the least prime of the next one. Check that the product of all
block products equals the absolute value of the corresponding affine
form. A passing box assignment determines all triples uniquely by
unique factorization, and exactly one of the enumerated factor counts
can accept it.

A Boolean tensor network is a bipartite multigraph with a bit on
each edge and a function of the incident bits at each vertex. Its
contraction sums, over all edge assignments, the product of the
vertex entries. We use the parsimonious multiplication network of
Akshima et al. [9, Theorem 3]. For two $d$-bit integers
it has $O(d)$ wires and maximum degree $O(d^{3/4})$. Its local
predicates take polynomial time, and the internal assignment for a
valid product is unique. Use it for a balanced multiplication tree.
At level $j$ the product sizes total $O(W)$, so the tree has
$O(Wr)$ wires. Affine evaluations and signed comparisons use a fixed
number of such multiplications and ordinary binary adders.
A congruence with positive modulus uses the unique quotient and
residue in the Euclidean division of a nonnegative translate by a
known multiple of the modulus. Bit pins, fan-out, and subdivision
use unary predicates and equality predicates. A free word is
introduced only once, including for a coordinate absent from the
tests.

Remove the block predicates temporarily and call the remaining
network the arithmetic part. Each of its open wires is attached to
a separate subdivision vertex with an internal wire. There are
$O(W)$ open wires and, after adding forced-zero edges if necessary,
$M$ internal wires with

$$
W\le M=O(Wr),\qquad
 \Delta\le \lceil W^{4/5}\rceil\tag{2.3}
$$

for the internal maximum degree. All networks have polynomially many
vertices. The open-wire assignments $\eta$ are kept fixed in any
contraction of the arithmetic part. If that contraction is $Z(\eta)$
and the product of the block predicates is $T(\eta)$, the count for
the chosen block lengths is

$$
\sum_\eta T(\eta) Z(\eta).\tag{2.4}
$$

Multiplicity one in the construction shows that the count is bounded
by the number of box assignments. A precision of $P=O(W)$ bits, chosen
so that $2^P$ exceeds that number, therefore suffices.

## 3. Interpolation with the block wires fixed

We give the single interpolation step at the parameters
(2.2). In the first part of the construction
the arithmetic vertices are labelled by strings in $[m]^a$.
There are $J=m^{2a}$ ordered pairs of labels. Let $X_\gamma$ be the
number of internal edges of label pair $\gamma$, ordered by the
bipartition. Random independent labels give

$$
\mathbb E\sum_\gamma (X_\gamma-M/J)^2\le 2M\Delta .
$$

In the sum of covariances, disjoint edges give zero.
For an ordered pair of edges sharing an endpoint, the sum of
covariances over $\gamma$ is bounded by the probability that their
label pairs agree, hence by one. There are at most $2M\Delta$ such
ordered pairs, including repeated edges. Fix labels by conditional
expectation. Trying the $m^a$ possibilities at a vertex and
computing the conditional pair counts takes polynomial time.
Since $J^2\le 2^{.08\lambda}$, we have
$J^2\Delta=o(M)$ and $QJ=o(M)$. Pad each ordered pair class to the
same length, the maximum class size rounded up to a multiple of $Q$.
The padded length is at most $3M/J$. In each coordinate and for
each symbol, there are at most $3M/m$ padded slots on each side.

Collect the padded edges into packets of $Q$ slots. For a fixed
unordered label pair at each coordinate, suppose the labels differ
in $j$ coordinates. A packet from this class contains $Q/2^j$ slots
of each of the $2^j$ orientations. There are equally many slots of
each orientation in the class, so all slots can be used. Number
the slots $0,\ldots,Q-1$ so that bit $i$ fixes the orientation at
coordinate $i$ whenever the labels differ there. There are at most
$3M/Q$ packets. A padded slot marks an absent edge.

### 3.1. The kernel and its required precision

Let $R=\mathbb Z_{(2)}[z]/(f(z))$, where $f$ is monic and irreducible
modulo $2$ of degree $5\lambda$. Here $\mathbb Z_{(2)}$ is the ring of
rationals of odd denominator. The residue field has $2^{5\lambda}$
elements. The polynomial $f$ can be constructed in polynomial time
in $W$ by enumeration and finite-field irreducibility testing.
Put $S=\{-Q,\ldots,Q-1\}$ and define

$$
C(X)=\prod_{s\in S}(X-s),\qquad
 K_{xy}(X)=\frac{C(X)}{C'(0)(X-y+x)}
 \quad (0\le x,y<Q).
$$

The quotient by the linear factor is a polynomial, and
$K_{xy}(0)$ is $1$ for $x=y$ and $0$ otherwise. Split each real
edge into a row bit $v_x$ and a column bit $b_y$. Within a packet,
a real row $x$ contributes the factor

$$
1-v_x+(2v_x-1)\sum_{y\ {\rm real}} K_{xy}(X)b_y.\tag{3.1}
$$

Sum the product of these factors and the original vertex entries
over the split bits and all open-wire assignments, including
$T(\eta)$. This gives a polynomial $F(X)$ of degree at most
$M(2Q-1)$ over $R[1/2]$. At zero each row factor enforces equality,
so $F(0)$ is (2.4).

Take a node $t\in S\setminus\{0\}$ with $i=\nu_2(t)<u$, and put

$$
D_t=Q/2^i,\qquad H_0=\lceil 3M/u\rceil,\qquad
 n_t=H_0(u-i),\qquad
 P_t=P+8H_0D_t+8M(a+1).\tag{3.2}
$$

At other nodes give multiplicity zero. The polynomial
$F(t+2^{a+1}Z)$ has coefficients in $R$. Indeed the valuations of
the nonzero differences $t-s$ for $s\in S$ are the same multiset
as those of the nonzero elements of $S$, since $S$ represents all
residues modulo $2^{a+1}$. If $y-x=t$, cancellation in $K_{xy}$
leaves a polynomial integral in the local coordinate $Z$. For the
other entries the numerator gains $a+1$ powers of two from the
factor $X-t$, while the denominator factor $X-y+x$ has valuation
at most $a$. After cancellation of this factor against $C$ this
also proves coefficientwise integrality.

Here is the precision estimate for tapered Hermite interpolation
in [7, Lemma D.5]. Set
$E_t(X)=\prod_{s\ne t}((X-s)/(t-s))^{n_s}$, with the product over
nodes of positive multiplicity. The sum of the multiplicities at
odd nodes alone is $QH_0u\ge3MQ$. The polynomial

$$
\sum_t E_t(X)
 \left[\frac{F(t+2^{a+1}Z)}{E_t(t+2^{a+1}Z)}\right]_{<n_t}
 \bigg|_{Z=(X-t)/2^{a+1}}
$$

has degree less than the total multiplicity and the prescribed jets
at every node, so it equals $F(X)$. The series denominator inside the
brackets has constant term $1$ and integral coefficients, hence its
truncated inverse is integral. If $j\ge1$, exactly $D_t/2^j$ nodes
have valuation $i+j$, for $j\le a-i$. The same number satisfy
$\nu_2(t-s)=i+j$, in which case $\nu_2(s)=i$. Nodes of valuation
less than $i$ contribute zero to $\nu_2(E_t(0))$. Consequently, with
$n_j^*=H_0\max(0,u-j)$,

$$
\nu_2(E_t(0))=
 D_t\sum_{j=1}^{a-i}\frac{n_{i+j}^*-n_i^*}{2^j}
 \ \ge\ -6H_0D_t .
$$

Evaluating the truncated series at $-t/2^{a+1}$ loses at most
$4M(a+1)$ further powers of two since $n_t\le4M$. Thus evaluations
modulo $2^{P_t}$ determine $F(0)$ modulo $2^P$. All the reconstruction
operations are linear in the values of $F$. The rational multipliers
have polynomial bit length, so one can sum with a common denominator
and cancel powers of two before reducing.

To obtain the local polynomial modulo $2^{P_t}$, use
$M(2Q-1)+1$ values $Z=\zeta$ with distinct residues in $R/2R$.
Lagrange interpolation at these lifts uses unit denominators.
The number of evaluations and all working precisions are polynomial
in $W$. Moreover, for active nodes $D_t\ge 2^u$ and

$$
P_t=O(MD_t/u).\tag{3.3}
$$

### 3.2. Variables for interactions between groups

Fix a lift $X=t+2^{a+1}\zeta$. Group vertices by their symbol at
coordinate $i=\nu_2(t)$. A packet whose two symbols agree lies within
one group. In any other packet there are two groups, and a
row and a column in different groups have the same slot bit $i$.
Write each column slot as $y=y_0+2^{i+1}j$ with
$0\le y_0<2^{i+1}$. Call the columns of a given $y_0$ in one
packet a tile. In a crossing entry
$\nu_2(X-y_0+x)\le i$, because the two remainders have the same
bit $i$, while $t$ has valuation $i$. Therefore

$$
\frac{1}{X-y+x}
 =\sum_{k\ge0}\frac{(2^{i+1}j)^k}{(X-y_0+x)^{k+1}}
$$

is a convergent geometric series in the $2$-adic completion.
In $K_{xy}(X)$, its coefficient of $j^k$ has valuation at least
$k+1$ by the factor of valuation at least $a+1$ in $C(X)/C'(0)$.
The identity can be evaluated directly modulo $2^{P_t}$ with the
known powers of two canceled first.

For every tile and every $1\le h'<P_t$, introduce a formal variable
of weight $h'$ standing for $\sum_j j^{h'-1}b_{y_0+2^{i+1}j}$, summing
only over real columns and using $j^0=1$. In the crossing part of
(3.1) its coefficient is divisible by $2^{h'}$.
The sending group supplies the value of the sum, and the receiving
group uses the formal variable in its row factors. Terms of total
weight at least $P_t$ vanish modulo $2^{P_t}$. All variables are
specific to a tile and an ordered direction of a group pair.

Write $b_e$ for the number of tiles associated with the unordered
pair $e$ of distinct groups, counting both orientations. Empty
tiles may be included with value zero. Each such packet has
$2^{i+1}=2Q/D_t$ tiles, so

$$
\sum_e b_e\le \frac{6M}{D_t},\qquad
 \sum_{e\ni g} b_e\le\frac{12M}{mD_t}\quad\text{for each group }g .\tag{3.4}
$$

For the second bound, every packet using $g$ in a pair of distinct
groups has $Q/2$ padded row slots of symbol $g$. There are at most
$3M/m$ such row slots in all. This bounds the incident tile count
even when many slots were added in the padding step.

## 4. Counting the interpolation terms together

At a lift, enumerate only the vectors $(w_e)_e$ of nonnegative total
weights per pair with $\sum_e w_e<P_t$. Discard $w_e>0$ when $b_e=0$.
There are $2^{O(m^2\log W)}$ vectors. Fix one of them. The individual
powers on a pair must then form a tuple of nonnegative integers
$\alpha_{j,h'}$ with $\sum_{j,h'}h'\alpha_{j,h'}=w_e$.

**Lemma 4.1.** With $b$ variables available at each positive weight up to any
specified cutoff, the number $A(b,w)$ of exponent tuples of total
weight $w$ satisfies $\log_2 A(b,w)<5\sqrt{bw}$ when $bw>0$ and
$A(b,w)>0$. For $w=0$ there is just the zero tuple. The tuples can
be indexed and decoded in time polynomial in $b$, the cutoff,
and $w$.

*Proof.* For $\theta>0$, bound the coefficient of weight $w$ by evaluating
the generating series at $e^{-\theta}$. Extending the product to
all positive weights gives

$$
\ln A(b,w)
 \le \theta w+b\sum_{k\ge1}\frac{1}{k(e^{\theta k}-1)}
 \le \theta w+\frac{2b}{\theta}.
$$

The first inequality expands the logarithms of the geometric
factors. The second uses $e^{\theta k}-1\ge\theta k$ and
$\sum_{k\ge1} k^{-2}<2$. Take $\theta=\sqrt{2b/w}$ and divide
by $\ln 2$. For decoding, order the variables and tabulate
$A_j(s)$, the number of tuples of weight $s$ on the suffix
starting at variable $j$. If its weight is $h'$, then
$A_j(s)=A_{j+1}(s)+A_j(s-h')$, with negative targets counted as zero
and the empty suffix counted only for $s=0$. The two terms give
the sizes of the first two branches, using zero or a positive
power of the variable. This recurrence gives rank and unrank
algorithms. All counts have polynomial bit length in the tabulated
parameters. $\square$

Give pair $e$ a word of length $l_e=5\lceil\sqrt{b_e w_e}\rceil$.
A word represents a rank in the list of Lemma 4.1.
Words outside the list are rejected. In a small
example, two tiles and weight two offer three choices of
multiplicities among the weight-one variables and two choices of a
single weight-two variable. The five choices fit in three bits.

For any subset $I$ of pairs, the rounded lengths satisfy

$$
\left(\sum_{e\in I}l_e\right)^2
 \le 100\left(\sum_{e\in I}b_e\right)\left(\sum_{e\in I}w_e\right)
$$

by Cauchy–Schwarz. Apply this with all pairs and with the pairs
incident to one group, using the entire precision budget in both
cases. Equations (3.3) and (3.4)
give

$$
\sum_e l_e=O(M/\sqrt u)=O(W),\qquad
 \sum_{e\ni g}l_e=O(M/\sqrt{mu})=O(W/\sqrt m).\tag{4.1}
$$

The factors $D_t$ have canceled. The incident bound holds even
when almost all the weight lies on one group.

### 4.1. A second contraction

For the fixed weight vector, make one vertex for each group.
Its incident bits consist of the original open wires and the rank
words for its pairs. Decode each word and extract the indicated
coefficient in the product of the group's row factors in each
packet. Multiply by the corresponding powers of the tile sums
sent from this group. Include the original vertex entries and
sum over its row and column bits. This defines an entry modulo
$2^{P_t}$ for every setting of the incident bits.

For clarity, a packet coefficient can be obtained by selecting one
summand in each row factor, summing the products with exactly the
specified incoming powers. There are at most $Q$ rows and
polynomially many summands per row. Packet coefficients multiply,
since the crossing variables for distinct packets are disjoint.
The group has at most $6M/m$ original row and column bits. Direct
summation therefore computes an entry in
$2^{O(M/m+Q\log W)}\operatorname{poly}(W)$ bit operations, with
polynomial workspace, by enumerating assignments and summands
successively.

For each pair add an equality vertex between the two copies of
its word. The original open wires attach to the block predicates.
This is a bipartite Boolean tensor network with the group vertices
on one side and the equality and block vertices on the other.
A matching valid word contributes its tuple once. In particular,
the contraction accounts for the coefficient terms that can contain
both directions of a pair at once. Summing over the weight vectors
recovers the lifted value $F(t+2^{a+1}\zeta)$ modulo $2^{P_t}$.

There are $v=O(m^2)$ vertices and $O(W)$ wires, by
(4.1). The maximum degree is $O(W/\sqrt m)$.
Indeed an equality vertex uses twice its word length, each block
has $O(W/m)$ wires, and a group has at most $6M/m$ old open wires
besides its words. The latter assertion uses the separate
subdivision vertex at every open wire.

To use the scalar contraction bound at working precision $O(W)$,
write each entry in the power basis of $R/2^{P_t}R$ and take its
canonical integer coordinates. Split each coordinate into digits
of $s=\lfloor W/(v+1)\rfloor$ bits. By multilinearity we may
choose just one coordinate and one digit position at each vertex.
For a fixed choice the ordinary integer contraction, with $E$
wires, is smaller than $2^{E+vs+1}$ and so can be computed
exactly modulo a power of two of exponent $O(W)$. Multiply it by
the corresponding power of the basis element and of $2^s$ and sum
in $R/2^{P_t}R$. The number of choices is $2^{O(m^2\log W)}$.
Only digit positions are enumerated, since each entry evaluator
returns the digit at the requested position.

For an $O(W)$-wire bipartite network of maximum degree $\Delta'$,
Liu, Zhang, and Ren's scalar contraction lemma [8, Lemma 5.2]
uses

$$
\rho=\max\!\left(1,\left\lfloor
 \log_2\frac{W}{\max(\Delta',\lceil W^{9/10}\rceil)}
 \right\rfloor\right)
$$

and costs $2^{O(W/\sqrt\rho)}$ times the entry-evaluation cost
and polynomial factors. Here $\rho\ge r/2-O(1)$. Their recursion
queries its original entries at the leaves, so an allowed-prime
predicate with larger workspace can be called as given, charging
its bit time at the query. The scalar computation keeps its own
space bound apart from that workspace.

*Proof of Theorem 2.1.* The preceding construction evaluates the exact count for fixed
block lengths. Its work includes the weight and digit choices,
evaluation of entries, and polynomially many interpolation
evaluations. The logarithm of the bit cost is bounded by

$$
O\!\left(\frac{W}{\sqrt r}
       +m^2\log W+\frac{M}{m}+Q\log W+h\right),
$$

where $h$ is the largest band parameter. The four terms following
$W/\sqrt r$ are $o(W/\sqrt r)$ by
(2.2) and $h\le W^{9/10}$. The finite
number of Boolean combinations and polynomially many block-length
cases preserve this bound. Since $\sqrt r\asymp(\log W)^{1/6}$,
we obtain (2.1). $\square$

## 5. Selecting the sieve polynomials

We now use natural logarithms. For the current large modulus $n$, set

$$
L=\log n,\qquad z=\log L,\qquad
 D=(L/z)^{1/3},\qquad H=Dz,\qquad V=DH .\tag{5.1}
$$

The analytic input is the two-field moment bound on the schedule
of [2], using the uniform squarefree smooth-window
estimate of [10] and the Dirichlet theorem [4].
The algebraic input is the verified exponent extractor
of [1, Lemmas 7.3–7.5].

### 5.1. The finite search and its score

Use the fixed schedule

$$
\begin{aligned}
 d&\sim D, &\log Y&\sim1000H, &\log A&\sim10000H,\\
 \log K_1&\sim100H, &\log(1/w)&\sim3H, &\log U&\sim100000V ,
 \end{aligned}\tag{5.2}
$$

where $Y$ is the prime cutoff, $A$ bounds the marks, $K_1$ controls
the root brackets, $w$ sets the grid intervals, and $U$ sets the
coefficient widths. In the
integer rounding of [2], the integer widths can be
powers of two and the parameters can be computed to the required
accuracy in $\operatorname{poly}(L)$ time. Let $m_0=\lceil n^{1/d}\rceil$.
On this branch $n$ is odd, composite, and has at least two distinct
prime divisors. First try all primes through $Y$ and the gcds
$\gcd(n,m_0-a)$ for $1\le a\le A$. In the large-input range
$A<m_0<n$. If we reach the search, all these gcds are $1$.
This also makes the leading coefficient in the sieve construction
coprime to $n$, since its prime divisors are at most $d<Y$.

For a prime $\ell\in(Y/2,Y]$, let $P_0$ be the product of primes at
most $d$. Cogentic's preconditioning constructs two polynomials
$f_i^{(0)}$ for which $f_i^{(0)}(m_0)=k_i n$,
$1\le k_i<2c_d$, with common leading coefficient $c_d$ and
$\gcd(k_1 k_2,P_0\ell)=1$ [1, Lemma 8.1 and §8.2].
The leading coefficient is $(P_0/2)3^j$ with $j$ chosen so that
$c_d A^d$ is within a factor of three above
$6K_1 Y P_0 m_0 L_0^2 UA$, where $L_0=O(L)$ is the auxiliary
integer size bound in the extractor. The polynomial pair at
a choice of four coordinates is

$$
f_i(X)=f_i^{(0)}(X)+P_0\ell(X-m_0)(s_{i0}+Xs_{i1}),
 \qquad i=1,2 .\tag{5.3}
$$

For $1\le j\le d$, set $\xi_{ij}=(2j-2+i)/(4d)$.
Use the integers in the scaled interval $A[3/4,3/4+w]$ and in
$A[\xi_{ij}+w,\xi_{ij}+2w]$ for $i=1,2$ and $1\le j\le d$.
Keep a mark $a$ when $\gcd(a-m_0,k_1 k_2)=1$.
A mark supplies a candidate relation
when each $|f_i(a)|$ is a squarefree product of primes in
$(\sqrt Y,Y]$ that do not divide $k_1 k_2$. For each fixed mark
the value before taking absolute value is affine in the two
corresponding coordinates. The degree and leading coefficient
bound give $\log(c_d A^d)=O(V)$. Together with $\log m_0=O(V)$ and
$\log U=O(V)$, this gives $O(V)$ bits for the coefficients and
values of the affine tests.

Use the score $P_\ell$ of [3], which packages the weighted
relation count, the root masses, and the centered Gram bounds
used in the two-field peeling proof. The analytic input on
(5.2) is that $P_\ell\ge0$ and its expectation
under the four independent discrete Gaussians is $o(1)$ uniformly
in $n$ and in the indicated prime $\ell$. The uniform estimates
apply to every target prime in the dyadic band on the surviving
branch [2]. The threshold conclusion of the
score is that $P_\ell<1$ implies the hypotheses of the deterministic
Gram and root tests. Consequently the extractor TryPair,
given the two polynomials, the grid, and the allowed primes,
returns an even $E_\ell>0$ with $\ell^{E_\ell}\equiv1\pmod n$.
Its bit cost is $\exp(O(H))$. In the notation of
[1, Lemma 7.5] there are at most $1+2dY$ rows and the
exponent bit length is at most $1+64d^3(1+2dY)L_0$.

Let $S_0=UA$ and $S_1=U$ be the Gaussian scales. Take a half-open
interval of $S_j$ successive integers centered at $L_0^2 S_j$,
for each of the two coordinates of type $j$. For sufficiently
large $n$ these intervals lie within the admissible coefficient
boxes. The uniform mass of a point of each interval is at most
a fixed constant times its Gaussian mass. This follows from
the $O(S_j)$ bound for the discrete Gaussian normalizer and
the bounded distance from the center in units of $S_j$.
Nonnegativity gives uniform mean $o(1)$ on this product of
intervals. The four translated intervals have a combined
encoding by $K=4\log_2 U+2\log_2 A=O(V)$ free bits.

### 5.2. Expansion into counting tests

The score has a finite expansion

$$
P_\ell(s)=\sum_{j\in\mathcal J} c_j I_j(s),
 \qquad |\mathcal J|=\exp(O(H)),\tag{5.4}
$$

where $I_j$ is the indicator of a fixed Boolean combination of
the tests in Theorem 2.1. To see the required arities,
let $I_i(a)$ indicate the squarefree product test in field $i$
at mark $a$. A centered Gram entry for a fixed pair of root rows
has the form $\sum_a q(a) I_1(a) I_2(a)$ when those rows are present.
Here $q(a)$ is a coefficient fixed by the grid and the row labels.
Squaring gives the product of indicators at up to two marks
in each field. Presence of a row at a residue $b\bmod p$ adds the
congruence $f_i(b)\equiv0\pmod p$. A derivative congruence detects
a multiple root, and a product of two root indicators detects a
shared root. The weighted relation count and the squares of root
mass deviations expand into tests of the same type with fewer
marks [3, Fixing the two fields]. There are at most
$A$ possible marks, and the universal lists of residue rows from
which one expands have size $O(Y^2+d)$. The score uses sums and
products with a fixed number of such indices. This yields the
stated bound on $|\mathcal J|$.
The input size for the count is $W=\Theta(V)$ and the largest
$h=\lceil\log_2Y\rceil=O(H)$ satisfies $h\le W^{9/10}$ for large $n$.
Prime-set membership in an individual test uses integer divisibility.

The numerical scheme of [3, Computing the real coefficients
without a smoothness oracle] gives dyadic approximations
to the $c_j$ to absolute error $e^{-L^2}$ with polynomial bit
length. Its finite prime products, saddle computations, and
integration panels cost $\exp(O(H))$, apart from factoring
$|a-m_0|$ in the normalizer

$$
\frac{q_0}{\varphi(q_0)},\qquad q_0=P_0\ell |a-m_0|.
$$

The scheme uses trial division for this step. Use instead
Cogentic's $\exp(O((\log x)^{3/4}))$ divisor finder
on the $O(V)$-bit integer $x=|a-m_0|$, and recurse on proper
divisors. Deterministic primality testing terminates the recursion
at primes [11]. Since the number of marks and target bases
is $\exp(O(H))$, the total cost for these normalizers is
$\exp(O(H+V^{3/4}))$. This step uses only the earlier algorithm.

### 5.3. Conditional averages and a splitting base

For a prefix $\pi$ of the $K$-bit word, pass its prescribed bits
and the tests for $I_j$ to the count in Theorem 2.1.
It returns the number $C_j(\pi)$ of passing completions. For dyadic
approximations $\widetilde c_j$ form the exact dyadic average

$$
S(\pi)=2^{|\pi|-K}\sum_{j\in\mathcal J}\widetilde c_j C_j(\pi).\tag{5.5}
$$

Since each normalized count is between zero and one, the
difference from the true conditional mean is at most
$|\mathcal J|e^{-L^2}=o(1)$, uniformly in $\pi$. The exact dyadic
averages satisfy $2S(\pi)=S(\pi0)+S(\pi1)$. Choose the child
with the smaller value, breaking ties by choosing zero. The
resulting singleton has approximate score no larger than the
initial average. Its true score is therefore $o(1)$.
This uses $2K|\mathcal J|$ counts per base and one call to
TryPair. Verify its output by modular powering.

Some prime base in the band splits $n$. To prove this, take distinct
prime divisors $p,q\mid n$ ordered so that
$\nu_2(p-1)\ge\nu_2(q-1)$. If the inequality is strict, use the
quadratic character $(\cdot/p)$. If it is an equality, use
$(\cdot/p)(\cdot/q)$. In either case the character is nonprincipal
with conductor at most $n$. The explicit formula and the
Dirichlet critical-line theorem [4] give
$\sum_{j\le x}\Lambda(j)\chi(j)=O(\sqrt x\,\log^2(nx))$, where
$\Lambda$ is the von Mangoldt function. Removing prime powers and
partial summation bound the difference of the two sign counts in
the band by $O(\sqrt Y\,\operatorname{polylog}(nY))=o(Y/\log Y)$.
There is thus a prime $\ell$ of negative sign. Cyclicity shows that
a nonsquare in a prime field has order with the full $2$-part of the group
order, while a square has smaller $2$-part. In the first case
the order at $p$ has strictly larger $2$-part than the order at $q$,
and in the second case exactly one of the two local orders has the
full $2$-part.

The algorithm tries the dyadic prime band without knowing $p$ or $q$.
Write the verified $E_\ell=2^j E_0$ with $E_0$ odd, and test
$\gcd(\ell^{2^k E_0}-1,n)$ for $0\le k\le j$ by repeated squaring.
For the separating base there is an index at which exactly one
of the residues modulo $p$ and $q$ is $1$, so the gcd is proper
even when $n$ has repeated prime factors.

For $n=221$, we have $2^{24}\equiv1\pmod{221}$. Squaring $2^3$
twice gives $118\bmod221$, with $\gcd(117,221)=13$ and $221/13=17$.

*Proof of Theorem 1.1.* At a recursive node, handle $1$ and primes directly.
Detect a proper perfect power by exact integer root tests,
factor its base recursively, and multiply the resulting
multiplicities by the exponent. For every other composite, try
the small-prime and grid gcd tests and then the coefficient
selection and splitting procedure just given. On finding a
verified proper divisor recur on it and the quotient.

In the large-input range the analytic inputs ensure success on
the dyadic sweep. To cover the finite initial range uniformly,
interleave the proper-divisor search with ordinary trial division
at that node, one bit operation of each in turn. Bounded sizes
have bounded cost and the interleaving changes the time bound
by a constant factor. All accepted divisors are checked.

Including every base, the work per node is

$$
\exp\!\left(O\!\left(H+V^{3/4}
               +\frac{V}{(\log V)^{1/6}}\right)\right).
$$

Both $H$ and $V^{3/4}$ are $o(V/(\log V)^{1/6})$. Since
$V=L^{2/3}(\log L)^{1/3}$, the last term gives the exponent in
(1.1). The recursion has $O(\log N)$ nodes for $N\ge2$.
Indeed, the number
of prime factors counted with multiplicity is additive at binary
splits, and decreases by at least one at each unary power step.
It is at most $\log_2 N$ at the root. The preliminary primality and root
tests preserve the bit bound. $\square$

## AI Assistance Disclosure

Large language models assisted in developing the counting argument
and in preparing this manuscript.

## References

[1] Cogentic (Google Research),
*Unconditional deterministic subexponential integer factoring
and quadratic nonresidue construction*,
preprint, November 2026.
[Versioned PDF](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/deterministic_factoring_l34/paper.pdf).

[2] gldanoob,
*Deterministic factoring at the two-thirds scale from the Cogentic extractor*,
research note, 2026.
[Versioned text](https://github.com/gldanoob/int-fac/blob/2b406e74ae68e4df1e401a34724b6bb50148b336/research/cogentic-deterministic-two-thirds.md).

[3] gldanoob,
*A deterministic conditional score for Cogentic's two polynomial fields*,
research note, 2026.
[Versioned text](https://github.com/gldanoob/int-fac/blob/2b406e74ae68e4df1e401a34724b6bb50148b336/research/cogentic-conditional-score.md).

[4] L. Alpöge,
*Announcement and Lean proof of the Riemann hypothesis for Dirichlet
$L$-functions*, 20 November 2026.
[Announcement](https://alpo.ge/remark.pdf)
and [kernel verification record](https://math.mit.edu/ drew/grh/).

[5] I. Rudich and L.-M. Rousseau,
*Deterministic factoring in time $N^{o(1)}$*,
Hexagon preprint, 2026.
[2610.00600v1](https://hexagonmath.org/2610.00600v1).

[6] J. M. Shunia,
*An improved subexponential bound for deterministic integer factorization*,
Hexagon preprint, 2026.
[2610.00711v1](https://hexagonmath.org/2610.00711v1).

[7] OpenAI,
*The exponential time hypothesis is false*,
preprint, 17 October 2026, revised 25 October 2026.
[Versioned PDF](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf).

[8] S. Liu, B. Zhang, and K. Ren,
*A deterministic subexponential-time algorithm for the discrete logarithm problem*,
Cryptology ePrint Archive, Report 2026/3020, 2026.
[Report](https://opencryptology.org/2026/3020).

[9] Akshima, R. Bacho, Y.-H. Huang, E. Kiltz, A. Nishaburi, S. Nooripoor,
N. Tittelbach, and E. Wiedijk,
*A subexponential time algorithm for elliptic curve discrete logarithm*,
Cryptology ePrint Archive, Report 2026/3187, 2026.
[Report](https://opencryptology.org/2026/3187).

[10] gldanoob,
*Uniform squarefree smooth windows in the deterministic Cogentic construction*,
research note, 2026.
[Versioned text](https://github.com/gldanoob/int-fac/blob/2b406e74ae68e4df1e401a34724b6bb50148b336/research/cogentic-dirichlet-smooth-windows.md).

[11] M. Agrawal, N. Kayal, and N. Saxena,
*PRIMES is in P*,
Ann. of Math. (2) **160** (2004), no. 2, 781–793.
[doi:10.4007/annals.2004.160.781](https://doi.org/10.4007/annals.2004.160.781).
