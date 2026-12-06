# Deterministic abundance testing in polynomial average time

Joseph M. Shunia*

November 27, 2026

*Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).*

## Abstract

We give a deterministic algorithm deciding whether $\sigma(n)>2n$, correct on every positive integer, whose mean running time over $1\le n\le X$ is $O((\log(2X))^{11/2}\log\log(3X))$ bit operations. The algorithm extracts small prime factors and stops when exact bounds on the remaining divisor sum settle the answer. Its analysis rests on a finite-range estimate for abundancy indices approaching a rational cutoff from below. We obtain square-root decay by removing a squarefree unitary divisor and counting the possible preimages of the remaining quotient. A first-crossing argument treats the unresolved inputs at or above the cutoff, including perfect numbers. The same mean bound holds for every fixed rational cutoff greater than one. Together with the author's deterministic reduction from factorization to abundance, this shows that a decision problem equivalent to factorization in the worst case admits an exact deterministic algorithm of polynomial mean bit complexity under the uniform distribution on integers.\
**2020 Mathematics Subject Classification:** 11Y16 (primary), 11A25, 11Y05, 68Q25 (secondary).\
**Keywords:** abundant numbers, divisor sums, average complexity, deterministic algorithms, integer factorization.

## 1 Introduction

A positive integer is called **abundant** when the sum of its positive proper divisors is larger than the integer itself. Thus $12$ is abundant because $1+2+3+4+6=16>12$, whereas the proper divisors of $6$ sum to $6$. Write

$$
\sigma(n)=\sum_{d\mid n}d,
  \qquad I(n)=\frac{\sigma(n)}n=\sum_{d\mid n}\frac1d.
$$

 The integer $n$ is abundant, perfect, or deficient according as $I(n)>2$, $I(n)=2$, or $I(n)<2$.

In a recent paper, the author proved that deciding abundance and complete integer factorization are equivalent under deterministic polynomial-time Turing reductions [1, Theorem 1.1]. More precisely, the complete factorization of an integer $n\ge2$ can be recovered with $O((\log n)^4)$ adaptive abundance queries, each at an integer having $O((\log n)^6)$ binary digits. The computation outside the oracle takes time polynomial in $\log n$. The ability to choose the query integers is essential to that result.

Here we ask how much work the abundance decision requires when its input is chosen uniformly from the integers up to $X$. A complete factorization is often unnecessary. Once a divisor of index greater than $2$ has been found, abundance is proved. A perfect proper divisor also suffices. At the other extreme, after small prime powers have been removed, the remaining primes may contribute too little to raise the index to $2$. The difficulty is to bound the total work on the integers for which these tests remain inconclusive.

**Theorem 1.1.** There is a single deterministic algorithm deciding whether $\sigma(n)>2n$, correct on every positive integer, whose running time $T(n)$, measured in bit operations, satisfies

$$
\frac1X\sum_{n\le X}T(n)
  \ll (\log(2X))^{11/2}\log\log(3X)
\tag{1.1}
$$

 for every integer $X\ge2$. The same bound holds for the mean on $X<n\le2X$. For each fixed rational $c>1$, the same algorithm with cutoff $c$ decides $\sigma(n)>cn$ and satisfies (1.1), with an implied constant depending on $c$.

The algorithm receives the integer to be tested and the rational cutoff; it does not receive $X$, a factorization, or any promise about the input. The averaging concerns its running time alone. Every answer is exact, and the algorithm uses no randomness.

Theorem 1.1 complements the earlier reduction in a precise sense. Abundance has the full difficulty of factorization under worst-case polynomial-time Turing reductions, yet an exact deterministic test has polynomial mean cost on uniformly chosen integers. These statements do not give a polynomial-time factoring algorithm. The reduction in [1] constructs query integers whose abundancy indices encode prescribed comparisons. A mean bound under the uniform distribution supplies no bound on those individual queries, or on their distribution as the integer to be factored varies. We return to this distinction in Section 7.

The main arithmetic estimate is one-sided. For $c=a/b>1$ in lowest terms, we prove

$$
\#\{n\le X:c-\delta<I(n)<c\}
  \ll X\sqrt{a\delta}\,(\log(2X))^{3/2}
  \qquad(0<\delta\le1),
\tag{1.2}
$$

 with an absolute implied constant. Fixing the full squarefull part of $n$ makes it possible to remove a squarefree unitary divisor and use the spacing of distinct rational indices. The divisor is allowed to range both below and above the scale $\delta^{-1/2}$. Above that scale the removal need not be injective, but its multiplicity can be counted. Balancing these two ranges gives the square root in (1.2).

Prime removal and rational separation already occur in Erdős's work on primitive $\alpha$-abundant numbers [2, pp. 28–29], and in Kobayashi and Pollack's treatment of atypical primitive nondeficient integers [3, Lemma 4.2]. Our use of a squarefree divisor of variable size gives a finite estimate conditional on the entire squarefull part. This is the estimate needed to pay for certified factor searches on unrestricted inputs. The searches themselves use Strassen's method, in the form stated by Harvey [4, Proposition 2.5].

Section 2 gives the elementary divisor lemmas, and Section 3 proves (1.2). Section 4 describes the exact algorithm. The count of unresolved inputs and the mean-time argument occupy Sections 5 and 6. Throughout, integers are represented in binary and running times count bit operations. The symbol $\log$ denotes the natural logarithm; we write $\log_2$ when the base matters. Constants carrying a subscript $c$ may depend on the fixed rational cutoff.

## 2 Squarefree divisors and rational spacing

The index $I$ is multiplicative on coprime integers and strictly increases under proper divisibility. The latter fact follows from its expression as a sum of reciprocal divisors. For a prime $p$ and an integer $e\ge1$,

$$
I(p^e)=1+\frac1p+\cdots+\frac1{p^e}<\frac p{p-1}.
\tag{2.1}
$$

 If $c=a/b$ with positive integers $a,b$, a strict gap below $c$ has the elementary lower bound

$$
I(v)<c\quad\Longrightarrow\quad
  c-I(v)=\frac{av-b\sigma(v)}{bv}\ge\frac1{bv}.
\tag{2.2}
$$

An integer is **squarefull** if each prime dividing it has exponent at least two; we include $1$. Every positive integer has a unique decomposition

$$
n=sm,\qquad
  s=s(n):=\prod_{\substack{p^e\parallel n\\e\ge2}}p^e,
  \qquad m\text{ squarefree},\qquad (s,m)=1.
\tag{2.3}
$$

 We call $s$ the **full squarefull part**. In particular, $s(44)=4$ and $s(72)=72$. A divisor $q\mid n$ is **unitary** if $(q,n/q)=1$. Every divisor of $m$ in (2.3) is squarefree and unitary in $n$.

**Lemma 2.1.** For $X\ge2$,

$$
\sum_{\substack{s\le X\\s\ {\rm squarefull}}}\frac1{\sqrt s}
  \ll\log(2X).
$$

*Proof.* Every squarefull integer has a unique representation $s=u^2v^3$ with $v$ squarefree. Hence the sum is at most

$$
\sum_{v\ge1}\frac1{v^{3/2}}
  \sum_{u\le\sqrt X}\frac1u
  \ll\log(2X).
$$

$\square$

The following injectivity is classical; Erdős attributes the observation to Kanold and himself [5, p. 171].

**Lemma 2.2.** The function $I$ is injective on the squarefree positive integers.

*Proof.* Cancel the common prime factors from two squarefree integers of equal index. We obtain coprime squarefree integers $u,v$ with $\sigma(u)v=\sigma(v)u$. Suppose that the largest prime $P$ dividing $uv$ is at least $5$, and, after interchanging $u,v$, that $P\mid u$. Then $P\mid\sigma(u)$, because $P\nmid v$. But $\sigma(u)=\prod_{q\mid u}(q+1)$. No prime $q\le P$ has $P\mid q+1$: the only possible value is $q=P-1$, which is even and greater than two. This is a contradiction. The remaining possibilities use only $2,3$; the indices of $1,2,3,6$ are $1,3/2,4/3,2$, respectively, and are distinct.

$\square$

**Lemma 2.3.** Fix a positive integer $w$, a real number $D>0$, and an interval of length $\delta>0$. There are at most $1+4\delta D^2$ squarefree integers $q$ satisfying

$$
D\le q<2D,\qquad (q,w)=1,
  \qquad I(wq)\text{ belongs to the interval}.
$$

*Proof.* Multiplicativity puts the values $I(q)$ in an interval of length $\delta/I(w)\le\delta$. They are distinct by Lemma 2.2. Two of them differ by at least $1/(q_1q_2)>1/(4D^2)$, since their denominators divide $q_1$ and $q_2$.

$\square$

**Lemma 2.4.** Let $p_1,\ldots,p_k$ be distinct primes and $t\ge1$. Suppose

$$
p_i\le t\prod_{j<i}p_j\qquad(1\le i\le k).
$$

 Consecutive divisors of $p_1\cdots p_k$, in increasing order, have ratio at most $t$. In particular, for $1\le Q\le p_1\cdots p_k$, there is a divisor $q$ with $Q\le q\le tQ$.

*Proof.* For the initial product $u=1$, the intervals $[d,td]$, $d\mid u$, cover $[1,tu]$. If they cover $[1,tu]$ and the next prime satisfies $p\le tu$, the new divisors $pd$ supply a cover of $[p,tpu]$. These intervals overlap, so the enlarged family covers $[1,tpu]$. Induction gives the assertion on consecutive divisors. For the last claim, choose the least divisor at least $Q$.

$\square$

## 3 Indices just below a rational cutoff

**Theorem 3.1.** Let $c=a/b>1$ be in lowest terms, $X\ge2$, and $0<\delta\le1$. For every squarefull $s\le X$,

$$
\#\{n\le X:s(n)=s,\ c-\delta<I(n)<c\}
  \ll \frac Xs\min\{1,\sqrt{as\delta\log(2X)}\}.
\tag{3.1}
$$

 Consequently,

$$
\#\{n\le X:c-\delta<I(n)<c\}
  \ll X\sqrt{a\delta}\,(\log(2X))^{3/2}.
\tag{3.2}
$$

 Both implied constants are absolute.

*Proof.* Put $y=1/\delta$, fix $s$, and write $n=sm$ as in (2.3). Set

$$
t=16as\log(2X).
$$

 If $y\le t$, the trivial count $X/s$ proves (3.1), after an absolute adjustment of the constant. We may therefore suppose $y>t$ and put

$$
Q=\sqrt{y/t}>1.
$$

 By (2.2), every integer counted satisfies $n>y/b$, so $m>y/(bs)>Q$.

Order the primes of $m$ increasingly. For a prefix product $u<Q$, let $p$ be the next prime. We claim that

$$
p\le tu.
\tag{3.3}
$$

 Indeed, $I(su)<c$, so $c-I(su)\ge1/(bsu)$. If $p>tu$, all primes dividing $m/u$ are at least $p$, and hence

$$
\log I(m/u)
  \le\frac{\log X}{p\log2}
  <\frac1{8asu}.
$$

 Using $e^z-1\le2z$ for $0\le z\le1/8$, we obtain

$$
I(n)-I(su)
  =I(su)\bigl(I(m/u)-1\bigr)<\frac1{4bsu}.
$$

 But $bsu<y/8$, since $u<Q$, $y=tQ^2$, and $t\ge8bs$. It follows that $c-I(n)>3/(4bsu)>1/y$, a contradiction. This proves (3.3).

Apply Lemma 2.4 to the prime prefix first reaching $Q$. It supplies a divisor $q\mid m$ with

$$
Q\le q\le tQ.
\tag{3.4}
$$

 Choose one such divisor for each $n$, and write $m=vq$. The integer $q$ is squarefree and coprime to $sv$.

Partition (3.4) into the intervals $[D,2D)$, where $D=Q,2Q,4Q,\ldots$ and $D\le tQ$. For fixed $s,v,D$, Lemma 2.3 allows at most $1+4D^2/y$ choices of $q$. There are at most $X/(sD)$ possible positive integers $v$. We may ignore their additional squarefreeness and coprimality conditions when taking an upper bound. The number of inputs with this squarefull part is therefore at most

$$
\frac Xs\sum_D\left(\frac1D+\frac{4D}{y}\right)
  \le\frac Xs\left(\frac2Q+\frac{8tQ}{y}\right)
  =\frac{10X}{s}\sqrt{\frac ty}.
$$

 Together with the trivial bound, this proves (3.1). Summing over squarefull $s$ and using Lemma 2.1 gives (3.2).

$\square$

The two terms in the last sum explain the choice of divisor range. Small divisors allow many possible quotients but few preimages per quotient. Larger divisors allow more preimages and fewer quotients. For example, removing $11$ from $44$ and $13$ from $52$ leaves $4$ in both cases. The removed indices differ by $12/11-14/13=2/143$. The spacing lemma counts such collisions instead of excluding them.

The direction of (3.2) is necessary. For primes $p>3$,

$$
I(6p)=2+\frac2p.
\tag{3.5}
$$

 Taking $X/12<p\le X/6$ gives $\gg X/\log X$ integers $6p\le X$ with $0<I(6p)-2<25/X$, for all sufficiently large $X$. Thus a corresponding estimate on the whole interval above $2$ would be false. In the algorithm these integers cause no difficulty: extracting the perfect divisor $6$ settles the answer. The next sections count the inputs above the cutoff only when they remain undecided.

## 4 An exact algorithm from partial factorization

Fix a rational cutoff $c=a/b>1$ in lowest terms. For $h\ge2$, let

$$
f_h(n)=\prod_{\substack{p^e\parallel n\\p\le h}}p^e,
  \qquad r_h(n)=n/f_h(n).
\tag{4.1}
$$

 The factorization of $f_h(n)$ determines its index exactly. The remaining prime bases exceed $h$.

**Lemma 4.1.** Suppose that $h=2^j$, $j\ge1$, and that every prime divisor of $r>1$ exceeds $h$. Put

$$
k=\left\lfloor\frac{\lfloor\log_2 r\rfloor}{j}\right\rfloor.
\tag{4.2}
$$

 Then

$$
1+\frac1r\le I(r)\le\left(1+\frac1h\right)^k.
$$

 If $k<h+1$, one also has

$$
I(r)\le\frac{h+1}{h+1-k}.
\tag{4.3}
$$

*Proof.* The divisors $1,r$ give the lower bound. If $r$ has $\omega$ distinct prime divisors, then $r>h^\omega$, whence $\omega\le k$. Each prime-power factor contributes less than $1+1/h$, by (2.1). Finally, Bernoulli's inequality gives

$$
\left(1+\frac1h\right)^{-k}
  =\left(1-\frac1{h+1}\right)^k
  \ge1-\frac{k}{h+1}.
$$

 Taking reciprocals proves (4.3) when its denominator is positive.

$\square$

For completeness, the bounded-factor search we use has the following guarantee: given $r\ge2$ and $M=O(r)$, it finds the least prime divisor of $r$ at most $M$, or certifies that there is none, in

$$
O\bigl(\sqrt M\,(\log(2r))^3\bigr)
\tag{4.4}
$$

 bit operations [4, Proposition 2.5]. In particular, absence of a divisor through $\lfloor\sqrt r\rfloor$ certifies primality. This is a deterministic procedure.

### Algorithm 1. Strict comparison with a rational abundancy cutoff

**Input:** A positive integer $n$ and a rational $c=a/b>1$ in lowest terms.

**Output:** YES if $\sigma(n)>cn$, and NO otherwise.

**1.** Set $f=1$, $r=n$, and $F=1$. Maintain $n=fr$, $(f,r)=1$, and $F=\sigma(f)$.

**2.** For $j=1,2,3,\ldots$, put $h=2^j$ and do the following.

**(a)** If $r=1$, return the truth value of $bF>af$. If $r=2$ or $3$, return the truth value of $bF(r+1)>an$.

**(b)** Search $r$ with $M=\min\{h,\lfloor\sqrt r\rfloor\}$. If a prime $p$ is found, remove its full power $p^e$ from $r$, replace $f$ by $fp^e$ and $F$ by $F(1+p+\cdots+p^e)$, and repeat step (a).

**(c)** If the search found no prime and $M=\lfloor\sqrt r\rfloor$, return the truth value of $bF(r+1)>an$.

**(d)** If $bF(r+1)>an$, return YES. Compute $k$ from (4.2). If $k<h+1$ and

$$
bF(h+1)\le af(h+1-k),
\tag{4.5}
$$

 return NO. Otherwise proceed to the next value of $j$.

**Proposition 4.2.** Algorithm 1 terminates and gives the exact strict comparison on every input. For fixed $c$, its pointwise cost is $O_c(n^{1/4}(\log(2n))^4)$.

*Proof.* Removing full prime powers preserves the invariant. Whenever the algorithm reaches step (d), it has extracted every prime base at most $h$, so $f=f_h(n)$ and $r=r_h(n)>1$. The positive test is precisely $I(f)(1+1/r)>c$. The negative test is justified by (4.3). The remaining exits use the full factorization, with a certified prime residual where appropriate. In particular, $I(f)=c$ and $r>1$ give a positive answer, whereas $I(n)=c$ gives a negative answer.

At the first stage with $h\ge\sqrt n$, the search reaches the square root of every residual, so the algorithm terminates. There are $O(\log n)$ stages, and at most $O(\log n)$ successful extractions altogether. At a given stage there is at most one unsuccessful search. Formula (4.4) bounds a stage by $O(\sqrt h\,(\log(2n))^4)$.

The elementary updates fit within this bound. Division by a known prime and multiplication of integers of $O(\log n)$ digits cost $O((\log(2n))^2)$ by schoolbook arithmetic. Removing one full prime power requires at most $O(\log n)$ such operations. Also $\sigma(f)\le f^2$, so the integers in the exact comparisons have $O_c(\log(2n))$ binary digits. An integer square root may be found by binary search using $O((\log(2n))^3)$ bit operations. Summing $\sqrt h$ over the doubling stages through $h\le2\sqrt n$ proves the assertion.

$\square$

The pointwise estimate is used only to ensure a finite stopping range. The mean analysis will count individual factor searches, including successful ones, instead of charging $O(\log n)$ searches to every input reaching a stage.

## 5 Counting the unresolved inputs

We need a count that is stable when a newly found prime power is removed from the input. Fix $X\ge2$, let $h=2^j$, and put

$$
\varepsilon_{h,X}=\frac{2c\log(2X)}{hj}.
\tag{5.1}
$$

 For $1\le Y\le X$, define

$$
\mathcal R_{h,X}(Y)=
  \{m\le Y:c-\varepsilon_{h,X}<I(f_h(m))<c\}.
$$

 The parameter $X$ in the width is kept fixed as $Y$ varies.

If an input $n\le X$ survives stage $h$, its positive test failed, so $I(f_h(n))<c$. For $h\ge C_c\log(2X)$, with a sufficiently large constant $C_c$, we have $k<h+1$. Failure of the negative test then gives

$$
I(f_h(n))>c\left(1-\frac{k}{h+1}\right)
  >c-\varepsilon_{h,X},
$$

 because $k\le\log X/(j\log2)$. Thus every surviving input lies in $\mathcal R_{h,X}(X)$. We choose $C_c$ large enough that $\varepsilon_{h,X}<\min\{1,c-1\}$ as well.

**Proposition 5.1.** For $h=2^j\ge C_c\log(2X)$ and $1\le Y\le X$,

$$
|\mathcal R_{h,X}(Y)|
  \ll_c\frac Y{\sqrt h}
  \left(
    \frac{(\log(2X))^2}{\sqrt j}
    +\frac{(\log(2X))^{5/2}}j
  \right).
\tag{5.2}
$$

*Proof.* First consider $m\in\mathcal R_{h,X}(Y)$ with $I(m)<c$. Since $I(m)\ge I(f_h(m))$, Theorem 3.1 with $\delta=\varepsilon_{h,X}$ bounds the number of these inputs by

$$
\ll_c Y\sqrt{\frac{\log(2X)}{hj}}\,(\log(2Y))^{3/2}
  \ll_c\frac{Y(\log(2X))^2}{\sqrt{hj}}.
$$

 For $Y<2$ the set is empty, by our choice $\varepsilon_{h,X}<c-1$.

Now suppose $I(m)\ge c$. Starting from $f_h(m)$, adjoin the remaining full prime powers in increasing order of their prime bases. Let $wp^e$ be the first prefix whose index is at least $c$. Then $p>h$, $(w,p)=1$, and (2.1) gives

$$
c-\frac cp<I(w)<c.
\tag{5.3}
$$

 This argument includes equality at the final input.

Theorem 3.1 and partial summation imply, for $p>h\ge C_c\log(2X)$ and $1\le V\le X$,

$$
\sum_{\substack{w\le V\\c-c/p<I(w)<c}}\frac1w
  \ll_c p^{-1/2}(\log(2V))^{5/2}.
\tag{5.4}
$$

 Indeed, the counting function is $O_c(vp^{-1/2}(\log(2v))^{3/2})$. Its endpoint contribution and integral against $dv/v^2$ give (5.4). By enlarging $C_c$, the integer $1$ is absent from these windows, so the same calculation covers $V<2$.

Every nondeficient input under consideration is a multiple of one of these $wp^e$. Counting all such multiples, even those without the required first-crossing property, gives the upper bound

$$
\ll_c Y(\log(2X))^{5/2}
    \sum_{\substack{p>h\\e\ge1}}p^{-e-1/2}.
$$

 Chebyshev's bound $\pi(v)\ll v/\log v$, applied on dyadic intervals, yields

$$
\sum_{\substack{p>h\\e\ge1}}p^{-e-1/2}
  \ll\sum_{p>h}p^{-3/2}
  \ll\frac1{\sqrt h\log h}
  \ll\frac1{\sqrt h\,j}.
\tag{5.5}
$$

 For example, the interval $(2^i h,2^{i+1}h]$ contributes at most $O((2^ih)^{-1/2}/\log h)$, and these bounds sum geometrically. Combining the two cases proves (5.2).

$\square$

## 6 The mean running time

*Proof of Theorem 1.1.* We analyze Algorithm 1 for a fixed rational $c>1$. Consider stage $2h$, where $h=2^j$. Every input reaching it has survived stage $h$. For $h\ge C_c\log(2X)$, Proposition 5.1 bounds the number of such inputs by the right side of (5.2), with $Y=X$. Each input makes at most one unsuccessful search during this stage.

A successful search finds a prime $p$ with $h<p\le2h$ and removes its full power $p^e\parallel n$. The quotient $n/p^e$ satisfies

$$
f_h(n/p^e)=f_h(n).
\tag{6.1}
$$

 It therefore belongs to $\mathcal R_{h,X}(X/p^e)$. For fixed $p,e$, the map $n\mapsto n/p^e$ is injective, so (5.2) also counts these successful searches. Their total is bounded by the same expression with $Y=X$, times

$$
\sum_{\substack{h<p\le2h\\e\ge1}}\frac1{p^e}
  =\sum_{h<p\le2h}\frac1{p-1}\ll1.
$$

 Thus both kinds of searches, and the number of reached inputs, are

$$
\ll_c\frac X{\sqrt h}
  \left(
    \frac{(\log(2X))^2}{\sqrt j}
    +\frac{(\log(2X))^{5/2}}j
  \right).
\tag{6.2}
$$

Each search at stage $2h$ costs $O(\sqrt h\,(\log(2X))^3)$ bit operations, by (4.4). Removing a full power and updating its divisor sum cost $O((\log(2X))^3)$, as in Proposition 4.2. The remaining exact comparisons and integer square roots fit the same bound per search or reached input. Multiplying (6.2) by this cost bounds the total work at stage $2h$ by

$$
O_c\left(
    X\frac{(\log(2X))^5}{\sqrt j}
    +X\frac{(\log(2X))^{11/2}}j
  \right).
\tag{6.3}
$$

For $h<C_c\log(2X)$, use the trivial bound of $X$ reached inputs. Charge a successful search to its prime power as above; there are at most $X/p^e$ multiples of $p^e$ through $X$. The same reciprocal sum bounds the number of searches by $O(X)$ per stage. The initial stage, which removes powers of $2$, also has this bound. The total work in these early stages is therefore

$$
\ll_c X(\log(2X))^3
       \sum_{\substack{h\ {\rm a\ power\ of}\ 2\\h<C_c\log(2X)}}\sqrt h
  \ll_c X(\log(2X))^{7/2}.
$$

No input $n\le X$ reaches beyond the first stage with $h\ge\sqrt X$, so the relevant indices $j$ are $O(\log(2X))$. Summing (6.3), and using $\sum_{j\le J}j^{-1/2}\ll\sqrt J$ and $\sum_{j\le J}j^{-1}\ll\log(2J)$, gives

$$
\sum_{n\le X}T_c(n)
  \ll_c X(\log(2X))^{11/2}\log\log(3X).
$$

 Here $T_c(n)$ denotes the running time at cutoff $c$. This proves the general assertion, and $c=2$ gives (1.1). Finally, $\sum_{X<n\le2X}T_c(n)\le\sum_{n\le2X}T_c(n)$, which proves the assertion for dyadic intervals.

$\square$

The power saving in the count and the cost of bounded factor search are exactly matched: the proportion of inputs requiring a search through $h$ is at most $h^{-1/2}$ times logarithmic factors, and a search costs $h^{1/2}$ times logarithmic factors. The quotient identity (6.1) is what permits this balance to count every successful extraction without an additional factor of $\log X$.

**Remark 6.1.** A slightly simpler test uses $k=\lfloor\log_2 r\rfloor$ and the upper bound $(1+1/h)^k$. It has mean cost $O_c((\log(2X))^6)$. To see this, failure of the test gives $I(f_h(n))>c\exp(-O(\log(2X)/h))$, so the first term in (5.2) becomes $(\log(2X))^2$, without $j^{-1/2}$. The first-crossing term is unchanged. Summing the resulting stage costs gives the sixth power. The exact integer comparison for this version is

$$
b\sigma(f)(h+1)^k\le af h^k.
$$

 Repeated multiplication evaluates its powers in $O((\log(2X))^2(\log(2h))^2)$ bit operations, which fits $O(\sqrt h\,(\log(2X))^3)$. Thus the sharper exponent comes from using the information that every residual prime exceeds $h$, as well as from counting successful searches in the mean.

## 7 Relation to deterministic factorization

The reduction in [1] first turns abundance into an arbitrary divisor-sum comparison. Given an integer $x$ and a threshold $H$, it removes small prime powers, leaving a residual $x_0$, and chooses a coprime multiplier $m$ whose index approximates

$$
\frac{2x_0}{g-1/2},
$$

 where $g$ is the corresponding integer threshold for $\sigma(x_0)$. The approximation is sufficiently accurate that abundance of $mx_0$ decides whether $\sigma(x_0)\ge g$. Binary search recovers divisor sums, and divisor sums at $O(\log n)$ consecutive powers of the original integer $n$ recover its complete factorization. Here $x$ denotes an argument of a divisor-sum comparison; $n$ remains the integer to be factored.

These multipliers are chosen to place a comparison near the abundance cutoff. That is precisely where the elementary bounds from partial factorization can be inconclusive. A calculation for a balanced semiprime makes the distinction visible. Suppose $n=pq$ with primes $p<q<2p$, and that a coprime, fully factored multiplier $m$ has index $I(m)=2-\eta$, where

$$
\eta=\frac{2\theta}{1+\theta},\qquad
  \theta=\frac{H-n-1/2}{n}>0.
$$

 This is the exact multiplier index corresponding to a threshold $H$ for $\sigma(n)$. Then

$$
I(mn)>2
  \quad\Longleftrightarrow\quad
  \frac1p+\frac1q+\frac1n>\theta.
\tag{7.1}
$$

 For thresholds with $H-n$ of order $\sqrt n$, both sides being compared are of order $n^{-1/2}$. Merely bounding the contribution of unknown prime factors need not decide that comparison quickly. The actual reduction uses a nearby attainable index with a rigorous margin, rather than assuming that the displayed rational index is attained exactly.

Theorem 1.1 controls the sum of running times over all integers through $X$. To use it inside the factoring reduction, one would need further control of the running times on the constructed query integers. The same issue remains if the integer $n$ to be factored is uniform: its adaptive queries need not be uniform in any interval. No such transfer is asserted here.

The present result establishes polynomial mean complexity for exact abundance decisions on all integers, including repeated prime powers and equality cases. The remaining algorithmic question is whether the arithmetic structure of the multipliers in [1] permits polynomial-time decisions on each of its calibrated queries. A deterministic bound of that kind would give a deterministic polynomial-time factorization algorithm by the earlier reduction.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author. The author supplied earlier arguments for squarefree-divisor removal and the first-crossing step. AI tools also assisted with checking arguments, exposition, and preparation of the manuscript.

## References

1.  J. M. Shunia, [Deterministic integer factorization from abundance decisions](https://arxiv.org/abs/2611.34242), arXiv:2611.34242 [math.NT], 2026.

2.  P. Erdős, [Remarks on number theory I. On primitive $\alpha$-abundant numbers](https://www.renyi.hu/~p_erdos/1959-20.pdf), *Acta Arithmetica* **5** (1959), 25–33.

3.  M. Kobayashi and P. Pollack, [The error term in the count of abundant numbers](https://doi.org/10.1112/S0025579313000235), *Mathematika* **60** (2014), no. 1, 43–65.

4.  D. Harvey, [An exponent one-fifth algorithm for deterministic integer factorisation](https://arxiv.org/abs/2010.05450), arXiv:2010.05450 [math.NT], 2020.

5.  P. Erdős, [Remarks on number theory II. Some problems on the $\sigma$ function](https://doi.org/10.4064/aa-5-2-171-177), *Acta Arithmetica* **5** (1959), 171–177.
