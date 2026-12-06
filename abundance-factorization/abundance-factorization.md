# Deterministic integer factorization from abundance decisions

**Joseph M. Shunia**  
Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com).  
November 22, 2026.

## Abstract

We prove that complete integer factorization is equivalent, under deterministic polynomial-time Turing reductions, to deciding whether the sum of the positive divisors of an integer exceeds twice that integer. Given a $b$-bit integer $x\ge1$ and an integer $h\ge0$, we construct in polynomial time an $O(b^2)$-bit integer that is abundant exactly when $\sigma(x)\ge h$. The exponents in the prime factorization of a coprime multiplier allow us to place the abundance cutoff between consecutive integers. Binary search then recovers exact divisor sums at the powers needed for factorization. For every fixed $0<c<\sqrt{\ln 2}$, the queries may be restricted to odd integers of binary length $B$ with least prime factor at least $c\sqrt B$.

**2020 Mathematics Subject Classification:** 11Y05 (primary), 11A25, 68Q15 (secondary).

**Keywords:** integer factorization, abundant numbers, divisor sums, oracle reductions.

## 1. Introduction

Let $\sigma(n)=\sum_{d\mid n}d$. Given the prime factorization of $n$, one computes $\sigma(n)$ in polynomial time by the Euler product. Conversely, Bach, Miller and Shallit showed how to recover the complete factorization from $n$ and $\sigma(n)$ in randomized polynomial time [1, Theorems 1 and 2]. Morain, Renault and Smith obtained deterministic results from the same data under restrictions on the factors. In particular, they recover the largest prime factor of a squarefree integer with at least three prime factors whenever that factor exceeds $\sqrt n$ [2, Theorem 1.1].

We study the effect of replacing the exact divisor sum by the predicate of abundance. An integer $z$ is abundant if its proper divisors sum to more than $z$, or equivalently if $\sigma(z)>2z$. Let $\mathcal A$ denote the set of such integers. A membership oracle for $\mathcal A$ gives one bit at each argument of our choice. We prove that this freedom to choose the argument suffices to compare $\sigma(x)$ with any prescribed threshold. Binary search then recovers the entire divisor sum. Write $\ell(x)=1+\lfloor\log_2 x\rfloor$ for the binary length of $x$.

**Theorem 1.1.** Given integers $x\ge1$ and $h\ge0$ in binary, one can construct in deterministic polynomial bit time a positive integer $z$ such that

$$
\sigma(x)\ge h \quad\Longleftrightarrow\quad z\in\mathcal A,
  \qquad \ell(z)=O\bigl(\ell(x)^2\bigr).\tag{1.1}
$$

The exact value $\sigma(x)$ is computable with $O(\ell(x))$ adaptive abundance queries. Complete integer factorization and membership in $\mathcal A$ are equivalent under deterministic polynomial-time Turing reductions.

The construction uses the abundancy index $I(n)=\sigma(n)/n$. For $m$ coprime to $n$, multiplicativity gives

$$
mn\in\mathcal A \quad\Longleftrightarrow\quad \sigma(n)>\frac{2n}{I(m)}.\tag{1.2}
$$

It suffices, then, to place $2n/I(m)$ between $h-1$ and $h$. After small prime powers have been removed from the input, the relevant thresholds $h$ are close to $n$. Placing the cutoff near the midpoint $h-1/2$ requires an accuracy of order $1/n$ in the multiplier index. The Euler factor for $p^{k-1}$ falls short of its limit $p/(p-1)$ by a relative amount $p^{-k}$. With one prime reserved at each scale, we can approach the target within $1/(100n)$ using a multiplier of quadratic binary length.

To factor $N$, we apply binary search at the powers $N^j$ in the author's divisor-sum reconstruction theorem [3, Theorem 1.1]. Section 5 gives its proof and the resulting query bounds. In (1.1), the quadratic bound is relative to the input of the individual comparison.

A further question is how large the least prime factor of a query can be. Each prime $p$ contributes less than $p/(p-1)$ to the index, so an abundant integer with large least prime factor needs many distinct primes. Iannucci studied the smallest abundant integer avoiding the first $k$ primes [4, Theorem 1]. Zelinsky estimated how many consecutive primes are needed for their limiting product to exceed a given value [5, Theorem 5]. Here the product must also admit the fine adjustment required by (1.2). Let $P^-(z)$ denote the smallest prime factor of $z>1$.

**Theorem 1.2.** Fix $0<c<\sqrt{\ln 2}$ and put $b=\ell(x)$. The comparison in (1.1) can be decided with at most one abundance query. Every such query is odd and satisfies

$$
B=\ell(z)=O_c(b^2),\qquad P^-(z)\ge c\sqrt B.\tag{1.3}
$$

After small prime powers have been removed from $x$, the multiplier is a product of fixed primes. At most $b-\log_2 b+O_c(1)$ of these primes have a choice of exponent, each from a fixed pair. The primes, the pairs and the other exponents are computable from $b$ alone for the chosen $c$. For $c>\sqrt{\ln 2}$ only finitely many abundant integers satisfy $P^-(z)\ge c\sqrt{\ell(z)}$.

## 2. Moving the abundance cutoff

The putative multiplier index $2x/(h-1/2)$ can be less than $1$, outside the range of $I$. Removing the small prime powers of $x$ leaves a residual integer for which every unresolved threshold calls for an index just below $2$.

Let $U$ be an integer bounded by a polynomial in $b$. Sieve the primes through $U$ and divide their full powers out of $x$, writing $x=fn$ with $\gcd(f,n)=1$. The known factors give $\sigma(f)$. The new threshold is $g=\lceil h/\sigma(f)\rceil$, so $\sigma(x)\ge h$ exactly when $\sigma(n)\ge g$. For $n=1$ this settles the comparison. Otherwise

$$
1<I(n)\le\prod_{p\mid n}\frac{p}{p-1}
       \le (1+1/U)^b=:u.\tag{2.1}
$$

Indeed each $p$ exceeds $U$ and there are at most $b$ distinct prime divisors. We can answer immediately when $g\le n$ or $g>nu$. We shall take $U$ large enough that $u<2$. For every remaining threshold put

$$
\tau=\frac{2n}{g-1/2},\qquad \frac{2}{u}<\tau<2.\tag{2.2}
$$

**Lemma 2.1.** If $\gcd(m,n)=1$ and $|I(m)-\tau|<1/(100n)$, then $mn$ is abundant for $\sigma(n)\ge g$ and deficient for $\sigma(n)<g$.

*Proof.* The signed distance at the target is

$$
I(n)\tau-2=\frac{2(\sigma(n)-g+1/2)}{g-1/2}.\tag{2.3}
$$

The numerator is an odd integer, so the absolute value of the right side is at least $1/(g-1/2)>1/(2n)$. Replacing $\tau$ by $I(m)$ changes the left side by less than $2/(100n)$, and multiplicativity gives $I(n)I(m)=I(mn)$. □

For a prime $p$ and $k\ge1$ the finite geometric sum gives

$$
I(p^{k-1})=\frac{p}{p-1}(1-p^{-k}).\tag{2.4}
$$

We first form a rational product $R$ using the limiting factors $p/(p-1)$ at selected primes. If $R\ge\tau$, its relative excess is $\delta=1-\tau/R$. Giving one prime exponent $k-1$ multiplies $R$ by $1-y$ with $y=p^{-k}$. The new excess satisfies

$$
\delta'=\frac{\delta-y}{1-y},\qquad
  \delta-\delta'=\frac{y(1-\delta)}{1-y}.\tag{2.5}
$$

We shall use each prime at a single prescribed level $d$. If its correction is close enough to $d$, one choice of exponent will suffice throughout that level.

**Lemma 2.2.** Let $0<\epsilon<1/4$, $\lambda=2-4\epsilon$, and $(1-\epsilon)d\le y\le d$. Suppose $0\le\delta\le\min(\epsilon,\lambda d)$. Apply (2.5) if $\delta\ge d$, and keep $R$ otherwise. The resulting excess belongs to $[0,d)$.

*Proof.* When a change is made, $y\le d\le\delta$, so $\delta'\ge0$. The decrease is at least $(1-\epsilon)^2d>(\lambda-1)d$. This gives $\delta'<d$. □

## 3. One prime for each precision level

To gain nearly one binary digit of precision per prime in Lemma 2.2, the ratio of successive levels must be close to $2$. At the finest levels this requires primes in particularly narrow intervals. We use larger primes there and start at a smaller scale, where the product can reach $2$ within the length bound (1.3).

Choose rational constants $c_0,a,a'$ with $c<c_0<\sqrt{\ln 2}$ and $1<a<a'<\min(2,\ln(2)/c_0^2)$. Let $K$ be a fixed positive integer to be chosen in Section 4. Take $T$ and $H$ to be the least powers of two at least $Kb$ and $(b+2)^8$, respectively. Put $\eta=2^{-b-12}$ and use $U=2H^2$ in (2.1). We work first at sufficiently large $b$, so $2T^2<H$ and $u=1+O(b/H^2)$.

For a starting scale $S$, tolerance $\epsilon$ and terminal error $D$, list the levels

$$
d_i=S^{-1}(2-4\epsilon)^{-i},\quad i=0,1,\ldots,\tag{3.1}
$$

ending with the first $d_i\le D$. Use this list twice, with

$$
(S,\epsilon,D)=(T,1/\log_2 T,1/H)
 \qquad\text{and}\qquad (H,1/b,\eta).\tag{3.2}
$$

**Lemma 3.1.** At every level $d$ there is a distinct prime $p\in[S,2S^2]$ and an integer $k\ge1$ with $(1-\epsilon)d\le p^{-k}\le d$. The entire list can be found in deterministic polynomial bit time. Its length is $b-\log_2 b+O_c(1)$ once $K$ has been fixed in terms of $c$.

*Proof.* Put $k=\lfloor\log_S(1/d)\rfloor$ and $X=(1/d)^{1/k}$. Then $S\le X<S^2$. Every prime in $[X,X(1+\epsilon/(2k))]$ works, since $(1+\epsilon/(2k))^{-k}\ge e^{-\epsilon/2}\ge1-\epsilon$.

By the short-interval theorem of Baker, Harman and Pintz [6, Theorem 1], every interval $[w-w^{0.525},w]$ contains a prime for sufficiently large $w$. Within $[X,2X]$, disjoint blocks of length $3X^{0.55}$ therefore contain distinct primes, one in the interior of each block. Our window contains $\gg\epsilon X^{0.45}/k$ such blocks whenever this quantity tends to infinity. In the first range, $k=O(1)$ since $1/d<2H$ at its last level. The window supplies $\gg T^{0.45}/\log T$ primes for only $O(\log b)$ reservations. In the second range $k=O(b)$, and $H^{0.45}/b^2\gg b$ choices are available against $O(b)$ reservations. Select primes in list order. A sieve through $2H^2$ suffices. The integer $k$ and the test $(1-\epsilon)d\le p^{-k}\le d$ require only rational comparisons and integer powers.

By (3.1), the number of entries in one list is $\log_2(1/(SD))/\log_2(2-4\epsilon)+O(1)$. The denominator is $1+O(\epsilon)$. The first count is $\log_2(H/T)+O(1)$, since $\log H=O(\log T)$, and the second is $b-\log_2 H+O(1)$. Adding gives $b-\log_2 T+O(1)$ as claimed. □

## 4. Crossing 2 with a fixed product

Let $V$ be the set of primes selected in Lemma 3.1. Start with $R_0=\prod_{p\in V}p/(p-1)$. Its logarithm is $O((\log b)/T+b/H)$ by the two prime counts, so $R_0<2$ for large $b$. In increasing order adjoin the factor $1+1/r$ for each prime $r\in[T,aT^2]$ outside $V$. Stop as soon as the product reaches $2$. These additional primes will all have exponent one.

To see why this crosses $2$, write $M(t)=\prod_{p\le t}p/(p-1)$, with products over primes throughout this section. The Mertens product estimate of Rosser and Schoenfeld [7, Theorem 8] gives $M(t)=e^\gamma(\ln t+O(1/\ln t))$. Since $T$ is a composite power of two and $\sum_{j\ge T}j^{-2}=O(1/T)$, we obtain

$$
\prod_{T\le r\le aT^2}(1+1/r)
 =\frac{M(aT^2)}{M(T)}\prod_{T\le r\le aT^2}(1-r^{-2})
 =2+\frac{\ln a+o(1)}{\ln T}>2 .\tag{4.1}
$$

Each reserved factor $p/(p-1)$ exceeds $1+1/p$. Including all the available primes would give at least the product in (4.1). The product $R_*$ at the first crossing satisfies $2\le R_*<2(1+1/T)$ and depends only on $b$. This is the reason to cross the fixed value $2$ before introducing the particular threshold $\tau$.

*Construction of the query in Theorem 1.2.* By (2.2), $2-\tau=O(b/H^2)$. The initial excess $1-\tau/R_*$ is at most $1/T+O(b/H^2)$. This is below $(2-4/\log_2 T)/T$ and below $1/\log_2 T$ for large $b$. Apply Lemma 2.2 along the first list. Each incoming excess is at most $\lambda d$ because the preceding level equals $\lambda d$. At the end it is less than $1/H$. This starts the second list within both its initial bounds, and the final excess is less than $\eta$.

Write $s=|V|$. At each prime where a correction was made use exponent $k-1$. At each remaining prime $p\in V$ use exponent $K_p-1$, where $K_p$ is the least positive integer with $p^{K_p}\ge(s+1)/\eta$. These are two predetermined exponents at each prime, with exponent zero allowed. All factors now correspond to finite powers and define an integer $m$. The last replacements decrease the product by at most $R\sum_{p\in V}p^{-K_p}<3\eta$, since the running product $R$ is bounded by $R_*<3$. Before replacement $0\le R-\tau=R\delta<3\eta$. It follows that

$$
|I(m)-\tau|<6\eta<1/(100n).\tag{4.2}
$$

All multiplier primes are at most $U$ and have been removed from $n$. Lemma 2.1 gives the desired query $z=mn$.

Every prime factor of $z$ is at least $T$. To relate $T$ to the length of $z$, put $\vartheta(t)=\sum_{p\le t}\ln p$. The exponent-one primes contribute at most $\vartheta(aT^2)=(a+o(1))T^2$ to $\ln z$ by the prime number theorem. For a correction prime, $p^k\le1/((1-\epsilon)d)<4/\eta$, as the last level in either list exceeds half its terminal error. For a prime given the longer exponent, $p^{K_p-1}<(s+1)/\eta$. Thus each reserved prime power has at most $2b$ bits, and $s\le2b$, for sufficiently large $b$. Including $n<2^b$ gives

$$
\ln z\le (a+o(1))T^2+5b^2.\tag{4.3}
$$

The coefficient $5$ is independent of $K$. Choose $K$ with $5/K^2<a'-a$. Then $B=\ell(z)\le1+(a'+o(1))T^2/\ln 2$ and $c_0^2 B<T^2$ for large $b$. Since $Kb\le T<2Kb$, this also proves $B=O_c(b^2)$.

The algorithm uses exact arithmetic. The sieve bound is polynomial in $b$, the rational levels in (3.1) have polynomial bit length, and every intermediate Euler product has polynomially many factors of polynomial bit length. There is a uniform rule for small inputs even without a numerical threshold in the prime-gap theorem. If a scale, reservation, crossing or error bound fails its stated test, compute $\sigma(x)$ by trial division and answer directly. Check also $T\ge3$ and $T^2\ge c_0^2\ell(z)$ before querying. These rational tests succeed at every sufficiently large length for all comparisons reaching the construction. Trial division is therefore confined to finitely many lengths. □

*The upper bound in Theorem 1.2.* Fix $c>\sqrt{\ln 2}$ and choose $\ln 2<v<c^2$. Set $y=c\sqrt B$. By the prime number theorem the product of the primes in $[y,vB]$ has logarithm $(v+o(1))B>B\ln 2$. A $B$-bit integer $z$ with $P^-(z)\ge y$ must therefore have fewer distinct prime divisors than there are primes in that interval. In increasing order, its prime divisors are termwise at least as large as the corresponding interval primes. Hence

$$
I(z)\le\prod_{y\le p\le vB}\frac{p}{p-1}
 =\frac{\ln B+\ln v+o(1)}{\tfrac12\ln B+\ln c+o(1)}<2 .\tag{4.4}
$$

Here $M(y^-)=e^\gamma(\ln y+o(1))$ also when $y$ is prime, since the endpoint factor is $1+O(1/y)$. The strict inequality uses $\ln v<2\ln c$. This proves finiteness. At $c=\sqrt{\ln 2}$ the two constant terms at the limiting choice $v=\ln 2$ coincide. Whether the reduction reaches this endpoint remains open. □

## 5. Recovering the prime factors

Fix any admissible $c$ in Theorem 1.2. For an unrestricted comparison settled by direct computation, output $12$ for a positive answer and $1$ for a negative one. Otherwise output $mn$. This gives (1.1), and binary search on $[1,x^2]$ recovers $\sigma(x)$ with $O(b)$ queries because $\sigma(x)\le x^2$.

The passage to factorization uses the rate at which the Euler product for $N^j$ approaches its limit after normalization. The slowest decaying terms come from individual prime powers dividing $N$. A short integer recurrence identifies some of them, after which their Euler factors can be removed from every stored sum.

**Proposition 5.1.** Let $N\ge2$, $t=\ell(N)$ and $J=48(t+2)^2$. Given the $2t$ integers $\sigma(N^{J+i})$, $0\le i<2t$, one can recover the complete prime factorization of $N$ in deterministic polynomial bit time.

*Proof.* We recall the proof of [3, Theorem 1.1]. Let $w>1$ be the unfactored part of $N$, initially $N$ itself. Write $w=\prod_{i=1}^r q_i$, where the $q_i=p_i^{a_i}$ are its full prime powers, in increasing order. Suppose we know $\sigma(w^j)$ for the indicated consecutive exponents. The Euler product gives

$$
z_j=1-\frac{\varphi(w)\sigma(w^j)}{w^{j+1}}
      =1-\prod_{i=1}^{r}(1-p_i^{-1}q_i^{-j}).\tag{5.1}
$$

Here $\varphi$ denotes Euler's totient. We can compute it as $\lfloor w^{J+1}/\sigma(w^J)\rfloor$. Indeed the product at $J$ is at least $1-t2^{-J-1}$, so the quotient exceeds $\varphi(w)$ by at most $2^t t2^{-J}<1$.

Expanding (5.1) expresses $z_j$ as a signed sum of powers $D^{-j}$, where $D$ runs through nonempty products of the $q_i$. The sum of the absolute coefficients is at most $\prod_i(1+1/p_i)\le2^t$. Put $q=q_1$. Every product of two or more components is at least $3q$. Divide $[q,2q]$ at the components it contains. Some gap has length at least $q/(t+1)$. Let $A$ be its left endpoint and $\rho A$ its right endpoint. All denominators up to $A$ are individual components $q_1,\ldots,q_h$ with positive weights $1/p_i$. All remaining denominators are at least $\rho A$, and

$$
\rho\ge1+\frac{1}{2t+2},\qquad A^h\le2^h\prod_{i\le h}q_i\le2^{2t}.\tag{5.2}
$$

The algorithm tries all orders $h=1,\ldots,t$. For the order just described, form the system in $c_1,\ldots,c_h$

$$
\sum_{k=1}^h c_k z_{J+s+k}=-z_{J+s},\qquad 0\le s<h.\tag{5.3}
$$

If only the first $h$ terms were kept, the solution $c^*$ would be the integer coefficients of $1+\sum_{k=1}^h c^*_k u^k=\prod_{i\le h}(1-q_i u)$. We verify that the exact solution of (5.3) rounds to $c^*$.

Write $\lambda_i=1/q_i$, $V_{s,i}=\lambda_i^s$ for $0\le s<h$, and let $L$ denote the matrix for the retained terms. Then $L=V\operatorname{diag}(p_i^{-1}\lambda_i^{J+1})V^{\mathsf T}$. In the maximum absolute row-sum norm, $\|V^{-1}\|_\infty\le(2A^2)^{h-1}$. Indeed its rows are the coefficients of the Lagrange polynomials at nodes $\lambda_i$. Each numerator has sum of absolute coefficients at most $2^{h-1}$ and the nodes are at least $A^{-2}$ apart. Transposition costs at most a factor $h$, and $p_i\le A$. Thus

$$
\|L^{-1}\|_\infty\le h(2A^2)^{2(h-1)}A^{J+2}.\tag{5.4}
$$

The discarded terms perturb each matrix entry and each entry of the right side by at most $E=2^t(\rho A)^{-J}$. From (5.2) and (5.4),

$$
U_1:=\|L^{-1}\|_\infty E\le 2^{14t}\rho^{-J}\le 2^{-10t}.\tag{5.5}
$$

For the first inequality use $A^{4h-2}\le2^{8t}$ and $h\le t$. For the second, $\log_2(1+v)\ge v$ for $0\le v\le1$, so $J\log_2\rho\ge24(t+2)$.
The perturbed matrix has inverse norm at most $2\|L^{-1}\|_\infty$, by the geometric series since $hU_1<1/2$. Also $1+\|c^*\|_1=\prod_{i\le h}(1+q_i)\le2^{2t}$. Substituting $c^*$ into the perturbed equations therefore bounds the solution error in maximum norm by $2U_1(1+\|c^*\|_1)<1/2$. This proves the rounding claim.

For each nonsingular order solve (5.3) over the rationals, round the coefficients, and find the integer roots of $u^h+c_1u^{h-1}+\cdots+c_h$ using these rounded values. Keep roots $d>1$ with $d\mid w$ and $\gcd(d,w/d)=1$. Any such root is a product of full components. At the correct order the roots include $q$, so the least retained root over all orders is exactly $q$. Recover its prime base $p$ by testing integer roots and taking the largest $a$ for which $q=p^a$. Divide $q$ out of $w$ and divide each stored sum by $\sigma(q^j)=(p q^j-1)/(p-1)$. Multiplicativity gives all the sums for the new residual.

There are at most $t$ iterations. The original powers and divisor sums have $O(t^3)$ bits. Exact elimination takes polynomial bit time, since clearing denominators and bounding determinants gives polynomial bit length even for the solutions at incorrect orders. Integer roots of the resulting polynomials can be found in deterministic polynomial time by rational polynomial factorization [8, §3]. □

*Conclusion of Theorem 1.1.* Recover each divisor sum in Proposition 5.1 by binary search. A power of $N$ in the proposition has $O(t^3)$ bits, so the construction uses $O(t^4)$ abundance queries in total, each of $O(t^6)$ bits. In the reverse direction a factorization gives $\sigma(N)=\prod_{p^a\parallel N}(p^{a+1}-1)/(p-1)$ in polynomial time, and comparison with $2N$ decides abundance. The factorization of $1$ is empty. □

## 6. Adjacent thresholds for a semiprime

For a product $N=pq$ of two distinct primes, $\sigma(N)=N+1+p+q$, so the exact divisor sum gives the factors as the roots of a quadratic. Take the primes

$$
p=2763165957031271647,\qquad q=4717019342791870349 .\tag{6.1}
$$

For this $124$-bit input use one list (3.1) with $(S,\epsilon,D)=(2^{15},1/124,2^{-136})$. Reserve the least eligible prime at each level, starting with the finest. For ordinary abundance one can start the product near $2$ with a power of two. Multiply $R_0$ by $I(2^e)=2-2^{-e}$ using the largest $e$ that leaves it below $2$, then adjoin $r/(r-1)$ for unused primes in $[S,2S]$ in increasing order until the first crossing. Apply (2.5) to the levels in coarse-to-fine order and cap the remaining limiting factors as in Section 4, counting all the odd primes in $s$. At the two thresholds $(p+1)(q+1)$ and $(p+1)(q+1)+1$, nine of the $125$ exponent choices differ. The queries have $14{,}890$ and $14{,}874$ bits, respectively. Using the displayed factors of $N$ to evaluate the two Euler products gives an abundant first query and a deficient second one.

The construction leaves a specific decision problem. Given $n$ and the factored multiplier $m$ of Lemma 2.1, can one decide $I(mn)>2$ in deterministic polynomial bit time? An algorithm on this family would give an unconditional deterministic polynomial-time algorithm for complete integer factorization.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

[1] E. Bach, G. Miller and J. Shallit, [Sums of divisors, perfect numbers and factoring](https://doi.org/10.1137/0215083), *SIAM Journal on Computing* **15** (1986), 1143–1154.

[2] F. Morain, G. Renault and B. Smith, [Deterministic factoring with oracles](https://doi.org/10.1007/s00200-021-00521-8), *Applicable Algebra in Engineering, Communication and Computing* **34** (2023), 663–690.

[3] J. M. Shunia, *Deterministic integer factorization from divisor sums of powers*, companion manuscript (2026).

[4] D. E. Iannucci, [On the smallest abundant number not divisible by the first $k$ primes](https://doi.org/10.36045/bbms/1113318127), *Bulletin of the Belgian Mathematical Society – Simon Stevin* **12** (2005), 39–44.

[5] J. Zelinsky, [On the small prime factors of a non-deficient number](https://math.colgate.edu/~integers/x13/x13.pdf), *Integers* **23** (2023), A13.

[6] R. C. Baker, G. Harman and J. Pintz, [The difference between consecutive primes, II](https://doi.org/10.1112/plms/83.3.532), *Proceedings of the London Mathematical Society* (3) **83** (2001), 532–562.

[7] J. B. Rosser and L. Schoenfeld, [Approximate formulas for some functions of prime numbers](https://doi.org/10.1215/ijm/1255631807), *Illinois Journal of Mathematics* **6** (1962), 64–94.

[8] A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, [Factoring polynomials with rational coefficients](https://doi.org/10.1007/BF01457454), *Mathematische Annalen* **261** (1982), 515–534.
