# Deterministic integer factorization from divisor sums of powers

**Joseph M. Shunia**  
Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com).  
November 22, 2026.

## Abstract

Let $n$ have $b$ binary digits. We recover its complete prime factorization deterministically from $2b$ ordinary divisor sums at consecutive powers of $n$. The exponents are quadratic in $b$, the queries are fixed in advance, and all computation outside the oracle takes polynomial bit time. After division by small primes the batch can be shortened to $O(b/\log b)$ queries of $O(b^3/\log^2 b)$ bits each. The Euler product gives a signed exponential sum whose first denominators are individual full prime powers. A gap among these denominators suppresses the remaining terms sufficiently to recover an integer recurrence by rounding. Thus ordinary divisor sums and complete integer factorization are equivalent under deterministic polynomial-time truth-table reductions.

**2020 Mathematics Subject Classification:** 11Y05 (primary), 11A25, 68Q15 (secondary).

**Keywords:** integer factorization, sum of divisors, truth-table reduction, exponential sums.

## 1. Divisor sums at consecutive powers

For $n=12$, the two full prime powers are $3$ and $4$. The ordinary divisor sum $\sigma(m)=\sum_{d\mid m}d$ records both of them in the sequence

$$
z_j=1-\frac{4\sigma(12^j)}{12^{j+1}}
=\frac{1}{3\cdot3^j}+\frac{1}{2\cdot4^j}-\frac{1}{6\cdot12^j}.\tag{1.1}
$$

If we kept the first two terms, the relation $z_j-7z_{j+1}+12z_{j+2}=0$ would hold because $(1-3t)(1-4t)=1-7t+12t^2$. Fitting two recurrence coefficients to the actual values $z_4,\ldots,z_7$ gives $-281328/40879$ and $475344/40879$. Rounding gives $-7$ and $12$. The integer roots of $u^2-7u+12$ recover $3$ and $4$. The question is how far out to sample so some recurrence can always be recovered, even when many factors are close together.

Bach, Miller and Shallit proved that the factorization of $n$ can be recovered in randomized polynomial time from the single value $\sigma(n)$ [1]. Morain, Renault and Smith obtained deterministic same-input results under conditions on the prime factors [2]. We allow queries at powers of the original input. All their exponents depend only on the input length.

**Theorem 1.1.** Let $n\ge2$, $b=\lfloor\log_2 n\rfloor+1$, and $J=48(b+2)^2$. Given $n$ and the $2b$ integers $\sigma(n^{J+s})$, $0\le s<2b$, one can compute every prime factor of $n$ with its multiplicity in deterministic polynomial bit time. Each oracle argument has $O(b^3)$ bits. Exact divisor sums and complete integer factorization are equivalent under deterministic polynomial-time truth-table reductions.

For squarefree $n$, the numerator $\prod_{p\mid n}(p^{j+1}-1)$ of the Euler product is a cyclic resultant of $\prod_{p\mid n}(t-p)$. Hillar and Levine studied recurrences and reconstruction for cyclic resultants [3]. Kedlaya recovered Weil polynomials from such data using their root-size constraints [4, §8]. For general $n$ the normalization below separates each prime $p$ from its full power $p^a$. The expansion can contain exponentially many terms. Only a group of its first denominators is needed, and a known Euler factor can then be removed from every original answer.

## 2. The first denominators of the Euler product

Let $x\ge2$ be a residual divisor of $n$ and suppose the current samples are $\sigma(x^j)$. Write $x=\prod_{i=1}^r q_i$, where $q_i=p_i^{a_i}$ are the full powers of its distinct prime divisors. Order them by size and set $q=q_1$. We have $r\le b$ and $x<2^b$. In this section $J\ge16b$.

**Lemma 2.1.** The integer $\Phi=\lfloor x^{J+1}/\sigma(x^J)\rfloor$ equals $\varphi(x)$. Consequently the known rationals $z_j=1-\Phi\sigma(x^j)/x^{j+1}$ satisfy

$$
z_j=1-\prod_{i=1}^r(1-p_i^{-1}q_i^{-j})
=\sum_{\varnothing\ne S\subseteq\{1,\ldots,r\}}
\frac{(-1)^{|S|+1}}{\prod_{i\in S}p_i}\left(\prod_{i\in S}q_i\right)^{-j}.\tag{2.1}
$$

*Proof.*

The Euler factors give $\varphi(x)\sigma(x^j)/x^{j+1}=\prod_i(1-p_i^{-1}q_i^{-j})$. At $j=J$ the product is at least $1-b\,2^{-J-1}$. The quotient $x^{J+1}/\sigma(x^J)$ exceeds $\varphi(x)$ by at most $2^b b\,2^{-J}<1$. Expanding the product proves the formula. ∎

Call $\prod_{i\in S}q_i$ a denominator and the coefficient multiplying its inverse $j$-th power its weight. The sum of absolute weights is at most $\prod_i(1+1/p_i)\le2^b$. A denominator involving at least two components is at least $3q$, since the second smallest component, when present, is at least $3$.

**Lemma 2.2.** There exist $q\le B\le2q$, $1\le h\le b$, and $\rho\ge1+1/(2b+2)$ such that the denominators at most $B$ are $q_1,\ldots,q_h$, all others are at least $\rho B$, and $B^h\le2^{2b}$.

*Proof.*

Insert the individual components of $[q,2q]$ between the endpoints of this interval. One of the at most $b+1$ gaps has length at least $q/(b+1)$. Take its left endpoint for $B$, and its right endpoint for $\rho B$. The choice $B\le2q$ gives the ratio claimed. All retained components are at least $B/2$, so $B^h\le2^h\prod_{i\le h}q_i\le2^h x\le2^{2b}$. ∎

## 3. Integer recovery from short recurrences

Suppose that $h$ initial components have been retained through $B$ and the remaining denominators are at least $\rho B$. The following estimate uses only this separation, the positivity of the retained singleton weights and $B^h\le2^{2b}$. In particular it will also apply to a longer interval in the last section.

**Lemma 3.1.** If $J\log_2\rho\ge24(b+2)$, the following rational system has a unique solution $\widehat c$ and rounding each entry to its nearest integer gives the coefficients $c_k$ of $P(t)=\prod_{i=1}^{h}(1-q_i t)=1+\sum_{k=1}^h c_k t^k$. The system is

$$
\sum_{k=1}^h \widehat c_k z_{J+s+k}=-z_{J+s},\qquad 0\le s<h.\tag{3.1}
$$

*Proof.*

Put $\lambda_i=1/q_i$, $w_i=1/p_i$, and $m_j=\sum_{i\le h}w_i\lambda_i^j$. For the moments $m_j$ alone, the equations hold with coefficients $c_k$, since $P(\lambda_i)=0$. The coefficient matrix for these equations is

$$
A=V\,\operatorname{diag}(w_i\lambda_i^{J+1})\,V^{\mathsf T},
\qquad V_{s,i}=\lambda_i^s,\quad 0\le s<h.\tag{3.2}
$$

We use the maximum absolute row-sum norm on matrices and the maximum norm on vectors. Each row of $V^{-1}$ consists of the coefficients of one Lagrange basis polynomial. Its numerator has coefficient sum in absolute value at most $2^{h-1}$. Distinct $\lambda_i$ differ by at least $B^{-2}$, so $\|V^{-1}\|_\infty\le(2B^2)^{h-1}$. Transposition costs a factor at most $h$, and $w_i\ge1/B$. Hence

$$
\|A^{-1}\|_\infty\le h(2B^2)^{2(h-1)}B^{J+2},
\qquad 1+\|c\|_1=\prod_{i\le h}(1+q_i)\le2^{2b}.\tag{3.3}
$$

Let $H$ and $v$ denote the actual matrix and right-hand side, and $v_0$ the right-hand side formed using $m_j$. Each entry of $H-A$ and $v-v_0$ has absolute value at most $T=2^b B^{-J}\rho^{-J}$. Since $B^{4(h-1)+2}\le B^{4h}\le2^{8b}$ and $h\le b$, the preceding bounds give

$$
U=\|A^{-1}\|_\infty T\le2^{14b}\rho^{-J}\le2^{-10b}.\tag{3.4}
$$

In particular $\|A^{-1}(H-A)\|_\infty\le hU<1/2$. The geometric series for the inverse gives $\|H^{-1}\|_\infty\le2\|A^{-1}\|_\infty$. Applying this to $H(\widehat c-c)=v-v_0-(H-A)c$ gives $\|\widehat c-c\|_\infty\le2U(1+h\,2^{2b})<1/2$. This proves the rounding assertion. ∎

## 4. Certifying a component and reusing every sample

The separation is used only in the proof. An algorithm can try every order $h$ in its known range. A wrong order may yield a nonsingular system and an integer root after rounding. The next test makes such trials safe.

**Lemma 4.1.** Let $y=z_J^{-1/J}$. Then $8q/9<y<9q/8$. An integer $d\ge2$ satisfying

$$
d\mid x,\qquad \gcd(d,x/d)=1,\qquad (4d)^J z_J\le 9^J\tag{4.1}
$$

is a full prime power of $x$. The smallest full prime power $q$ satisfies all three tests.

*Proof.*

In the product defining $z_J$, retaining the factor at $q$ gives the lower bound below, and the sum of all individual losses gives the upper bound.

$$
q^{-J-1}\le p_1^{-1}q^{-J}\le z_J\le bq^{-J}.\tag{4.2}
$$

Thus $q b^{-1/J}\le y\le q q^{1/J}$. Both $b^{1/J}$ and $q^{1/J}$ are at most $2^{1/16}<9/8$. The last test is $d\le9y/4$. Its threshold lies strictly between $2q$ and $3q$. The first two tests make $d$ a product of full components. A product of two or more of them is at least $3q$, and $q$ itself passes. ∎

*Proof of Theorem 1.1.*

Make all $2b$ queries before processing their answers. Start with $x=n$. On a residual $x>1$ compute the $2b$ moments using Lemma 2.1. For $h=1,\ldots,b$, skip a singular system and otherwise solve the system of Lemma 3.1 exactly over the rationals. Round its entries to integers $c'_k$ and find the integer roots of the monic polynomial $u^h+c'_1u^{h-1}+\cdots+c'_h$. Apply the three tests of Lemma 4.1 to each root in $[2,x]$.

The order supplied by Lemma 2.2 succeeds. Indeed $\log_2(1+v)\ge v$ for $0\le v\le1$, and $J/(2b+2)\ge24(b+2)$. At that order the reversed polynomial is $\prod_{i\le h}(u-q_i)$, so $q$ is one of its roots. Every accepted $d$ is genuine. Recover its prime base $p$ by finding the largest $a$ for which $d$ is an exact $a$-th power. Testing $1\le a\le\lfloor\log_2 d\rfloor$ by integer roots suffices. Record $p^a=d$, replace $x$ by $x/d$, and divide each stored answer by the integer

$$
\sigma(d^j)=\frac{p d^j-1}{p-1}.\tag{4.3}
$$

Coprimality guarantees that these are precisely the samples for the new residual. There are at most $b$ iterations. The case $n=1$ has the empty factorization.

Each index is $O(b^2)$, so every $n^j$ has $O(b^3)$ bits. The elementary bound $\sigma(m)\le m^2$ gives the same bit bound for each answer. All moment numerators and denominators have polynomial length. Clearing denominators and using determinant bounds gives polynomial bit sizes for rational elimination and for the coefficients of every rounded polynomial, including those at incorrect orders. Integer roots can be found by deterministic polynomial-time factorization over the rationals [5]. All the divisions, powers and integer root tests above also take polynomial bit time. Conversely the known full prime powers give $\sigma(n)=\prod_i(p_i q_i-1)/(p_i-1)$ in polynomial time. This proves both reductions. ∎

## 5. Shortening the query list

**Corollary 5.1.** There is a nonadaptive reduction using $O(b/\log(b+2))$ ordinary divisor sums on powers of the original integer. The exponents are $O((b/\log(b+2))^2)$ and each query argument has $O(b^3/\log^2(b+2))$ bits.

*Proof.*

Use Theorem 1.1 for $b<16$. Otherwise put $t=\lfloor\log_2 b\rfloor$, $H=\lceil b/t\rceil$, and choose the $2H$ consecutive exponents starting at

$$
J'=16b+32\left\lceil\frac{(b+2)(H+2)}{t}\right\rceil.\tag{5.1}
$$

Strip from $n$ all primes at most $b$ by trial division and divide their Euler factors out of the original answers. A nontrivial residual has at most $H$ components and its least component $q$ exceeds $b$. Every product of two components exceeds $q^2$ because the components are distinct. Partition $[\log_2 q,2\log_2 q]$ at the individual components on this logarithmic scale. Some gap has length at least $t/(H+1)$. If its endpoints are $\log_2 B$ and $\log_2(\rho B)$, then $B\le q^2$ and $B^h\le q^{2h}\le x^2\le2^{2b}$. Moreover $J'\log_2\rho\ge32(b+2)$.

Lemma 3.1 applies to the true order $h\le H$ on every residual. Even if some retained roots exceed the certificate threshold, the least root $q$ still passes. Trying all orders through $H$ completes recovery from the prescribed samples. The announced size bounds follow from $t=\Theta(\log b)$ and $H=\Theta(b/\log b)$. ∎

## 6. Two neighboring factors

Consider $n=ps$ with $p=10007$ and $s=10009$. At $j=1728$, the one-term fit proposes the nearest integer to

$
\frac{z_j}{z_{j+1}}=ps\,\frac{s^{j+1}+p^{j+1}-1}{s^{j+2}+p^{j+2}-1}.\tag{6.1}
$

Integer comparison puts this ratio between $10007.82$ and $10007.84$, so it rounds to $10008$ and fails divisibility. At order two the retained denominators are $p,s$ and the only other denominator is $ps$. Taking $B=s$ gives separation ratio $\rho=p$, and $j\log_2\rho$ exceeds $24(27+2)$ for this 27-bit input. Lemma 3.1 therefore recovers both factors. The small relative gap between the two primes affects the one-term fit while their product is far enough away for exact two-term recovery.

A polynomial-time evaluator for ordinary divisor sums on arbitrary binary inputs would therefore yield a deterministic polynomial-time factoring algorithm. Two smaller oracle questions remain. Can a constant number of powers with polynomial-length arguments suffice? Can a deterministic polynomial-time procedure recover every factor from the single original value $\sigma(n)$?

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. E. Bach, G. L. Miller and J. Shallit, *Sums of divisors, perfect numbers and factoring*, SIAM Journal on Computing 15 (1986), 1143–1154. [Source](https://doi.org/10.1137/0215083).

2. F. Morain, G. Renault and B. Smith, *Deterministic factoring with oracles*, Applicable Algebra in Engineering, Communication and Computing 34 (2023), 663–690. [Source](https://doi.org/10.1007/s00200-021-00521-8).

3. C. J. Hillar and L. Levine, *Polynomial recurrences and cyclic resultants*, arXiv:math/0411414. [Source](https://arxiv.org/abs/math/0411414).

4. K. S. Kedlaya, *Quantum computation of zeta functions of curves*, Computational Complexity 15 (2006), 1–19. [Source](https://arxiv.org/abs/math/0411623).

5. A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring polynomials with rational coefficients*, Mathematische Annalen 261 (1982), 515–534. [Source](https://doi.org/10.1007/BF01457454).
