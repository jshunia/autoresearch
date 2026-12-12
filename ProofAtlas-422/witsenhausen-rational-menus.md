# Rational menus and optimal policies for Witsenhausen's counterexample

**Joseph M. Shunia**

Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

December 12, 2026

## Abstract

We give an optimal pair of controls and the exact minimum cost in Witsenhausen's scalar Gaussian problem for every positive effort weight and every source variance. We approximate the first controller's signal by offering a finite menu of rational levels and fees. Comparisons at rational inputs select a sequence of signals whose almost sure limit, paired with its posterior mean, attains the minimum. For a nondegenerate source, restricting the signal to $N$ levels increases the optimal cost by order $N^{-2}$. We also give a finite search with two-sided cost bounds. It approximates the decoder by a series with bounded coefficients, so that one cost estimate applies to every completion of a finite coefficient prefix.

**2020 Mathematics Subject Classification:** 93E20 (primary), 93A14, 93E10 (secondary).

**Keywords:** Witsenhausen's counterexample, decentralized control, Gaussian estimation, quantization.

## 1. Introduction

Suppose the first controller can send just two signals, $-4$ and $4$. It sees a sample $x$ from $N(0,25)$ and pays $(t-x)^2/25$ to send $t$. Sending the nearer signal costs, on average,

$$
\frac{1}{25}\mathbb{E}\big[(|X|-4)^2\big]=\frac{41-40\sqrt{2/\pi}}{25}.
$$

The second controller sees the signal plus independent standard normal noise. If it guesses the signal by the sign of its observation, its mean squared error is $64\Phi(-4)$, where $\Phi$ is the standard normal distribution function. The sum is less than $0.39$, using $\Phi(-4)\le\phi(4)/4$ for the standard normal density $\phi$. Every affine signal $sX/5+b$, even with the best decoder, costs at least

$$
(1-s/5)^2+\frac{s^2}{1+s^2}\ \ge\ \frac12 .
$$

Gaussian regression gives the second term. For $s\le1$ use the first term for the bound, and for $s\ge1$ use the second.

This is the signaling effect in Witsenhausen's counterexample [1]. The first controller can improve the observation by moving the state farther. How should it choose among more than two signals? How much does it lose by using only finitely many?

Let $X\sim N(0,\sigma^2)$ and $Z\sim N(0,1)$ be independent. Write $T(x)=x+u_1(x)$ for the state after the first action and $-d(y)=u_2(y)$ for the second action. The observation is $Y=T(X)+Z$. With $k>0$ set

$$
J(T,d)=\mathbb{E}\left[k(T(X)-X)^2+(T(X)-d(Y))^2\right],
 \qquad V=\inf_{T,d}J(T,d).\tag{1.1}
$$

Both functions range over real Borel maps, and infinite costs are allowed. ProofAtlas Problem 422 [2] asks for the two actions and the exact minimum. We use its coefficient $k$ in front of the square. Thus the example above has $k=1/25$, often written as $(0.2)^2$.

A *menu* is a finite set $L\subset\mathbb{Q}^2$. A pair $(t,b)\in L$ offers the signal $t$ for the price $k(t-x)^2+b$ at input $x$. Let $U_L(x)$ be the smallest signal among the cheapest offers, with $U_\varnothing=0$. The fee $b$ changes the choice of signal and does not enter (1.1). For a signal rule $T$, let $m_T$ denote its posterior mean given the observation, as in (2.1) below.

**Theorem 1.1.** Let $k,\sigma>0$. The following statements hold.

**1.** The minimum cost is

$$
V=\inf_{L\subset\mathbb{Q}^2,\ L\ \mathrm{finite}} J(U_L,m_{U_L}).\tag{1.2}
$$

The rational comparisons in Section 2 specify menus $L_{i_n}$ for which $T_*(x)=\liminf_n U_{L_{i_n}}(x)$ is finite everywhere. The optimal actions they give are

$$
\boxed{\quad u_1(x)=T_*(x)-x,\qquad u_2(y)=-m_{T_*}(y).\quad}
$$

**2.** Let $V_N$ be the infimum in (1.1) when $T$ takes at most $N$ values. There are $0<c\le C<\infty$, depending only on $k,\sigma$, such that for every $N\ge1$,

$$
cN^{-2}\le V_N-V\le C N^{-2}.\tag{1.3}
$$

The upper bound holds even for rational menus of at most $N$ offers.

**3.** A finite calculation at level $n\ge0$ gives a rational $v_n$, a rational menu with signal rule $T_n$, and a decoder $d_n$ satisfying

$$
|v_n-V|\le 2^{-n-4},\qquad 0\le J(T_n,d_n)-V\le 2^{-n-2}.\tag{1.4}
$$

The choices can be made so that $T_n$ converges off a countable set and in every finite $L^p$ of the source, $1\le p<\infty$, and $d_n$ converges locally uniformly. The pointwise lower limit of the signals and the limit decoder attain $V$.

For $\sigma=0$ both actions zero give the minimum zero.

The comparisons in part 1 can involve infinitely many scores. Part 3 uses rational enclosures of the parameters at finite precision. Its stopping rule controls the cost. Convergence of the policies needs no uniqueness assumption and has no prescribed rate in general. The Lean formalization [3] proves part 1 including the comparison with every Borel pair, the zero-variance case, and an abstract selection lemma used in part 3. The rate and the finite numerical bounds have written proofs below.

**Earlier and concurrent work.** Witsenhausen proved existence [1, Theorem 1]. Wu and Verdú [4, Section III and Theorems 1–2] reduced the problem to transport and estimation and obtained an analytic left inverse for an optimal encoder. Gnecco and Sanguineti [5] studied suboptimality bounds. Saldi, Yüksel and Linder [6, Theorem 12] proved convergence of finite-model costs. Zhu [7, Propositions 3.5, 4.1 and 4.9] studied the restriction to finitely supported laws, proved convergence of the optimal values and described weighted decision cells. A weak limit point of optimal finite laws is optimal. Selecting one limiting policy requires a further choice. Lu and Li [8, Theorem 1] determine the region of linear optimality.

At the parameters of our opening example, He [9, 10] gave two-sided bounds and specified an attaining pair by selecting a weak limit of grid laws. In concurrent work, Li and ChatGPT [11, Theorem 1.1] gave a construction for all positive parameters by approximating inverse thresholds. Their draft and our original coefficient tables both date from December 11, 2026. We make no claim of priority for selecting an optimal pair. Our construction prices the signals by their decoder risks. We quantify the gap in the finite-support approximation by bounding the price reduction from moving a signal. For the finite search we need no test of whether a proposed sequence of decoder coefficients comes from a probability law.

## 2. Selecting the signals by rational comparisons

We first allow $X$ to have any probability law $\mu$ on $\mathbb{R}$ with finite second moment. The noise remains independent and standard normal. Define

$$
m_T(y)=\frac{\int T(x)\phi(y-T(x))\,d\mu(x)}
                 {\int \phi(y-T(x))\,d\mu(x)} .\tag{2.1}
$$

For the two equally likely signals in the introduction, the likelihood ratio at $y$ is $e^{8y}$ in favor of $4$. Thus the best decoder for that menu is $4\tanh(4y)$.

**Lemma 2.1.** For every Borel $T$ the function $m_T$ is continuous and $J(T,m_T)\le J(T,d)$ for every Borel $d$. If $T_j\to T$ almost surely, then $m_{T_j}\to m_T$ locally uniformly and

$$
J(T,m_T)\le\liminf_j J(T_j,m_{T_j}).\tag{2.2}
$$

*Proof.* On each compact set of $y$ the functions $|t|^a\phi(y-t)$ for $a=0,1,2$ are bounded uniformly in $t\in\mathbb{R}$. The denominator in (2.1) is positive. For any $y_j\to y$, dominated convergence gives $m_{T_j}(y_j)\to m_T(y)$. Taking $T_j=T$ gives continuity. If uniform convergence failed on a compact interval, a subsequence of points witnessing failure would have a convergent subsequence there, a contradiction.

By Tonelli's theorem the second term of the cost is the integral in $y$ of

$$
\int (T(x)-d(y))^2\phi(y-T(x))\,d\mu(x).
$$

For each $y$ this is a finite quadratic in $d(y)$ with positive leading coefficient and minimizer $m_T(y)$. Finally apply the convergence above at $y_j=T_j(x)+z$ and use Fatou's lemma on the original pair $(X,Z)$. ∎

For a decoder $d$ write

$$
R_d(t)=\mathbb{E}\big[(t-d(t+Z))^2\big],\qquad f_d(x,t)=k(t-x)^2+R_d(t).\tag{2.3}
$$

Then $J(T,d)=\mathbb{E} f_d(X,T(X))$. The point of the fee in a menu is that $R_d(t)$ depends on the offered signal but is the same for every input.

**Lemma 2.2.** Formula (1.2) holds for every $\mu$ of finite second moment. Every menu gives a nondecreasing Borel signal rule.

*Proof.* For $x<x'$ compare the two winning offers with the result of swapping them. The fees cancel, leaving $2k(x'-x)(U_L(x')-U_L(x))\ge0$. This proves monotonicity.

Denote the right side of (1.2) by $v$. Feasibility gives $V\le v\le k\mathbb{E} X^2$. Fix a bounded continuous decoder $d$. Then $R_d$ is continuous by dominated convergence. On any finite $D\subset\mathbb{Q}$ containing zero choose rational fees satisfying $R_d(t)<b_t<R_d(t)+\epsilon$. For the resulting menu,

$$
f_d(x,U_L(x))\le \min_{t\in D} f_d(x,t)+\epsilon.
$$

Replacing $d$ by the posterior mean for this menu can only improve its expected cost. Let $\epsilon$ decrease to zero and let $D$ increase to $\mathbb{Q}$. The minima decrease to the infimum over $\mathbb{R}$ and are bounded by $kx^2+R_d(0)$. Thus $v\le J(T,d)$ for any Borel $T$.

Given any pair of finite cost, $T(X)$ is square integrable since $k>0$. By Lemma 2.1, so is $m_T(T(X)+Z)$. Clip $m_T$ to $[-j,j]$ and apply the preceding bound. The clipped estimates converge in $L^2$ at this observation, so $v\le J(T,m_T)\le J(T,d)$. For an infinite cost the inequality is immediate. ∎

### A prescribed sequence of menus

Fix enumerations $(L_i)_{i\ge0}$ of all menus and $(q_j,r_j)_{j\ge0}$ of $\mathbb{Q}^2$. Repetitions are harmless. For instance, at stage $h=1,2,\ldots$ use the reduced fractions with numerator of absolute value at most $h$ and positive denominator at most $h$. List their pairs lexicographically and all subsets of the list in binary order. The Lean proof uses the natural-number decoders for these countable types [3].

Put $U_i=U_{L_i}$ and $c_i=J(U_i,m_{U_i})$. Start with $S_0=\{0,1,\ldots\}$. At step $j$ let $A_j=\{i:U_i(q_j)\le r_j\}$ and put

$$
S_{j+1}=
 \begin{cases}
 S_j\cap A_j,& \inf_{i\in S_j\cap A_j}c_i=V,\\
 S_j\setminus A_j,&\text{otherwise}.
 \end{cases}
 \qquad
 i_n=\min\{i\in S_n:c_i<V+1/(n+1)\}.\tag{2.4}
$$

Use $+\infty$ for an empty infimum. The value in this test is the countable infimum in (1.2). Since the infimum of a union of two sets is the smaller infimum, every $S_j$ retains value $V$. Hence $i_n$ exists, and each rational comparison eventually has a constant answer along the chosen sequence.

*Proof of Theorem 1.1, part 1.* Suppose $\mu$ is atomless and gives positive mass to every open interval, as does a nondegenerate Gaussian. Write $B_n=U_{i_n}$. The effort bound gives

$$
\mathbb{E} B_n(X)^2\le D:=2\mathbb{E} X^2+2(V+1)/k .
$$

Monotonicity gives, for each $x$,

$$
-\sqrt{D/\Pr(X<x)}\le B_n(x)\le\sqrt{D/\Pr(X>x)}.
$$

Indeed a positive value at $x$ bounds all values to its right from below, and a negative one bounds those to its left from above.

The lower limit $T_*$ is therefore finite and nondecreasing. At rational $q$, a gap between the lower and upper limits of $B_n(q)$ would contain a rational $r$, contradicting the eventual decision at $(q,r)$. Thus $B_n(q)\to T_*(q)$. For rational $q>x$, $\limsup_n B_n(x)\le T_*(q)$. Let $q$ decrease to $x$ at each continuity point of $T_*$. The exceptional set is countable, hence $\mu$-null. Lemma 2.1 gives

$$
V\le J(T_*,m_{T_*})\le\liminf_n c_{i_n}=V .
$$

∎

## 3. The cost of using only $N$ signals

Return to $X\sim N(0,\sigma^2)$ with $\sigma>0$. To compare $V_N$ with $V$, we need a curvature bound for the price in (2.3) that holds as the decoder varies.

**Lemma 3.1.** If $\|T(X)\|_2\le A$, then $|m_T(y)|\le 2|y|+A$. For any Borel decoder with $|d(y)|\le2|y|+A$, the risk $R_d$ is twice continuously differentiable and

$$
|R'_d(t)|+|R''_d(t)|\le C_A(1+t^2)\tag{3.1}
$$

for a constant independent of $d$. Put $H_d(x)=\min_t f_d(x,t)$. Every minimizing signal satisfies

$$
|t|\le2|x|+(2+A)/\sqrt k .\tag{3.2}
$$

The smallest minimizer is Borel and the minimizer is unique outside a countable set of inputs.

*Proof.* Write $W=(T(X)-y)^2$ and $w(s)=e^{-s/2}$. For an independent copy $W'$ we have $(W-W')(w(W)-w(W'))\le0$. Taking expectations shows that $\mathbb{E}[Ww(W)]/\mathbb{E} w(W)\le\mathbb{E} W$. The left side is the posterior second moment about $y$. Its square root bounds $|m_T(y)-y|$ and is at most $|y|+A$.

Differentiate $\int(t-d(y))^2\phi(y-t)\,dy$ at fixed $y$. With $z=y-t$ and $a=t-d(y)$, the two derivatives of the integrand are

$$
(2a+za^2)\phi(z),\qquad
 \big(2+4za+(z^2-1)a^2\big)\phi(z).
$$

On compact $t$-intervals a polynomial times a Gaussian in $y$ dominates both expressions. Now $|a|\le3|t|+2|z|+A$, which proves (3.1).

Coercivity gives a nonempty compact set of minimizers. Testing $t=0$ gives $H_d(x)\le kx^2+(2+A)^2$, hence (3.2). The same interchange argument as in Lemma 2.2 orders every minimizer at $x$ below or equal to every minimizer at $x'>x$. The smallest selection is therefore nondecreasing. At a tie the open interval between the extreme minimizers contains a rational. Such intervals are disjoint for distinct inputs. ∎

*Proof of Theorem 1.1, part 2.* For any pair of cost at most $k\sigma^2+1$, we have $\|T(X)\|_2\le A:=\sigma+\sqrt{\sigma^2+1/k}$. Replace the decoder by $d=m_T$. For this fixed decoder the best first controller costs $\mathbb{E} H_d(X)$ by Lemma 3.1. Consequently

$$
J(T,d)-V\ \ge\ \mathbb{E}\big[f_d(X,T(X))-H_d(X)\big].\tag{3.3}
$$

*Lower bound.* On $|x|\le2\sigma$, $|t|\le 2A+1$, choose $D\ge1$ bounding both $|\partial_t f_d|$ and $|\partial_t^2 f_d|$ uniformly in these decoders. For $|t|\le2A$, moving from $t$ to $t-\partial_t f_d(x,t)/D$ stays in the larger interval. Taylor's inequality gives

$$
f_d(x,t)-H_d(x)\ge
 \frac{|\partial_t f_d(x,t)|^2}{2D}
 =\frac{2k^2}{D}|x-a_d(t)|^2,\qquad
 a_d(t)=t+\frac{R'_d(t)}{2k}.\tag{3.4}
$$

Thus each signal can have small excess price only near one input. The event $|X|\le2\sigma$, $|T(X)|\le2A$ has probability at least $1/2$ by the two second-moment bounds. If $T$ uses at most $N$ signals, remove from this event the inputs within $\sigma/(4N)$ of any of the at most $N$ numbers $a_d(t)$. The removed probability is at most $1/(2\sqrt{2\pi})<1/4$ by the Gaussian density bound. Integrating (3.4) on what remains proves $J(T,d)-V\ge k^2\sigma^2/(32DN^2)$. For pairs above the original cutoff the gap already exceeds one, since $V\le k\sigma^2$.

*Upper bound.* Fix an optimal pair from part 1. With $d=m_{T_*}$, $T_*(x)$ minimizes $f_d(x,\cdot)$ almost surely by (3.3), so $\partial_t f_d(x,T_*(x))=0$ there. Put $m=\lfloor(N+1)/2\rfloor$. Round the magnitude of $t$ toward zero in the coordinate $|t|/(1+|t|)$, using mesh $1/m$. More explicitly,

$$
j=\left\lfloor\frac{m|t|}{1+|t|}\right\rfloor,\qquad
 q(t)=\operatorname{sgn}(t)\frac{j}{m-j}.
$$

There are $2m-1\le N$ rational levels. Since the inverse coordinate $u/(1-u)$ has derivative $(1-u)^{-2}$,

$$
|q(t)|\le |t|,\qquad |q(t)-t|\le (1+|t|)^2/m .
$$

Taylor's theorem at $t=T_*(x)$ and (3.1) give

$$
f_d(x,q(t))-f_d(x,t)\le C_{k,\sigma}(1+|t|)^6/m^2 .
$$

The right side is integrable by (3.2) and Gaussian moments. For each of the rounded levels $s$ choose a rational fee between $R_d(s)$ and $R_d(s)+m^{-2}$. The winning offer has true price at most $f_d(x,q(t))+m^{-2}$. Integrate and replace $d$ by the menu's posterior mean. Since $m\ge N/2$, this proves the asserted bound. ∎

In particular, no finite menu attains the value for positive variance. The upper bound used the risk of an optimal decoder to price its levels. We next construct menus with certified error using only the parameters.

## 4. A cube of decoders

A posterior mean is a ratio of two Gaussian integrals. Its numerator and denominator are related by differentiation, so one sequence of coefficients suffices. The useful feature of this representation is that we can vary the coefficients independently.

For $c\in[-1,1]^{\{0,1,\ldots\}}$ put

$$
A_c(y)=\sum_{j=0}^\infty c_j\frac{y^j}{\sqrt{j!}},\qquad
 \ell(y)=e^{-2\sigma|y|-2\sigma^2},\qquad B(y)=2|y|+2\sigma .\tag{4.1}
$$

Write $\operatorname{clip}_b$ for projection onto $[-b,b]$ and define

$$
d_c(y)=\operatorname{clip}_{B(y)}
 \left(\frac{A'_c(y)}{\max\{A_c(y),\ell(y)\}}\right),
 \qquad F(c)=\mathbb{E} H_{d_c}(X).\tag{4.2}
$$

**Lemma 4.1.** The function $F$ is continuous in the product topology and $\min_c F(c)=V$. Every optimal pair agrees almost surely with $d_c$ and its smallest minimizing signal rule for some minimizing $c$.

*Proof.* Suppose $J(T,d)\le k\sigma^2$. Writing $U=T(X)$ gives $\|U\|_2\le2\sigma$. Set

$$
c_j=\mathbb{E}\left[e^{-U^2/2}\frac{U^j}{\sqrt{j!}}\right].
$$

The absolute value of the integrand is at most one since $U^{2j}/j!\le e^{U^2}$. The absolute majorants of the series and its derivatives converge uniformly on compact intervals. Termwise integration and differentiation give

$$
A_c(y)=\mathbb{E} e^{yU-U^2/2},\qquad
 A'_c(y)=\mathbb{E}[U e^{yU-U^2/2}].
$$

Thus $A'_c(y)/A_c(y)$ is $m_T(y)$. Jensen's inequality gives $A_c(y)\ge \exp(y\mathbb{E} U-\mathbb{E} U^2/2)\ge\ell(y)$. Lemma 3.1 gives $|m_T(y)|\le B(y)$. Thus neither the denominator bound nor the projection changes this posterior mean.

For any other $c$, formula (4.2) still gives a continuous decoder with the same growth bound. In particular $F(c)$ is the cost of an admissible pair by Lemma 3.1. Conversely an optimal pair can first replace its decoder by its posterior mean and then minimize the price pointwise. Neither replacement raises the cost. The strict quadratic minimum in Lemma 2.1 forces equality of the decoders almost everywhere for the observation law. This law has everywhere positive density. Equality of the first rules holds almost surely for the source by the countable tie set.

Finally, coordinatewise convergence gives locally uniform convergence of $A_c,A'_c$ and $d_c$. It also gives locally uniform convergence of $R_{d_c}$ by truncating $Z$ and using $|t-d_c(t+Z)|\le3|t|+2|Z|+2\sigma$ on the tails. For fixed $x$ all minimizers lie in the same compact interval by (3.2). Hence the minima converge. The bound $H_{d_c}(x)\le kx^2+4(1+\sigma)^2$ proves continuity of $F$ by dominated convergence. ∎

## 5. Prices from finitely many coefficients

We give the scales explicitly so that the lower bound on $V$ can be computed without any information about an optimizer. There is considerable slack in them. Choose an integer

$$
b\ge\max\{2,\sigma,k,2(1+\sigma)/\sqrt k\}.
$$

At level $n\ge0$ put

$$
\begin{gathered}
 m=n+10b+20,\quad h=2^{-m},\quad r=\lceil4\sqrt m\rceil,\quad
 L=4br,\\
 M=2^{8L^2},\qquad D=64L^2,\qquad \delta=2^{-D},
 \qquad \epsilon_n=2^{-n-4}.
 \end{gathered}\tag{5.1}
$$

Here $L$ bounds the observations retained in the calculation.

Write $c_j=-1+2\sum_{p\ge1}\omega_{jp}2^{-p}$ with bits $\omega_{jp}\in\{0,1\}$. Either expansion is allowed at a dyadic boundary. Order the bits by increasing $(\max(j,p),j,p)$ lexicographically. A word $Q$ at level $n$ specifies the bits $0\le j\le D$, $1\le p\le D$. These words are prefixes in the given order. Write $a=a(Q)$ for the midpoints of the specified coefficient intervals, each of length $2\delta$, with all further coefficients zero. Thus $A_a$ is a polynomial. A completion of $Q$ is any $c$ having an expansion beginning with $Q$.

### The finite calculation

Divide $[-r,r]$ into cells of length $\delta$ with midpoints $z_i$ and standard normal masses $p_i$. Use this grid for both the noise $Z$ and the standardized source $X/\sigma$. Let $\mathcal D=\delta\mathbb Z\cap[-3br,3br]$. For each $t\in\mathcal D$ compute a rational fee $\beta_Q(t)$ within $h$ of

$$
\sum_i p_i\big(t-d_a(t+z_i)\big)^2 .\tag{5.2}
$$

Let $T_Q$ be the signal rule for the menu of all $(t,\beta_Q(t))$ and let $P_Q(x)$ be its winning price. Compute $q_n(Q)$ within $h$ of

$$
\sum_i p_i P_Q(\sigma z_i),\qquad
 P_Q(x)=\min_{t\in\mathcal D}\{k(t-x)^2+\beta_Q(t)\}.\tag{5.3}
$$

The masses in both sums retain their original normalization.

These are finite operations on approximations to $k,\sigma$. Given convergent rational enclosures, first choose $b$ using strict upper bounds and a positive lower bound on $k$. Evaluate each sum by rational interval arithmetic, doubling precision until its width is below $h$, and use the midpoint. Enclose minima and maxima by applying the operation to the lower and upper endpoints separately. Thus even a tie requires no equality test on real parameters. Denominators in (4.2) are bounded away from zero on the grid. To compute Gaussian masses, integrate the exponential series on each cell. On an argument interval of magnitude at most $A$, once the first omitted index exceeds $2A$, twice its term at $A$ bounds the absolute remainder. The integrated bound gains a factor equal to the cell length. Square roots can be enclosed by bisection and $\pi$ by the alternating arctangent series in Machin's formula. These prescriptions terminate at every fixed level.

**Proposition 5.1.** For every completion $c$ of $Q$,

$$
|q_n(Q)-F(c)|\le\epsilon_n,\qquad
 |q_n(Q)-J(T_Q,d_c)|\le\epsilon_n.\tag{5.4}
$$

In particular these estimates hold for $c=a(Q)$. For $|x|\le\sigma r$,

$$
0\le f_{d_c}(x,T_Q(x))-H_{d_c}(x)\le6h.\tag{5.5}
$$

*Proof.* *Series estimates.* On $[-L,L]$ the absolute majorants for $A_c,A'_c,A''_c$ are at most

$$
\sum_{j\ge0}\frac{(2L)^j}{\sqrt{j!}}
 \le\sqrt2\,e^{4L^2}\le M .
$$

Use $j,j(j-1)\le2^j$, $L\ge1$ and Cauchy–Schwarz with one factor $2^{-j/2}$. For $j>D$, the bound $j!\ge(j/e)^j$ gives $L^j/\sqrt{j!}\le4^{-j}$ and $j4^{-j}\le2^{-j}$. The tails for the function and first derivative are therefore at most $\delta$. Rounding the remaining coefficients adds at most $M\delta$ to each.

The denominator in (4.2) is at least $e^{-4L^2}\ge M^{-1}$ and is $M$-Lipschitz on this interval. For two such ratios the change is bounded by $M$ times the numerator change plus $M^3$ times the denominator change. Projection adds at most $2|y-y'|$ when the interval of projection moves. Consequently

$$
\operatorname{Lip}_{[-L,L]} d_c\le M^5,\qquad
 \sup_{|y|\le L}|d_c(y)-d_a(y)|\le M^5\delta .\tag{5.6}
$$

Indeed the first bound uses $M^2+M^4+2\le M^5$, and the second uses $2M(M+M^3)\le M^5$.

*Comparison with grid prices.* Take $|x|\le\sigma r$, $|t|\le3br$, $|z|\le r$. Round $t$ to any $t'\in\mathcal D$ within $\delta$ and $z$ to its cell midpoint. All observation arguments have absolute value at most $L$ and both decoder values have magnitude at most $4L$. The change of the squared residual, including replacement of $c$ by $a$, is at most $10L(\delta+3M^5\delta)$ by (5.6). The effort term changes by at most $8L^3\delta$, even if $x/\sigma$ is also replaced by its cell midpoint. Together these errors are at most

$$
50 L^3 M^5\delta=50 L^3 2^{-24L^2}\le h,
$$

since $L^2\ge m$ and $L\ge2$.

The omitted noise contributes at most

$$
\mathbb{E}\big[(5L+2|Z|)^2\mathbf1_{\{|Z|>r\}}\big]
 \le\sqrt2(5L+2\sqrt[4]{3})^2e^{-r^2/4}
 \le100L^2 e^{-r^2/4}.
$$

Here we used Cauchy–Schwarz, $\mathbb{E} Z^4=3$ and $\Pr(|Z|>r)\le2e^{-r^2/2}$. Similarly the contribution of $kX^2+4(1+\sigma)^2$ on $|X|>\sigma r$ is at most $40 b^3 e^{-r^2/4}$. Each bound is at most $h$. Indeed $m\ge40$, $L\le20b\sqrt m\le2m^{3/2}$, and $1600m^{9/2}e^{-4m}\le2^{-m}$ at $m=40$ with decreasing ratio thereafter.

Adding the error in (5.2) proves

$$
|f_{d_c}(x,t)-k(t'-x)^2-\beta_Q(t')|\le3h .\tag{5.7}
$$

In particular $|R_{d_c}(t')-\beta_Q(t')|\le3h$ at every grid point. This last estimate is independent of $x$.

*Taking minima.* On $|x|\le\sigma r$ a true minimizing signal has magnitude at most $2\sigma r+2(1+\sigma)/\sqrt k\le3br$ by (3.2). Round such a minimizer in (5.7) to obtain $P_Q(x)\le H_{d_c}(x)+3h$. Conversely the actual signal $T_Q(x)$ has true price within $3h$ of $P_Q(x)$ and at least $H_{d_c}(x)$. This gives (5.5) and bounds both the minimum and the chosen price within $3h$ of $P_Q(x)$.

Replacing $x/\sigma$ by its midpoint changes $P_Q(x)$ by at most $h$ by the effort estimate, uniformly over the offers. Off the source grid the offer at zero and the fee estimate give

$$
H_{d_c}(x)\le f_{d_c}(x,T_Q(x))
 \le kx^2+4(1+\sigma)^2+6h .
$$

Thus the omitted source contribution is at most $7h$. Including the last rounding in (5.3), the total error is at most $3h+h+7h+h=12h\le\epsilon_n$ in both estimates. ∎

## 6. Keeping one sequence of near minimizers

A new minimization at each precision could alternate between two different optimal policies. We retain the earlier comparisons. Let $v_n=\min_Q q_n(Q)$ and keep a word $Q$ at level $n$ precisely when

$$
q_i(Q|_i)\le v_i+2\epsilon_i\qquad (0\le i\le n),\tag{6.1}
$$

where $Q|_i$ denotes its level-$i$ prefix. Choose the lexicographically first remaining word $Q_n$, with zero before one. Set $T_n=T_{Q_n}$ and $d_n=d_{a(Q_n)}$.

*Proof of Theorem 1.1, part 3.* Apply Proposition 5.1 first to a word containing a minimizer of $F$ and then to a word of least score. This gives $|v_n-V|\le\epsilon_n$. Every expansion of every minimizing coefficient sequence passes all the tests, so $Q_n$ exists. For any surviving $Q$ and any completion $c$,

$$
V\le F(c)\le J(T_Q,d_c)\le q_n(Q)+\epsilon_n
 \le v_n+3\epsilon_n\le V+4\epsilon_n.
$$

This proves (1.4) and gives the absolutely convergent series $V=v_0+\sum_{n\ge0}(v_{n+1}-v_n)$.

The level-$n$ prefix of $Q_{n+1}$ passed every level through $n$. It is therefore at least $Q_n$ in lexicographic order. At any fixed level the prefixes are nondecreasing in a finite ordered set and must stabilize. The stable prefixes determine an infinite array and hence a sequence $c^*$ with $a(Q_n)\to c^*$ coordinatewise. This is the selection argument formalized in [3]. Lemma 4.1 gives $F(c^*)=V$ and locally uniform convergence $d_n\to d_{c^*}$.

The offer at zero bounds the selected signals everywhere by

$$
|T_n(x)|\le 2|x|+\frac{2(1+\sigma)+\sqrt{6h}}{\sqrt k}.
$$

For fixed $x$, eventually $|x|\le\sigma r$. By (5.5) and locally uniform convergence of the risks, every limit point of $T_n(x)$ minimizes $f_{d_{c^*}}(x,\cdot)$. In particular the finite lower limit does. By Lemma 3.1 there is convergence except at a countable set. The common growth bound and Gaussian moments give the $L^p$ assertions. Averaging the limiting minimum gives $F(c^*)=V$. Finally, for zero source variance the two zero actions give cost zero, which is optimal by nonnegativity. ∎

The same argument describes all optimal pairs up to null sets. Take the successive prefixes of any infinite array passing (6.1) at every level. Its cost under $F$ is within $4\epsilon_n$ of $V$ for every $n$, hence equals $V$. Conversely every optimal pair is represented in this way by Lemma 4.1. The array selected above is the first such infinite array. Indeed at every fixed depth its prefix precedes or equals that of any infinite survivor.

For fixed $k,\sigma$ there are $2^{D(D+1)}=2^{O_{k,\sigma}((n+1)^2)}$ words at level $n$ and $2^{O_{k,\sigma}(n+1)}$ entries in each one-dimensional grid. The construction gives a stopping rule for cost even when the first surviving prefixes take much longer to settle.

## 7. When the cost controls the signal

For one choice of parameters the cost bound also gives a rate of convergence to a particular signal. This example lies in the linear region of Lu and Li [8]. We give a direct estimate against arbitrary competing rules.

**Proposition 7.1.** Let $k=4$ and $\sigma=17/16$. The optimal signal and decoder are $T_0^{\mathrm{lin}}(x)=16x/17$ and $d_0^{\mathrm{lin}}(y)=y/2$, up to null sets. For every pair of finite cost,

$$
J(T,d)\ge\frac{33}{64}+
 \left(\frac{17}{4}-(1+1/\sqrt2)^2\right)
 \mathbb{E}\big[(T(X)-16X/17)^2\big] .\tag{7.1}
$$

*Proof.* Write $A=16X/17$, a standard normal variable, and $\Delta=T(X)-A$. At the stated pair the effort costs $1/64$ and the residual $(A-Z)/2$ costs $1/2$. Keeping the decoder $y/2$ and completing the square gives

$$
J(T,d_0^{\mathrm{lin}})=\frac{33}{64}+\frac{17}{4}\mathbb{E}\Delta^2.
$$

The most one can save by changing the decoder is $\|\mathbb{E}[T(X)-Y/2\mid Y]\|_2^2$ by orthogonal projection.

Let $P$ and $P_0$ denote the laws of $(X,Y)$ for signals $T(X)$ and $A$, respectively. Conditional on $X$ the observation distributions are unit Gaussians with means differing by $\Delta$. Integrating the logarithm of their likelihood ratio gives $\E_P\log(dP/dP_0)=\mathbb{E}\Delta^2/2$. Under $P_0$, $A-Y/2$ is independent of $Y$ and has law $N(0,1/2)$. Thus for bounded Borel $g$,

$$
H=2g(Y)(A-Y/2)-g(Y)^2
 \quad\text{satisfies}\quad \E_{P_0}e^H=1.
$$

Jensen's inequality applied to $e^H dP_0/dP$ under $P$ gives $\E_P H\le\mathbb{E}\Delta^2/2$. Take $g(Y)$ to be successively larger symmetric truncations of $\E_P[A-Y/2\mid Y]$. The truncations converge in $L^2$, bounding the squared norm of this conditional mean by $\mathbb{E}\Delta^2/2$. Adding the conditional mean of $\Delta$ now gives

$$
\|\E_P[T(X)-Y/2\mid Y]\|_2\le(1+1/\sqrt2)\|\Delta\|_2 .
$$

This proves (7.1). Its positive coefficient forces the optimal signal, and the posterior mean forces the decoder. ∎

In particular, at these parameters the menus from Section 6 satisfy

$$
\|T_n(X)-16X/17\|_2
 \le \frac{2^{-n/2-1}}{\sqrt{17/4-(1+1/\sqrt2)^2}} .
$$

The general selection argument needs no such stability inequality.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. H. S. Witsenhausen, [*A counterexample in stochastic optimum control*](https://doi.org/10.1137/0306011), SIAM J. Control **6** (1968), 131–147.

2. ProofAtlas, [*Witsenhausen Counterexample: Optimal Strategy and Cost*](https://www.proofatlas.ai/open-problems/#problem-witsenhausen-counterexample-optimal-strategy-and-cost), Problem 422 in the November 12, 2026 edition, ranked 380 in the [December 5 edition](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json).

3. J. M. Shunia, *Lean formalization of rational menus and optimal policies for Witsenhausen's counterexample*, `jshunia/autoresearch`, commit `c4969fb` (2026). [Expanded answer](https://github.com/jshunia/autoresearch/blob/c4969fb7e2e380accc2d96b811c434cf1d479c56/ProofAtlas-422/lean/WitsenhausenCertificate.lean#L9), [optimality proof](https://github.com/jshunia/autoresearch/blob/c4969fb7e2e380accc2d96b811c434cf1d479c56/ProofAtlas-422/lean/WitsenhausenOptimal.lean#L75), [prefix selection](https://github.com/jshunia/autoresearch/blob/c4969fb7e2e380accc2d96b811c434cf1d479c56/ProofAtlas-422/lean/CertifiedPrefixSelection.lean#L98).

4. Y. Wu and S. Verdú, [*Witsenhausen's counterexample: A view from optimal transport theory*](https://doi.org/10.1109/CDC.2011.6160829), Proc. 50th IEEE Conf. Decision and Control and European Control Conf. (2011), 5732–5737.

5. G. Gnecco and M. Sanguineti, [*New insights into Witsenhausen's counterexample*](https://doi.org/10.1007/s11590-011-0339-6), Optim. Lett. **6** (2012), 1425–1446.

6. N. Saldi, S. Yüksel and T. Linder, [*Finite model approximations and asymptotic optimality of quantized policies in decentralized stochastic control*](https://arxiv.org/abs/1511.04657v2), arXiv:1511.04657v2 (2016).

7. Q. Zhu, [*From optimal transport to optimal quantization: A variational study of the Witsenhausen counterexample*](https://arxiv.org/abs/2609.18992v2), arXiv:2609.18992v2 (2026).

8. Y. Lu and T. Li, [*Linear optimality in the Witsenhausen's counterexample*](https://arxiv.org/abs/2610.25853v2), arXiv:2610.25853v2 (2026).

9. Z. He, [*Effective two-sided bounds and an attaining pair for the scalar Witsenhausen benchmark*](https://doi.org/10.5281/zenodo.24803503), Zenodo, December 4, 2026.

10. Z. He, [*Certified value approximation for the scalar Witsenhausen problem*](https://doi.org/10.5281/zenodo.25040082), Zenodo, December 10, 2026.

11. W. Li and ChatGPT (OpenAI), [*Inverse thresholds for Witsenhausen's counterexample*](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf), research draft, December 11, 2026. [Revised manuscript and Lean sources](https://github.com/VictorLiwentao/witsenhausen-counterexample/tree/f7f1daf22ebe6c677921c6910c137c94a61e05e4).
