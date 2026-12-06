# Arity and division depth in geometric quotient-term spectra

Joseph M. Shunia  
Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com)  
December 5, 2026

## Abstract

We determine when membership in the image of an integer-division term on powers of a fixed base is decidable. Each two-input term has recursive image, although the uniform membership problem for these terms is undecidable. With three inputs one fixed term can realize any computably enumerable subset of the powers together with zero. On dyadic inputs, two nested divisions are necessary and sufficient for a fixed term to have nonrecursive image. The proof encodes Diophantine witnesses in digits of a power modulo consecutive powers of its predecessor. Conversely, each sufficiently large output of a two-input term confines its exponent vectors to finitely many computable lines.

**2020 Mathematics Subject Classification:** 03D35 (primary), 11D72, 03D03 (secondary).  
**Keywords:** integer division, powers, Diophantine representation, computable enumerability.

## The membership question

The first two higher base-three digits of $16$ are two and one. These digits can be used as the operands in a test for the equation $w_1=2w_2$. Both $4$ and $16$ are powers of two, and the digit base is the predecessor of the first input. We show that letting the two input powers vary lets a single fixed expression check every possible certificate of any prescribed finite length.

A quotient term is built from natural constants, variables, addition, multiplication and integer division, where division by zero gives zero. For a fixed integer $b\ge2$, its geometric spectrum is its image on tuples of independently chosen powers of $b$, including $b^0$. Shunia proved that the number of outputs below a cutoff grows at most polylogarithmically [1]. An October 2026 research memorandum prepared for Shunia asked whether every such spectrum is recursive. Istrate, Prunescu and Shunia obtained one-variable undecidability in an expanded term language with unrestricted inputs and exponentiation gates [2]. Here the arity of the restricted language and the distinction between uniform decision and a single fixed term both matter.

**Theorem 1.1.** Membership is uniformly decidable on one power input. On two power inputs the spectrum of each fixed term is recursive, while membership at target one for a supplied term is undecidable, even at base two. For each computably enumerable set $S$ and each fixed $b\ge2$, a three-input term has spectrum $\{0\}\cup\{b^n:n\in S\}$. At base two, division depth two is the least depth allowing uniform undecidability or a fixed nonrecursive spectrum.

## Two powers supply arbitrary Diophantine witnesses

Represent a signed value by two ordinary term values $(a,c)$ denoting $a-c$. Addition and multiplication of pairs follow by expanding positive and negative terms. For naturals $a,c$ the term $\lfloor(a+1)/(c+1)\rfloor$ is positive exactly when $a\ge c$. The term $\lfloor1/(u+1)\rfloor$ detects zero; iterating it detects positivity. Thus we can test polynomial equality on signed pairs using only quotient-term gates. This permits verification of an equality without returning its signed operands as ordinary outputs.

For two power inputs $U,Y$, set $D=\lfloor U^2/(U+1)\rfloor=U-1$. Require $D\ge2$. At each of a fixed number of positions $1\le j\le h$, the pair
$$
 (\lfloor Y/D^j\rfloor,\ D\lfloor Y/D^{j+1}\rfloor)
$$
represents the ordinary $j$th base-$D$ digit of $Y$, with position zero the units. All divisors are ordinary term values. Outside the guard the quotient gates are still total. We claim that, as the two input exponents vary, these $h$ pairs can represent *every* tuple of $h$ natural numbers simultaneously.

Choose $U=b^s$ large enough that $D$ exceeds every requested digit. Take $s$ even if $b$ is odd, so that $D$ is odd or divisible by four. The powers of $1+D$ run through **every** residue congruent to one modulo $D$ in the ring modulo $D^{h+1}$. Indeed, for $p\mid D$ and $t>0$,
$$
 v_p((1+D)^t-1)=v_p(D)+v_p(t).
$$
To verify this, raising $1+z$ to an exponent coprime to $p$ preserves $v_p(z)>0$ by binomial expansion. Raising to $p$ increases it by exactly one when $p$ is odd, since all later terms have higher valuation. The same conclusion holds at two when $4\mid z$, by $(1+z)^2-1=z(2+z)$. Consequently $(1+D)^t\equiv1\bmod D^{h+1}$ exactly when $D^h\mid t$. The $D^h$ powers in one period all have residue one modulo $D$, and there are precisely $D^h$ such classes. In particular some $Y=U^t=b^{st}$ has residue $1+\sum_{j=1}^h w_jD^j$ for any $0\le w_j<D$. This proves surjectivity. The relation $Y=U^t$ is used to exhibit witnesses. For soundness, arbitrary power inputs produce nonnegative digits, which suffice for verifying a Diophantine equation.

For example $U=4$ gives $D=3$. To represent the pair $(2,1)$, ask for $Y\equiv1+2\cdot3+1\cdot9=16\bmod27$. Taking the independently allowed input $Y=16=4^2$ gives the digit pairs $(5,3)$ and $(1,0)$, with differences two and one. The ordinary input and quotient gates suffice throughout.

By Davis–Putnam–Robinson–Matiyasevich, the computably enumerable set $B=\{b^n:n\in S\}$ has a representation $X\in B\iff\exists w\in\mathbb N^h\ P(X,w)=0$ for a fixed integer polynomial $P$. On three inputs $(X,U,Y)$ form the guarded indicator of this equality from the digit pairs and multiply it by $X$. The input $U=1$ guarantees that zero occurs. Every positive output is a member of $B$. Every member of $B$ is an allowed input $X$ and has witnesses realized by the two other powers. Choosing a many-one complete $S$ and mapping $n\mapsto b^n$ proves completeness. Without a parameter input, the same construction tests $P(w)=0$ at target 1. Its effective compilation from any Diophantine instance proves uniform two-input undecidability, already at base two. [3]

## One free exponent

A unary quotient term, now evaluated on an ordinary natural variable $z$, is effectively eventually quasi-polynomial. This means that on each of finitely many residue classes it eventually agrees with a computable polynomial over the rationals, beyond an effective cutoff. Constants, the input, addition and multiplication have this property. For a quotient, first refine the classes so the two operands are polynomials $f,g$. If $g$ vanishes identically the answer is zero. Otherwise $g$ is eventually positive. Polynomial division gives $f/g=H+r/g$ with $r/g\to0$ (including $r=0$). The fractional part of $H(z)$ is constant on residue classes modulo a common denominator of its coefficients. Refine once more. When that part is positive, the floor of $f/g$ eventually agrees with $H$ less its fractional part. When that part is zero, the correction is zero or minus one according to the eventual sign of $r/g$. Rational polynomial estimates and root bounds make each cutoff effective. This is the one-variable Euclidean division principle for integer-valued quasi-polynomials. [4]

On the powers $z=b^t$, an algorithm tests the finite initial segment and follows the residues of $b^t$ modulo the period until they cycle. On an eventual constant branch the single value and occurrence of its residue class suffice. On a nonconstant branch solve the polynomial equation for the requested target by a root bound and finite search, checking that any candidate is a power on the correct branch. Finite intervals of exponents are explicitly enumerable. This proves uniform one-input decidability.

## A large output of a two-input term lies on a computable line

For any fixed term on power inputs $b^{e_1},\ldots,b^{e_k}$, one can compute a finite list of integer vectors $V$ and an integer $C\ge1$ such that each positive output $m$ satisfies
$$
 C^{-1} b^{v\cdot e}\le m\le C b^{v\cdot e}\quad\text{for some }v\in V.
$$
For a variable use its coordinate vector. For a positive constant use the zero vector and enlarge $C$ to contain the constant; zero contributes no positive case. For a positive sum choose its largest summand, losing at most a factor two. For a product use vector sums and multiply the error factors. For a positive integer quotient both operands are positive and their real ratio is at least one. The floor of this ratio lies between half the ratio and the ratio, so use vector differences and at most twice the product of the error factors. These operations give an effective bound even when the positive branch depends on the input.

For $k=2$ and $m>C$, the zero vector is impossible. For each remaining $v$ there are finitely many computable integers $j$ with $m/C\le b^j\le Cm$. Enumerate their exact comparisons with integers or rationals. On a line $v\cdot e=j$ its nonnegative integer solutions are empty, finite, or a ray $e=e_0+t w$ with $e_0,w\in\mathbb N^2$ and $t\ge0$, as seen by solving the linear Diophantine equation and intersecting with the quadrant. A finite segment is explicitly enumerable. On a ray each input becomes $b^{e_{0,i}} z^{w_i}$ with $z=b^t$. Substitution therefore yields a unary quotient term, whose membership test has just been proved effective. Check *actual* equality to $m$ on each line. The enclosing list of lines need only contain all possible witnesses.

This gives one uniform algorithm for all targets above the computable term-dependent $C$. For a fixed term and base, its remaining answers form a finite table. Hardwiring that table proves recursiveness of each particular spectrum. The uniform degree-two undecidability shows precisely why there is no effective procedure for obtaining these finite tables in general.

## Division depth

Suppose the numerator and denominator at every quotient gate contain only addition, multiplication, constants and the original inputs. The resulting condition that the output equal a given integer is effectively Presburger-definable on the exponent tuple. First expand everything *above* the quotient gates as a polynomial with nonnegative coefficients in quotient outputs, original inputs and constants. For target $m$ it suffices to know each argument clipped at $m+1$: clipping in this way commutes with nonnegative addition and multiplication after clipping their results (including the zero factor). The finitely many possible clipped values give finitely many tests $\lfloor F/G\rfloor\ge j$ for $1\le j\le m+1$. Each is equivalent to $G>0$ and $F\ge jG$. Original powers can be compared with the same finitely many thresholds.

After subtracting sides each comparison is a sign test for $\sum_i a_i b^{L_i(e)}$, with integer coefficients and nonnegative integral linear exponents. Partition the exponent space into finitely many regions specifying their weak order, and combine equal exponents on each. Choose an integer $K$ with $b^K>\sum_i|a_i|$. Split the sorted list into clusters at adjacent gaps greater than $K$, branching on the exact value $0,\ldots,K$ of every smaller gap. These conditions are linear in $e$. Within a cluster its weighted coefficient relative to its least exponent is a computable fixed integer. Discard zero clusters. The highest surviving cluster has absolute value at least $b^u$ for its least exponent $u$, while every term of a lower cluster has exponent less than $u-K$. Their total absolute value is less than $b^u$. Thus the sign is constant on each region. Presburger decision now tests whether there is an exponent tuple meeting the requested output condition. This is uniform in the base, the depth-one term, its arity and $m$.

The witness construction has division depth at most three. Supply $U=b^s$ as before and use $D=U+1$ instead. Choose $b=2$ for this depth bound, so $D$ is odd for $s\ge1$ and $U=-1+D$. By the valuation argument above, $U^2$ has order $D^h$ modulo $D^{h+1}$ since $U^2-1=D(D-2)$ and $D$ is odd. The even powers of $U$ therefore still reach every class congruent to one modulo $D$. At $U=1$ the digits are still nonnegative and can pass only for a genuine witness. A separate guard is unnecessary for soundness. Ensure zero occurs by adding a dummy witness digit required to equal 2; when $U=1$ all base-two digits are smaller than 2, and arbitrary tuples remain realizable at large $U$. If $P_+,P_-$ are the natural polynomial sides after expansion on the pairs, equality has the indicator
$$
 \left\lfloor\frac{1}{1+\lfloor P_+/(P_-+1)\rfloor+\lfloor P_-/(P_++1)\rfloor}\right\rfloor .
$$
Conjoin the dummy equality by multiplication. The digit divisions have depth one, the two inner comparison divisions depth two, and the outer zero test depth three. For uniform decision at target zero, one can omit the outer division entirely. Output the sum of the two inner quotients. It is zero exactly when both polynomial sides are equal. If a dummy equation is wanted, add the corresponding two inner quotients. This proves that division depth two is the exact uniform undecidability threshold already on two power inputs at base two. The result for depth one above allows arbitrary arity.

At depth two a fixed term can also have a nonrecursive spectrum. Put $E$ equal to the sum of the two inner quotients for the decoded equation $P(X,w)=0$. Use the three-input term $X(1+bXE)$. It returns $X$ on success. The second factor is one modulo $b$. It is greater than one and coprime to $b$ whenever $E>0$, so it cannot be a power of $b$. Thus on power targets the output $X(1+bXE)$ accepts exactly the prescribed encoded set. Other outputs may occur. This construction at base two proves that depth two is the first depth admitting a fixed nonrecursive spectrum as well. Division depth three gives the stronger exact-spectrum assertion with only the additional output zero.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. [J. M. Shunia, On Integer-Division Bases for the Kalmár Elementary Functions (2026), Theorem 14.](https://arxiv.org/abs/2610.09975)

2. [G. Istrate, M. Prunescu and J. M. Shunia, Undecidability, Chaos and Universality in Arithmetic Terms (2026), Section 2.](https://arxiv.org/abs/2606.09336)

3. [Yu. V. Matiyasevich, The Diophantineness of enumerable sets, Doklady Akademii Nauk SSSR 191 (1970), 279–282.](https://www.mathnet.ru/eng/dan35274)

4. [N. Li and S. Chen, On the Ring of Integer-valued Quasi-polynomials (2007), Section 3.](https://arxiv.org/abs/0706.4288)
