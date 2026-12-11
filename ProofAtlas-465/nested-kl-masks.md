# Nested masks for Kazhdan–Lusztig polynomials

**Joseph M. Shunia**

Independent researcher, Ann Arbor, Michigan, United States. Email: [jshunia@gmail.com](mailto:jshunia@gmail.com).

December 11, 2026

## Abstract

We give a nonrecursive rule for selecting subexpressions of any reduced word in a Coxeter system. At each endpoint their defect enumerator is the ordinary Kazhdan–Lusztig polynomial. The test uses decreasing walks on the word and two finite systems of integer balances. Its proof identifies a basis of the endpoint image indexed by defect sets and removes the complement of the top Soergel summand by one generic endomorphism. The same order on position sets works at every endpoint. Consequently, moving down in Bruhat order gives compatible injections of the selected subexpressions that preserve every defect position.

**2020 Mathematics Subject Classification:** 05E10 (primary), 20C08, 20F55 (secondary).

**Keywords:** Kazhdan–Lusztig polynomials, Deodhar masks, Bruhat order, Soergel bimodules.

## 1. Introduction

In the symmetric group $S_4$, write $i$ for the adjacent transposition $(i,i+1)$. The reduced word $12321$ has four subexpressions with product the identity. Recording a selected letter by a one, they are

$$
00000,\qquad 01010,\qquad 10001,\qquad 11011.
$$

In each of the middle two masks, one position is a descent for the product selected so far. Both would therefore contribute $q$ to a count by defects. The polynomial is $1+q$. Which of the two masks should one keep? The rule below keeps $10001$. Section 8 derives the choice from the word alone.

Brenti's Problem 1.10 asks for an explicit nonrecursive combinatorial interpretation of the Kazhdan–Lusztig polynomials [1]. ProofAtlas [2] lists this question under its original rank 465. We specify the set directly, without first computing the polynomial or selecting masks for shorter words. Deodhar [3] gave the framework of weighted subexpressions and a recursive selection. Keeping every mask works in special cases, including the $321$-hexagon-avoiding permutations of Billey and Warrington [4, Theorem 1]. Jones and Woo [5] give explicit mask formulas for cograssmannian permutations. In general, Brenti and Caselli [6, Theorem 5.1] give a nonrecursive expansion with signed terms, and Scott and Sprowl [7, pp. 3–4 of the linked version] compute an individual basis element by successive subtractions.

Let $(W,S)$ be a Coxeter system with length function $\ell$ and Bruhat order $\le$. Fix a reduced word $\mathbf{s}=s_1\cdots s_m$ for $v$. For a mask $\epsilon\in\{0,1\}^m$ put

$$
w_i(\epsilon)=s_1^{\epsilon_1}\cdots s_i^{\epsilon_i},
\qquad w_0(\epsilon)=1,\qquad
\Omega_x=\{\epsilon:w_m(\epsilon)=x\}.
$$

Its *defect set* and *defect number* are

$$
D(\epsilon)=\{i:w_{i-1}(\epsilon)s_i<w_{i-1}(\epsilon)\},
\qquad d(\epsilon)=|D(\epsilon)|.
$$

The bit at the position being tested does not enter the descent test.

**Theorem 1.1.** For every Coxeter system and every reduced word $\mathbf{s}$ for $v$, let $M_x\subseteq\Omega_x$ consist of the masks satisfying the finite test of Section 2. For each $x\le v$ one has

$$
P_{x,v}(q)=\sum_{\epsilon\in M_x}q^{d(\epsilon)}\tag{1.1}
$$

for the ordinary equal-parameter Kazhdan–Lusztig polynomial. The map $D$ is injective on each $M_x$, and

$$
D(M_y)\subseteq D(M_x)\qquad(x\le y\le v).\tag{1.2}
$$

If $m>0$, the union of the $M_x$ is closed under flipping the last bit.

Jones and Woo [5, Lemma 3.4] showed that a prescribed defect set occurs at most once at each endpoint and that its endpoints form a lower ideal in Bruhat order. These facts concern the full set of masks. Equation (1.2) says that the lower-ideal property survives selection. As they explain in [5, Remark 5.13], knowing the dimensions of the intersection cohomology spaces alone leaves the representatives and last-bit symmetry undetermined.

We remove the extra dimensions by one generic map, then specify representatives by one order on the position sets at all endpoints. Each mask can be tested without knowing the outcome for any other mask.

Libedinsky and Williamson [8, Theorem 1.1 and Problem 1.2] formulate a closely related basis selection using canonical light leaves. Our columns are monomials in position coordinates. We do not identify the selected masks with a basis under their specified map. Our proof uses Soergel's categorification and Hom formula [9] and the character theorem of Elias and Williamson [10, Theorem 1.1]. Thus (1.1) uses the same theory that proves positivity.

The inclusions (1.2) realize the coefficientwise monotonicity proved by Plaza [11, Theorem 5.7 in the linked version]. They give injections $M_y\to M_x$ that compose along chains. Each injection preserves all the defect positions in the fixed word. The test involves the whole word and can be large. The stronger question of a polynomial-time membership test, in the spirit of Pak's complexity criterion [12], remains open here.

## 2. The finite test

Write $I$ for the alphabet of letters occurring in $\mathbf{s}$. For two sets of positions of the same size, put $A\prec B$ if $A$ contains the last position at which they differ. Equivalently, order by decreasing $\sum_{i\in A}2^{i-1}$. We shall test a mask only against sets of the same size as its defect set.

The data in the test are counts of walks and integer colors. The first system of balances specifies allowed transfers of subsets of positions. The second asks for a coloring that balances those transfers, vanishes on all earlier subsets and detects the candidate. Only the existence of such a coloring matters. A successful mask is counted once.

### 2.1. Jump counts and colors

For a simply laced system all counts and colors below are signed integers. The following convention handles arbitrary Coxeter entries $m_{ab}$. Let $h$ be the least common multiple of the $2m_{ab}$ for $a,b\in I$ with $3<m_{ab}<\infty$, taking $h=1$ for an empty list. A count has an integer slot at each residue modulo $h$. Denote by $[r]$ the vector supported at $r$ with value one there. Add counts componentwise and multiply by cyclic convolution, so that $[r][s]=[r+s]$.

Give a jump between letters $a,b$ the count

$$
J_{ab}=\begin{cases}
-2[0] & a=b,\\
0 & m_{ab}=2,\\
{[0]} & m_{ab}=3,\\
{[k]+[-k]},\quad k=h/(2m_{ab}) & 3<m_{ab}<\infty,\\
2[0] & m_{ab}=\infty .
\end{cases}\tag{2.1}
$$

Multiply the counts along a walk, using $[0]$ for the empty product. Sum over alternatives. Each variable color is a count required to sum to zero over every coset of the subgroup of order $p$ in $\mathbb Z/h\mathbb Z$, for each prime $p\mid h$. For $h=1$ there are no restrictions. The fixed counts in (2.1) are unrestricted.

For a homogeneous integer system a *circuit* is a nonzero integral solution of inclusion-minimal support with greatest common divisor of its absolute entries equal to one. Use individual slots for the support and include the coset equations. Allow both signs.

**Lemma 2.1.** In a system with $l$ slots and coefficients of absolute value at most $H\ge1$, all circuit entries have absolute value at most $l!H^l$. The circuits span the rational solution space.

*Proof.* On a minimal support of size $r$ the nullity is one. Two independent rational solutions would allow a nonzero combination eliminating one coordinate, which can be scaled to an integral solution. Take $r-1$ independent rows on this support. Their signed maximal minors give a nonzero kernel vector, with the empty minor equal to one. Divide by the greatest common divisor and use the determinant expansion to obtain the bound. From any rational solution subtract a multiple of a circuit supported on its nonzero slots to eliminate one of them. Iteration proves spanning. □

### 2.2. The first balance system

A *shape* $(A,\mu)$ consists of a subset of positions and a multiset of letters in $I$. Its size is $|A|+|\mu|$. Abbreviate $(A,\varnothing)$ to $A$. A slide of a letter $a$ starts at any $i$ with $s_i=a$. From $i$ it may jump to any $j<i$ with count $J_{s_j s_i}$. Walk strictly to the left. Each position before the terminal one must be in $A$. There are two possible endings.

- End outside $A$ and add the terminal position to $A$.

- End inside $A$ and add the terminal letter to $\mu$.

A walk of length zero is allowed. Write $S_a$ for the counted transition on shapes. For example, on the word $121$ a slide of $1$ from the shape $\{3\}$ gives

$$
-\{1,3\}+\{2,3\}+(\{3\},\{1\}).
$$

The start at position $1$ adds that position. The start at position $3$ can stop there or jump to $1$ or $2$ with counts $-2$ and $1$.

A *transfer* $F$ has one variable color $F_{B,\nu;A}$ for each transition from $A$ to $(B,\nu)$ of the same size. From $(A,\mu)$ use that same color for the transition to $(B,\mu+\nu)$. Impose the following conditions.

1. All colors out of the empty subset vanish.

2. For every subset $A$, letter $a$ and output shape, sliding $a$ and then transferring gives the same total as transferring and then sliding $a$.

The totals use products of successive counts. Only shapes of size at most $m+1$ occur. Let $\mathcal F$ consist of the circuits of this first system together with the zero transfer. These depend solely on the word.

### 2.3. Reading shapes at an endpoint

For a shape $(A,\mu)$ of size $d$, make a table $E(A,\mu)$ whose cells are pairs $(\tau,\lambda)$ with $\tau\in\Omega_x$ and $\lambda$ a multiset of $d$ letters of $I$. For each $i\in A$ take a strictly decreasing walk starting at $i$, possibly of length zero. Every position of every walk, including its start and end, must be selected by $\tau$. The walks may intersect. Multiply all jump counts and place the result in the cell whose multiset is $\mu$ plus the terminal letters, one from each walk. Sum over all choices. Write $E(A)=E(A,\varnothing)$.

For example, in the row $\tau=101$ of $121$, the walk from position $3$ can stop there or jump directly to $1$. Thus $E(\{3\})$ has entry $1-2=-1$ at $(101,\{1\})$ and zero at $(101,\{2\})$.

### 2.4. The second balance system

Test $\epsilon\in\Omega_x$ with $d=d(\epsilon)$ and $N=\binom{m}{d}$. Call a multiset $\eta$ of $N$ members of $\mathcal F$ a *tag*. For each tag assign a variable color to each cell. Write $R_\eta(A,\mu)$ for the sum of these colors times the respective entries of $E(A,\mu)$, and put $R_\eta(A)=R_\eta(A,\varnothing)$. Impose the following balances.

1. For every size-$d$ shape with $\mu\ne\varnothing$, $R_\eta(A,\mu)=0$ for all $\eta$.

2. For every $d$-subset $A\prec D(\epsilon)$, $R_\eta(A)=0$ for all $\eta$. This includes sets that occur as no mask's defect set.

3. For each $d$-subset $A$ and every multiset $\xi$ of $N+1$ transfers in $\mathcal F$, require

   $$
   \sum_{F\in\operatorname{supp}\xi}\ \sum_{|B|=d}
   F_{B,\varnothing;A}\,R_{\xi-\{F\}}(B)=0 .\tag{2.2}
   $$

   Each distinct $F$ occurs once in the outer sum.

**Selection rule.** Keep $\epsilon$ if some circuit of the second system has $R_\eta(D(\epsilon))\ne0$ for some $\eta$.

Both systems are linear in their own variable slots. Lemma 2.1 therefore makes the test a bounded finite search. In particular, every support admitting a nonzero solution contains a circuit support, so minimality can also be checked within the bound. For the empty word, the only transfer is zero, the sole table entry is $[0]$, and the empty mask passes. All signed counts occur inside the test. The enumerator (1.1) has one positive term per selected mask.

## 3. A linear test with one generic transfer

Let $\zeta=\exp(2\pi i/h)$ and $K=\mathbb Q(\zeta)$. Evaluate the slot $[r]$ as $\zeta^r$. We use the same symbols for evaluated counts. In particular $J_{ab}=2\cos(\pi/m_{ab})$, with $m_{aa}=1$ and the usual convention at infinity.

**Lemma 3.1.** Evaluation identifies the space of rational colors satisfying the coset equations with $K$ as a rational vector space. The space of such colors is an ideal in the rational convolution algebra.

*Proof.* Translation preserves all coset equations, proving the ideal assertion. After complexification the coset sums for $p$ set precisely the Fourier components at multiples of $p$ to zero. Indeed a character of frequency $j$ sums to $p$ on the subgroup of order $p$ when $p\mid j$, and to zero otherwise. The remaining dimension is $\varphi(h)$. A rational color evaluating to zero vanishes at all primitive frequencies by Galois conjugacy. Hence it vanishes by Fourier inversion. This proves the claim since $[K:\mathbb Q]=\varphi(h)$. The argument includes $h=1$. □

In any balance, each term contains a variable color. The ideal property therefore lets us check the equation after evaluation. Conversely, lift each variable of a $K$-solution by Lemma 3.1 and clear denominators. By Lemma 2.1 the evaluated first circuits span the transfer space over $K$. For the second system a response at a given index can be nonzero over $K$ if and only if some circuit has nonzero response at that same index.

Introduce independent variables $Y_F$ for $F\in\mathcal F$. The zero transfer supplies a variable even when every transfer vanishes. For each $d$-subset $A$ form the column

$$
G_A=\sum_{F\in\mathcal F}Y_F
\sum_{|B|=d} F_{B,\varnothing;A}\,E(B).\tag{3.1}
$$

View the tables as columns indexed by cells. For a candidate with defect set $D$, let $U_D$ be the span over $K(Y)$ of these three families.

- all $E(A,\mu)$ of size $d$ with $\mu\ne\varnothing$,

- all $E(A)$ with $|A|=d$ and $A\prec D$,

- the columns $G_A$ for all $d$-subsets $A$.

**Proposition 3.2.** A mask of defect set $D$ passes the selection rule precisely when

$$
E(D)\notin U_D .\tag{3.2}
$$

The test is unchanged under extension of the coefficient field or replacement of $\mathcal F$ by any finite nonempty spanning family of transfers with independent parameters.

*Proof.* A multiset $\eta$ records the monomial $Y^\eta$. Interpret the colors at its cells as coefficients of this monomial in a row of homogeneous polynomials of degree $N$. Equation (2.2) is exactly the coefficient of $Y^\xi$ in the product of this row with $G_A$. Each variable that divides $Y^\xi$ occurs once in extracting this coefficient. The other balances say that the row kills the constant generators of $U_D$. A nonzero response at $D$ proves (3.2).

Conversely, choose a basis of $U_D$ among its displayed generators. Under (3.2), adjoining $E(D)$ gives independent columns. Restrict to rows giving a nonzero square minor and expand in the last column. The cofactor row, extended by zero on the other cells, kills $U_D$ and detects $E(D)$. All its nonzero entries are homogeneous of the same degree, namely the number of chosen $G_A$ columns, at most $N$. Multiply by a monomial to reach degree $N$. This supplies a coloring, hence a separating circuit, including when $U_D=0$.

Finally the test compares ranks, so an extension of scalars preserves it. A spanning family gives a surjective linear parametrization of the transfer space. Pullback along it preserves which polynomial minors vanish identically, by substitution of a linear right inverse. □

The tags implement *one* generic operator. Taking the sum of the images of a basis of operators is a different operation. For instance, the two maps from a line to a plane sending $1$ to its two coordinate vectors have images spanning the plane, whereas their generic combination has one-dimensional image.

## 4. The algebra of position columns

By the subword property, $x\le v$ belongs to the standard parabolic subgroup on $I$. Length and Bruhat order there are inherited [13, Sections 2.2 and 2.4]. Its Hecke algebra embeds compatibly with the standard basis and bar. Uniqueness of the triangular bar-invariant basis therefore gives the same polynomials. This reduces even an infinite simple set to finite rank. For matrix input one can choose a single word for $v$, for example the lexicographically least reduced expression. The word property [13, Theorem 3.3.1] permits all word comparisons by braid moves and adjacent equal-letter deletions on words of bounded length.

### 4.1. Evaluation on masks

Use the minimal real reflection faithful realization in [10, Section 3.1], extended to $\mathbb C$. Its simple roots $X_a\in\mathfrak h^*$ and simple coroots $\alpha_a^\vee\in\mathfrak h$ are independent in their respective spaces, and $\langle X_b,\alpha_a^\vee\rangle=-J_{ab}$. This includes the value $-2$ at infinity. Extra coordinates beyond the simple roots may be needed when the Cartan matrix is singular. Let $R=\operatorname{Sym}(\mathfrak h^*)$ and let $R_+$ be its positive ideal. Use polynomial degree, so linear forms have degree one, until we discuss the graded shift in Section 6.

For a word, possibly nonreduced, consider the unshifted Bott–Samelson algebra

$$
B=R\otimes_{R^{s_1}}R\otimes_{R^{s_2}}\cdots\otimes_{R^{s_m}}R .
$$

On a mask $\tau$ evaluate $f_0\otimes\cdots\otimes f_m$ as $\prod_{i=0}^m w_i(\tau)f_i$. The two neighboring actions agree on the intervening invariants. Write

$$
\beta_i(\tau)=w_{i-1}(\tau)X_{s_i},\qquad
z_i(\tau)=\tau_i\beta_i(\tau),\qquad z_A=\prod_{i\in A}z_i .
$$

To obtain $z_i$ in $B$, take the difference of the copies at vertices $i-1$ and $i$ of a linear form pairing to one with $\alpha_{s_i}^\vee$.

**Lemma 4.1.** The elements $z_A$ are a homogeneous left $R$-basis of $B$. Evaluation is injective and becomes an isomorphism onto all mask rows over the fraction field of $R$. In these coordinates

$$
\beta_i=X_{s_i}+\sum_{j<i}J_{s_j s_i}z_j,\qquad z_i^2=z_i\beta_i.\tag{4.1}
$$

Right multiplication by a linear form $\lambda$ is multiplication by

$$
\lambda-\sum_i\langle\lambda,\alpha_{s_i}^\vee\rangle z_i .\tag{4.2}
$$

*Proof.* At each extension the last copy of $R$ is free over the reflection invariants on $1$ and the chosen linear form. Indeed that form differs from half the simple root by an invariant. Changing to $1,z_i$ over the preceding tensor factors is triangular with invertible diagonal. This proves the basis assertion. In the evaluation matrix $z_A$ is zero unless every member of $A$ is selected. The diagonal entries ordered by subset size are products of nonzero roots. This proves both assertions about evaluation. For a linear form $\lambda$ the difference $w_{i-1}(\tau)\lambda-w_i(\tau)\lambda$ is precisely $\langle\lambda,\alpha_{s_i}^\vee\rangle z_i(\tau)$. Telescoping proves (4.2) and the formula for $\beta_i$. The square relation holds on every row. □

### 4.2. Transfers and endpoint images

For an endpoint $x$ let $L_x(B)$ be the image on its mask rows, and set

$$
V_x(B)=L_x(B)/R_+L_x(B).
$$

It matters here that the quotient is taken *inside the image*. For example a positive-degree column may have all entries in $R_+$ and still give a nonzero class in $V_x(B)$.

A bimodule endomorphism of $B$ acts on each $L_x(B)$. Over the fraction field the right actions on the rows are twisted by their endpoints. Distinct endpoints give distinct twists by faithfulness, so a bimodule map preserves the blocks. This proves the assertion on images before localization as well. For a direct summand $T$ of $B$, use the images of $T$ to define $L_x(T)$ and $V_x(T)$. Both constructions respect split direct sums since the projections act on the images.

**Proposition 4.2.** In each degree $d$ the span of all size-$d$ tables at $x$, modulo those with a nonempty extra multiset, identifies over $\mathbb C$ with $V_x(B)_d$. On the spaces $V_x(B)$ the complex span of the evaluated transfers induces exactly the simultaneous actions of degree-zero bimodule endomorphisms of $B$ killing the unit.

*Proof.* Write $X^\mu$ for the product of simple roots with multiplicities $\mu$. Expanding (4.1) along decreasing selected walks shows that $E(A,\mu)$ is the table of coefficients of $X^\mu z_A$ at $x$. The polynomial ring on the $X_a$ suffices for all these columns. Adjoining any remaining coordinates extends their image by scalars, since polynomial extension is flat. Reduction at the origin therefore gives the asserted quotient.

Multiplication by $\sum_{i:s_i=a}z_i$ implements a slide of $a$. A repeated position uses $z_i^2=z_i\beta_i$ and either contributes $X_{s_i}$ or makes a jump to a smaller position. This is exactly the stopping rule of Section 2. By (4.2) and independence of the simple coroots, a left-linear map commutes with the right action precisely when it commutes with these slides. To isolate one slide, choose a linear form pairing to one with its coroot and to zero with the others. The rule of carrying along the extra multiset is left linearity, and equality of sizes is preservation of degree.

Thus over $\mathbb C$ the first balance system describes all such endomorphisms with entries in the simple-root variables. Its solutions are spanned by the evaluated circuits by Lemmas 2.1 and 3.1 and extension of scalars. For a general such endomorphism set the remaining variables in its entries to zero. This preserves the slide equations since their coefficients involve only simple roots. The difference sends $B$ into $R_+B$ and hence induces zero on every $V_x(B)$. This proves the assertion simultaneously, including in the singular case. □

## 5. Defect bases and divisibility along a reflection

We prove a basis statement and a divisibility statement together. The splitting at the last letter has a geometric antecedent in Härterich's description of the cohomology of a Bott–Samelson fibre [14, Corollary 8.2]. See also Shchigolev [15] for bases in equivariant cohomology. The argument here uses the position columns for arbitrary Coxeter systems.

We use the standard correspondence between positive roots and reflections and the sign criterion [13, Propositions 4.4.5–4.4.6]. If $r$ has positive root $\alpha$, then $ry<y$ exactly when $y^{-1}\alpha$ is negative. A simple reflection sends positive roots other than its own to positive roots. These facts apply on the simple-root span of our realization, with the usual symmetric geometric form. In particular roots on the same line agree up to sign, since they have equal nonzero squared norm for that form.

**Proposition 5.1.** For every word and every $y\in W$ the following statements hold.

1. The family $(z_{D(\epsilon)}|_y)_{\epsilon\in\Omega_y}$ is a homogeneous left $R$-basis of $L_y(B)$.

2. If $x=ry<y$ and $\alpha$ is the positive root of $r$, then

   $$
   f\in B,\quad f|_x=0\quad\Longrightarrow\quad
   f|_y\in\alpha L_y(B).\tag{5.1}
   $$

*Proof.* Use induction on the word length. For the empty word the only nonempty set of rows is at the identity, and (5.1) has zero target. For the induction step let $s=s_m$ and use primes for the prefix, so $L'_u=L_u(B')$. By Lemma 4.1 write $f=p+z_m q$ with $p,q\in B'$.

For an endpoint $t$ order the two elements $t,ts$ as $t^-<t^+$ and put $\beta=t^-X_s$. This is a positive root. Split the rows by penultimate product $t^-$ or $t^+$. The values $a_-,a_+$ of $z_m$ are constant on the respective parts, with the following formal values even for empty parts.

$$
\begin{array}{c|rr}
& a_- & a_+\\ \hline
t=t^- & 0 & -\beta\\
t=t^+ & \beta & 0
\end{array}
\qquad\qquad a_+-a_-=-\beta .
$$

Only the second part has a defect at the last position.

Regard $L_t(B)$ as a submodule of $L'_{t^-}\oplus L'_{t^+}$. Projection onto the first part is surjective and its kernel is

$$
0\oplus\beta L'_{t^+}.\tag{5.2}
$$

Indeed the first part vanishes exactly when $(p+a_-q)|_{t^-}=0$. The reflection with root $\beta$ takes $t^+$ to $t^-$. By the induction hypothesis (5.1), $(p+a_-q)|_{t^+}$ belongs to $\beta L'_{t^+}$. The same holds for $(p+a_+q)|_{t^+}$. Conversely $(a_--z_m)q$ realizes every pair in (5.2).

Lift the first prefix basis by its monomials. Multiply the second prefix basis by $z_m-a_-$ to get a basis of the kernel. Together these form a homogeneous basis. In the second family replace $(z_m-a_-)z_D$ by $z_mz_D$. Indeed $z_D$ itself expands in this basis using only elements of degree at most $|D|$ by homogeneity. The correction $a_-z_D$ therefore uses strictly earlier basis degrees than $|D|+1$. The change is triangular with diagonal one. The resulting family is exactly the required defect basis at $t$. An empty part contributes a zero module throughout.

To prove (5.1) at the new length take $t=y$. First suppose $\alpha=\beta$. Then $x=y^-$ and $y=y^+$. Vanishing at $x$ says that $p|_x=0$ and $(p-\beta q)|_y=0$ on the prefix. The pair at $y$ is consequently

$$
((p+\beta q)|_x,p|_y)=\beta(q|_x,q|_y).
$$

This is $\beta$ times the restriction of $q$ from the whole word.

Now suppose $\alpha\ne\beta$, so the roots are nonproportional. For either last bit $e\in\{0,1\}$ set $w=ys^e$. We have $rw<w$, since $y^{-1}\alpha$ is negative and cannot be $-X_s$ in this case. The condition at $x$ with last bit $e$ says that $p+e(rwX_s)q$ vanishes at $rw$ on the prefix. Its restriction to $w$ lies in $\alpha L'_w$ by induction. The difference $wX_s-rwX_s$ is a scalar multiple of $\alpha$. It follows that $(p+e(wX_s)q)|_w\in\alpha L'_w$. This proves divisibility separately in the two prefix images.

It remains to divide inside the joint image. Lift the first component divided by $\alpha$ through the projection in (5.2), then subtract $\alpha$ times this lift from $f|_y$. The first component is now zero. The second belongs to both $\beta L'_{y^+}$ by (5.2) and $\alpha L'_{y^+}$ by the preceding paragraph. Since $L'_{y^+}$ is free and the two distinct linear primes are relatively prime in the polynomial ring, the intersection equals $\alpha\beta L'_{y^+}$. By (5.2) again the remaining pair is in $\alpha L_y(B)$. This completes the induction. □

In the Lean supplement [16], [`coxeterWordDivision`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLCoxeterLetters.lean#L188-L192) verifies (5.1) for the binary evaluation. It assumes the local action on positive roots, relative primality of distinct root labels and the congruence $r(f)\equiv f\bmod\alpha$. It proves division inside the image by simultaneous induction with coprime cancellation, without requiring a basis for that image.

### 5.1. Why a separated column gives a mask

The test compares a proposed defect set with all earlier subsets. We next show why an increase of span cannot occur at a subset for which there is no mask. The argument also explains the role of using the same transfer at every endpoint.

Write $k=R/R_+$ and allow extension of the coefficient field throughout. For this argument extend $\prec$ to subsets of different sizes by the same last-difference rule. Fix any set of relations $\mathcal N\subseteq B$. A form $\phi:B\to k$ *separates* $A$ at $t$ if it is $R$-linear, kills $\mathcal N$ and the kernel of restriction to $t$, and satisfies

$$
\phi(z_A)\ne0,\qquad \phi(z_D)=0\quad(D\prec A).
$$

A form supported in degree $|A|$ automatically kills columns in other degrees. Such a form tests exactly the original order in that degree.

**Lemma 5.2.** If $\phi$ separates $A$ at $y$, there is exactly one mask with endpoint $y$ and defect set $A$. The same form separates $A$ at every $x\le y$.

*Proof.* For the first assertion we can forget the extra condition on $\mathcal N$. We induct on the word length. For the empty word only the identity has a nonzero restriction. In the notation of Proposition 5.1, split the form at the last position by

$$
\phi_0(p)=\phi(p),\qquad \phi_1(q)=\phi(z_m q)
\qquad(p,q\in B').
$$

If $m\notin A$, all columns containing $m$ are earlier. Thus $\phi_1=0$, since the position monomials span $B'$ over $R$. If $p|_{y^-}=0$, prefix division gives $p|_{y^+}=\beta q|_{y^+}$ for some $q\in B'$. Then $p+(z_m-a_-)q$ vanishes on both parts at $y$. Its response is $\phi_0(p)$, since $a_-$ acts by zero on $k$. Thus $\phi_0$ kills the kernel at $y^-$ and separates $A$ there.

If $m\in A$ and $q|_{y^+}=0$, the element $(z_m-a_-)q$ vanishes on both parts at $y$. Its response is $\phi_1(q)$. Hence $\phi_1$ kills the kernel at $y^+$ and separates $A\setminus\{m\}$ there. In both cases the earlier-column conditions follow by fixing membership at $m$. The resulting choice of prefix is forced by the defect flag, and there is exactly one last bit taking it to $y$. Induction proves existence and uniqueness.

For the second assertion it suffices to take $x=ry<y$. If $f|_x=0$, then (5.1) gives $f|_y=\alpha g|_y$ for some $g\in B$. Consequently $\phi(f)=\alpha\phi(g)=0$. All other conditions on the form are unchanged. Iterate along a Bruhat chain. □

The checks [`separationReachesOrigin`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLLabelWitness.lean#L184-L191) and [`uniqueSelectedMask`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLMaskWitness.lean#L148-L152) verify the first assertion in the binary model. The check [`selectionDescends`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLMaskWitness.lean#L155-L160) proves the second for one reflection whenever its root annihilates the target of the form [16].

**Corollary 5.3.** The expansion of $z_A$ in the defect basis of $V_x(B)$ uses only labels $D$ with $D=A$ or $D\prec A$ and $|D|=|A|$.

*Proof.* If a column lies outside the span of the earlier ones in its degree, choose a linear functional killing that span and detecting the column. Extend it by zero on all other degrees and pull it back to $B$. The resulting form is $R$-linear into $k$ and separates $A$ at $x$ with $\mathcal N=\varnothing$. By Lemma 5.2, $A$ is a defect label. Thus each column without a mask is a combination of earlier columns of the same degree. Successively substituting these relations and using the basis in Proposition 5.1 gives the assertion. □

## 6. The multiplicities at the top summand

We record precisely which character calculation we use. From here on $\mathbf{s}$ is reduced. In the grading of Elias and Williamson [10, Sections 3.2–3.5] linear forms have degree two and $M(a)^j=M^{j+a}$. The shifted word is $B(m)$. The subscript $d$ on $V_x$ will continue to mean polynomial degree, before this shift.

Write $H_x$ for the standard Hecke basis with variable $t=q^{-1/2}$, so $\underline{H}_s=H_s+t$ for a simple reflection. The bar inverts $t$. By Soergel's theorem as stated in [10, Section 3.5 and Theorem 3.5], $B(m)$ contains an indecomposable summand $B_v$ depending up to isomorphism only on $v$. Write

$$
B=T\oplus C,\qquad T=B_v(-m).
$$

All these statements can first be applied over the reals. The direct sums extend to $\mathbb C$, as do the graded Hom calculations below. Indeed in each degree the bimodule maps between the finite free left modules here satisfy a finite system of linear equations.

**Proposition 6.1.** For every $x\le v$ and $d\ge0$,

$$
\dim_{\mathbb C} V_x(T)_d=[q^d]P_{x,v}(q).\tag{6.1}
$$

Moreover $\operatorname{End}^0(T)=\mathbb C\,\mathrm{id}_T$ in the category of graded bimodules.

*Proof.* Write $R_x$ for the left regular module with right multiplication twisted by $x$, and $\nabla_x=R_x(\ell(x))$. For any graded summand $M$ of $B$, maps of all degrees satisfy

$$
\operatorname{Hom}_{R\text{-}R}^{\bullet}(M(m),\nabla_x)
\ \cong\
\operatorname{Hom}_R^{\bullet}(L_x(M)(m),R(\ell(x))).
$$

Every bimodule map on the left kills the kernel of restriction to $x$ over the fraction field and hence before localization, since its target is torsion free. Every left-linear map on the right respects the common right twist. The two conventions for the scalar action on this dual differ only by a graded automorphism.

By Proposition 5.1, $L_x(M)$ is a graded direct summand of a graded free module and is itself graded free. Indeed lift a homogeneous basis modulo $R_+$. The resulting map from a graded free module is surjective by graded Nakayama. It splits by graded projectivity, and the kernel has zero reduction, so the same argument kills it.

Soergel's Hom formula [10, Theorem 3.6] applies with $M(m)$ in the first slot and $\nabla_x$ in the second. Indeed $M(m)$ is a Soergel bimodule and $\nabla_x$ has a one-step costandard filtration with character $H_x$. Since the standard basis is orthonormal, the graded rank of the Hom is the bar of the $H_x$ coefficient of the character of $M(m)$. A generator of Hom degree $j$ contributes $t^{-j}$ to that rank. A generator of $L_x(M)$ of polynomial degree $d$ has shifted degree $2d-m$ and pairs with the generator of degree $-\ell(x)$ in the target. The dual degree is therefore $m-\ell(x)-2d$. It follows that the character coefficient is

$$
\sum_d \dim_{\mathbb C} V_x(M)_d\,t^{m-\ell(x)-2d}.\tag{6.2}
$$

By the character theorem and normalization [10, Theorem 1.1 and Remark 3.2], the character of $T(m)$ is $\underline{H}_v$ with $H_x$ coefficient $t^{m-\ell(x)}P_{x,v}(t^{-2})$. Comparing with (6.2) gives (6.1). The scalar endomorphism assertion is the degree-zero consequence of the same Hom formula for $B_v$ with itself, stated immediately after [10, Theorem 3.6]. □

For comparison, the character of $B(m)$ is the product of the $\underline{H}_{s_i}$. In multiplying $H_w$ by $\underline{H}_s$, selecting $s$ gives $H_{ws}$ with weight one. Omitting it gives $H_w$ with weight $t$ on an ascent and $t^{-1}$ on a descent. If the numbers of selected ascents, selected descents, omitted ascents and omitted descents are $a,b,c,e$, then

$$
\ell(x)=a-b,\qquad d=b+e,\qquad
c-e=m-\ell(x)-2d .
$$

Thus (6.2) for the whole word recovers the grading of the defect basis.

## 7. Removing complementary directions

Form the finite-dimensional spaces

$$
V(M)=\bigoplus_{x\le v} V_x(M),\qquad V(B)=V(T)\oplus V(C)
$$

and extend scalars to $\mathbb C(Y)$. Use a common transfer

$$
Z=\sum_{F\in\mathcal F}Y_F F
$$

on $B$ and denote all its induced actions by the same letter. Its degree-$d$ image on $V_x(B)$ is exactly the span of the columns (3.1) modulo the extra-letter columns. Indeed $z_A$ for $|A|=d$ span that degree, and terms of $F$ adding a nonempty multiset vanish on reduction.

**Lemma 7.1.** The quotient $V(B)/\operatorname{im}Z$ is isomorphic to $V(T)$ by an isomorphism preserving each endpoint and degree.

*Proof.* There is just one row at $v$, the all-one mask, since the word is reduced. Its endpoint image is $R$ and belongs wholly to $T$ by (6.1) and $P_{v,v}=1$. In particular $V_v(C)=0$. Projection onto $C$ kills the unit of $B$. In fact this projection acts by a scalar in the lowest degree, spanned by $1$, and evaluation at the all-one row shows that scalar to be zero. By Proposition 4.2, its action on $V(B)$ is therefore a specialization of $Z$.

Every transfer acts as zero on the all-one row, since that endpoint image is generated by the unit. The top-left block of $Z$ comes from degree-zero endomorphisms of $T$ and is scalar by Proposition 6.1. It vanishes on this row, so write

$$
Z=\begin{pmatrix}0&b\\ c&A\end{pmatrix}.
$$

The block $A$ is invertible over $\mathbb C(Y)$, since specialization to the projection onto $C$ gives the identity on $V(C)$.

For every $i\ge0$, the composite $bA^i c$ is scalar on $V(T)$. Indeed its coefficients are induced by composites of bimodule maps and the summand projections, with source and target $T$ and degree zero. This scalar also vanishes on the all-one row, since $c$ takes that row to $V_v(C)=0$. By Cayley–Hamilton, $A^{-1}$ is a polynomial in $A$ over $\mathbb C(Y)$ if $V(C)\ne0$. Thus in all cases

$$
bA^{-1}c=0 .
$$

For $y=ct+Aa$ this gives $bA^{-1}y=ba$. Conversely, the input $(0,A^{-1}y)$ maps to $(bA^{-1}y,y)$. We obtain the exact equality

$$
\operatorname{im}Z=\{(bA^{-1}y,y):y\in V(C)\}.\tag{7.1}
$$

The surjection $(x,y)\mapsto x-bA^{-1}y$ has this kernel. All block maps preserve the endpoint and degree, as does $A^{-1}$. □

The linear algebra in this proof has a formal counterpart [16]. Given the invertible block $A$, the scalar composites $bA^ic$ and a nonzero vector killed by $c$, [`topQuotientEquiv`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLTopQuotient.lean#L49-L104) constructs the quotient isomorphism and [`topQuotientFinrank`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLTopQuotient.lean#L109-L115) computes its dimension. The application to Soergel bimodules and the grading are proved above.

*Proof of Theorem 1.1.* In the quotient of Lemma 7.1, consider the degree-$d$ columns $z_A$ at $x$ in the order $\prec$. By Propositions 3.2 and 4.2, a mask passes the test exactly when the column of its defect set increases the span of all preceding columns. By Corollary 5.3, only defect sets can do so. By Proposition 5.1, each such label belongs to exactly one mask at this endpoint. Each increase contributes one dimension and the whole list spans, as in [`orderedRank`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/KLOrderedQuotient.lean#L44-L46) [16]. The number accepted is therefore $\dim V_x(T)_d$, proving (1.1) by (6.1).

For nesting, apply Lemma 5.2 with $\mathcal N=Z(B)$ after extension to $\mathbb C(Y)$. A functional detecting a new column in the quotient pulls back to a separating form as in Corollary 5.3. At a lower endpoint the same form factors through its quotient and still detects the column. To see this directly, suppose $x=ry<y$ for a reflection $r$. Then (5.1) gives a graded surjection

$$
V_x(B)\longrightarrow V_y(B),\qquad
[f|_x]\longmapsto [f|_y].\tag{7.2}
$$

Indeed if $f|_x\in R_+L_x(B)$, lift its expression there to an element of $R_+B$. Subtract this lift and apply (5.1) to the difference. The map is onto by definition of the images. It intertwines every transfer, since each is induced from $B$. It descends through the generic image, taking each column to the column with the same position label. A dependence on earlier columns at $x$ therefore persists at $y$. This proves (1.2) along reflection edges and hence along Bruhat chains.

Finally suppose $m>0$. The simple reflection $s_m$ acting on the last tensor factor induces a left-linear involution $J$ interchanging rows by flipping the last bit. It fixes the unit and twists the right action by $s_m$. Thus conjugation by $J$ permutes the space of degree-zero bimodule maps killing the unit. It leaves $z_i$ fixed for $i<m$ and takes $z_m$ to $\beta_m-z_m$. On the rows at $x$,

$$
\beta_m-2z_m=x(X_{s_m})
$$

is a fixed left linear form. Consequently $J$ identifies the reduced columns of the same label at $x$ and $xs_m$. By Proposition 4.2 conjugation is an automorphism on the full space of induced transfer actions. An invertible change of parameters does not alter the generic span tests by Proposition 3.2. The last flip leaves every defect decision unchanged, so it preserves membership. □

**Corollary 7.2.** There are weight-preserving injections $\iota_{y,x}:M_y\to M_x$ for $x\le y\le v$, satisfying $\iota_{z,x}=\iota_{y,x}\circ\iota_{z,y}$ for $x\le y\le z\le v$. For a nonempty word the selected masks together form a bounded admissible mask set.

*Proof.* Copy the defect label and use the reconstruction of Jones and Woo [5, Lemma 3.4]. Start with $w_m=x$. Given $w_i$, choose as $w_{i-1}$ the larger of $w_i,w_is_i$ if $i$ is in the label and the smaller otherwise. Set the bit to one if $w_{i-1}\ne w_i$. These choices are forced by the definition of a defect. By (1.2) the reconstruction ends at the identity and yields a selected mask. Uniqueness proves injectivity and composition.

For boundedness and admissibility use [5, Definition 3.1]. The all-one mask is present, and the last flip was just proved. The degree bound follows from (1.1). Moreover the normalized sum

$$
\sum_{x\le v}\ \sum_{\epsilon\in M_x}
t^{m-\ell(x)-2d(\epsilon)}H_x
=\underline{H}_v
$$

is bar invariant, as required. □

## 8. Two masks of the same degree

We return to the word $12321$ for $4231$ in $S_4$, using one-line notation and swapping positions by right multiplication. To end at the identity one must omit the sole $3$. The two $2$ decisions must then agree, as must the two $1$ decisions. The four rows give the basis below by Proposition 5.1.

$$
\begin{array}{ccc}
\hline
\text{Mask} & \text{Defect set} & \text{Column}\\
\hline
00000 & \varnothing & 1\\
01010 & \{4\} & z_4\\
10001 & \{5\} & z_5\\
11011 & \{4,5\} & z_4z_5\\
\hline
\end{array}
$$

On these rows $z_3=0$, $z_2+z_4=0$ and $z_1+z_5=0$ by (4.2). We show directly that the generic transfer image in degree one is the line of $z_4$.

Every transfer vanishes at an endpoint with just one row. Indeed it preserves the endpoint image and kills the unit, which generates that image. Five such rows, obtained by multiplying the selected adjacent transpositions, are

$$
\begin{array}{c|ccccc}
\text{Mask}&00110&00111&01100&01110&10110\\
\text{Endpoint}&1423&4123&1342&1432&2413
\end{array}
$$

A degree-one output has the form $P+\sum_{i=1}^5 a_i z_i$ with $P$ a left linear form and $a_i$ scalars. Comparing $00110$ and $00111$ forces $a_5=0$. Comparing $01100$ and $01110$ gives $a_4=0$. Between $00110$ and $10110$ both $z_1$ and $z_4$ increase by $X_1$, and the other entries are unchanged. Hence $a_1+a_4=0$ and $a_1=0$. On the identity rows, modulo positive left degrees, only a multiple of $z_4$ remains.

To attain the line put $p=z_2$, $r=z_2+z_4$ and let $H$ be the $R$-subalgebra generated by $z_1,z_3,r,z_5$. Every element of $B$ has the form $f+gp$ with $f,g\in H$, since $z_4=r-p$ and $p^2=(X_2+z_1)p$. Consider

$$
f+gp\longmapsto g(p+X_3-z_3).\tag{8.1}
$$

For well-definedness suppose $f+gp=0$. On rows selecting $3$, $z_3=X_3+p$, so the output vanishes. On other rows flip positions $2$ and $4$ together. Their letters are equal with no selected letter between them, so the total $r$ and the prefix before the last letter stay fixed. All generators of $H$ are unchanged, while $p$ exchanges $0$ and $X_2+z_1\ne0$. Subtraction gives $g=0$ on these rows. Lemma 4.1 proves well-definedness. The map is degree-preserving and $H$-linear, kills the unit and commutes with the slides, which multiply by $z_1+z_5,r,z_3\in H$.

The restrictions of the outputs on $z_4$ and $z_4z_5$ are $z_4-X_3$ and $(z_4-X_3)z_5$ respectively. This one specialization therefore attains the whole line in degree one and the full space in degree two. The generic image does the same, and it vanishes in degree zero. The surviving columns are $1$ and $z_5$, so the answer is $00000$ and $10001$, giving $1+q$. No polynomial value entered the calculation.

There is even a two-slot witness in the integer test for $10001$. Here $h=1$ and $N=5$. Take $\eta$ to consist of five zero transfers. At this tag assign $+1$ to $(00000,\{1\})$ and $-1$ to $(10001,\{1\})$. Set all other slots to zero. The difference kills left linear forms and $z_4$, so it kills every degree-one transfer output and satisfies (2.2). There is no singleton preceding $\{5\}$. The two entries of $z_5$ in the indicated slots are $0$ and $-1$, so the response is one. Either slot alone fails the balance for the extra letter $1$. The witness is therefore a circuit.

The calculation uses a linear system on the entire word even for one endpoint. For permutations, an individual mask and all its defects have polynomial-size descriptions. A polynomial-time decision of the membership test would place each coefficient in $\#\mathrm P$ by guessing one bit per letter and checking the endpoint, degree and membership. Finding such a decision procedure is a further question.

## AI Assistance Disclosure

OpenAI's Codex, based on GPT-6, was used in an autoresearch loop and reported this discovery to the author. It developed the construction and proof, drafted the manuscript and checked 26 supporting declarations in Lean. The proof of Theorem 1.1 is a written argument.

## References

[1] F. Brenti, [*Some open problems on Coxeter groups and unimodality*](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf), in Open Problems in Algebraic Combinatorics (2024), Problem 1.10.

[2] ProofAtlas, [*Nonrecursive Combinatorial Interpretation of Kazhdan–Lusztig Polynomials*](https://www.proofatlas.ai/open-problems/#problem-nonrecursive-combinatorial-interpretation-of-kazhdan-lusztig-polynomials), Top 500 Open Math Problems, original rank 465, rank 421 in the December 5, 2026 edition.

[3] V. V. Deodhar, [*A combinatorial setting for questions in Kazhdan–Lusztig theory*](https://doi.org/10.1007/BF00181467), Geom. Dedicata 36 (1990), 95–119.

[4] S. C. Billey and G. S. Warrington, [*Kazhdan–Lusztig polynomials for 321-hexagon-avoiding permutations*](https://arxiv.org/abs/math/0005052), J. Algebraic Combin. 13 (2001), 111–136.

[5] B. C. Jones and A. Woo, [*Mask formulas for cograssmannian Kazhdan–Lusztig polynomials*](https://arxiv.org/abs/1011.1110), Ann. Comb. 17 (2013), 151–203.

[6] F. Brenti and F. Caselli, [*Peak algebras, paths in the Bruhat graph and Kazhdan–Lusztig polynomials*](https://arxiv.org/abs/1406.7860), Adv. Math. 304 (2017), 539–582.

[7] L. Scott and T. Sprowl, [*Computing individual Kazhdan–Lusztig basis elements*](https://arxiv.org/abs/1309.7265v2), J. Symbolic Comput. 73 (2016), 244–249.

[8] N. Libedinsky and G. Williamson, [*Kazhdan–Lusztig polynomials and subexpressions*](https://arxiv.org/abs/2004.00045), J. Algebra 568 (2021), 181–192.

[9] W. Soergel, [*Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*](https://doi.org/10.1017/S1474748007000023), J. Inst. Math. Jussieu 6 (2007), 501–525.

[10] B. Elias and G. Williamson, [*The Hodge theory of Soergel bimodules*](https://doi.org/10.4007/annals.2014.180.3.6), Ann. of Math. (2) 180 (2014), 1089–1136.

[11] D. Plaza, [*Graded cellularity and the Monotonicity Conjecture*](https://arxiv.org/abs/1410.2136), J. Algebra 473 (2017), 324–351.

[12] I. Pak, [*What is a combinatorial interpretation?*](https://www.samuelfhopkins.com/OPAC/files/proceedings/pak.pdf) in Open Problems in Algebraic Combinatorics (2024).

[13] A. Björner and F. Brenti, [*Combinatorics of Coxeter Groups*](https://doi.org/10.1007/3-540-27596-7), Graduate Texts in Mathematics 231, Springer, New York (2005).

[14] M. Härterich, [*The $T$-equivariant cohomology of Bott–Samelson varieties*](https://arxiv.org/abs/math/0412337), arXiv:math/0412337 (2004).

[15] V. Shchigolev, [*Bases of $T$-equivariant cohomology of Bott–Samelson varieties*](https://arxiv.org/abs/1601.07146), J. Aust. Math. Soc. 104 (2018), 80–126.

[16] J. M. Shunia, [*Nested masks for Kazhdan–Lusztig polynomials*](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/README.md), Lean 4 supplement, [`jshunia/autoresearch`](https://github.com/jshunia/autoresearch), `ProofAtlas-465/lean`, revision [`3ebf64398ba7`](https://github.com/jshunia/autoresearch/blob/3ebf64398ba7c82bc388364da2090a6197944a97/ProofAtlas-465/lean/Audit.lean) (2026).
