# Universal finite-state computation in the carries of masked multiplication

Joseph M. Shunia

Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com)

November 22, 2026

## Abstract

At multiplier $11$, three blocks of at most ten bits program every transformation of six carries in the inverse of $X\mapsto X+(a-1)(X\mathbin{\&}E)$ on binary words. For $a=2n-1$ with $n\ge3$, we determine the group of permutations induced on the lower $n$ carries up to a finite sign test. It is symmetric for even $n$, affine for odd $n$ with $n-1$ a power of two and contains the alternating group in every other case. Every transformation on $n-1$ carries is realizable. The proof constructs a shuffle and elementary moves from affine residue maps followed by integer halving. With independently supplied mask and target, the inverse is in uniform functional $\mathrm{ACC}^0$ for fixed odd $a\le9$ and complete for uniform functional $\mathrm{NC}^1$ for fixed odd $a\ge11$ under one-call uniform threshold reductions. A binary-prefix simulation gives an infinite family of complete multipliers even when all selected product bits are prescribed to be one.

**2020 Mathematics Subject Classification:** 68Q15 (primary), 20M20, 68Q45 (secondary).

**Keywords:** masked inversion, carry automata, transformation monoids, arithmetic terms, circuit complexity.

## Three short instructions for a carry

Choose the mask $E=511$ and the target $Y=522$ for a ten-bit block. Suppose the incoming carry is $t=4$. For multiplier $11$ the block must solve

$$
4+X+10(X\mathbin{\&}511)\equiv522\pmod{1024}.
$$

It gives $X=978$. Indeed $978\mathbin{\&}511=466$, and $4+978+10\cdot466=522+5\cdot1024$. The outgoing carry is $5$. With incoming carry $5$ the same block gives $X=47$ and outgoing carry $0$. This is one instruction of a six-state machine.

For odd $a\ge1$, define $I_a(E,Y;K)$ to be the unique $X$ in $[0,2^K)$ such that

$$
\tag{1.1}
     X+(a-1)(X\mathbin{\&}E)\equiv Y\pmod{2^K}.
$$

Here $K\ge1$, $E,Y$ are $K$-bit words with leading zeros allowed, and $\&$ denotes bitwise AND. Equivalently, one can supply the explicit modulus $2^K$. Two candidate words that first differ at bit $i$ give weighted sums differing by an odd multiple of $2^i$, since each positional weight is $2^i$ times either $1$ or $a$. This gives injectivity and hence bijectivity.

A block consists of equally long strings of mask and target bits, read from the least significant end. A set of $q$ carries is *universal* if every map from the set to itself is induced by a block. Intermediate carries can leave the set. Each letter of any deterministic automaton on these $q$ states can then be replaced by its own fixed block.

**Theorem 1.1.** Let $a=2n-1$, $n\ge3$. There is a universal set of $n-1$ carries. If $n$ is even, there is a universal set of $n$ carries and none larger. For $a=2^h+1$, $h\ge3$, the largest universal set has exactly $n-1$ carries.

For odd $n$ with $n-1$ having an odd factor greater than one, all even permutations and all nonbijective maps on the lower $n$ carries are realizable. A finite sign test decides whether the odd permutations occur as well. At multiplier $45$, for example, *exactly* the odd permutations are missing on the lower $23$ carries.

**Theorem 1.2.** For $a=1,3,5,7,9$, the inverse $I_a$ belongs to DLOGTIME-uniform functional $\mathrm{ACC}^0$. For every fixed odd $a\ge11$, it is complete for DLOGTIME-uniform functional $\mathrm{NC}^1$ under one-call reductions with functional uniform $\mathrm{TC}^0$ preprocessing and postprocessing.

Small multipliers therefore have fixed terms in Volkov's arithmetic basis for functional uniform $\mathrm{TC}^0$ \[1\]. For every fixed odd $a\ge11$, such a term exists exactly if functional uniform $\mathrm{TC}^0$ equals functional uniform $\mathrm{NC}^1$. The threshold here concerns the carry computation that the inverse can express. The equality of those circuit classes remains open.

The masked-weight inverse and its explicit multiplier-three construction were developed in Shunia's arithmetic-term compendium \[2\]. A later project note \[3\] treats the related submask problem in which every selected bit of the product is prescribed to be one. It exhibits $S_5$ for multiplier $13$ and establishes small-constant upper bounds through $11$ for that problem. Section 6 supplies a transfer between multipliers in the submask model. For the independent-target inverse, the arithmetic content of Theorem 1.1 is the construction of a cycle, a shuffle and a one-point move, a construction of three-cycles on consecutive blocks, and an obstruction when $a-1$ is a power of two. Permutation groups of graph puzzles and their flow semigroups have a general theory \[4\], and perfect shuffles have been studied by Diaconis, Graham and Kantor \[5\]. We give the short group argument for the particular moves the carries realize.

## The cycle, the shuffle and the one-point move

Write $[r]_a$ for the least nonnegative residue of $r$ modulo $a$. Let $t$ be the incoming carry, $e$ the mask bit and $y$ the target bit. With $w=1+(a-1)e$ the input bit $x$ and outgoing carry $t'$ are forced by

$$
\tag{2.1}
 x=y\mathbin{\oplus}(t\bmod2),\qquad t'=(t+wx-y)/2.
$$

Starting with $t=0$, one has $0\le t<a$ throughout. For $e=1$ the step is $t\mapsto[2^{-1}(t-y)]_a$ for $a>1$. For $e=0$ it is $\lfloor t/2\rfloor$ when $y=1$ and $\lceil t/2\rceil$ when $y=0$. These formulas also show that every claimed state output corresponds to the inverse bits in (1.1).

The two masked steps generate the affine group

$$
G=\{t\mapsto[ut+b]_a:\ u\in\langle 2\rangle,\ b\in\mathbb Z/a\mathbb Z\}.
$$

Indeed, the inverse of a permutation of a finite set is a nonnegative power of it. Composing the inverse of the $y=0$ step with the $y=1$ step gives translation by $-1$. In particular every state is reachable from zero. Unmasked halving has image $S=\{0,\ldots,n-1\}$.

**Lemma 2.1.** On $S$ there are blocks inducing a cycle $R:x\mapsto x+1\bmod n$, an elementary move $U:n-1\mapsto0$ fixing all other states, and a permutation $P$ fixing $0$ and taking $1$ to $2$.

*Proof.* Put $b=0$ for odd $n$ and $b=1$ for even $n$. Use the three maps

$$
\tag{2.2}
  R(x)=\left\lfloor\frac{[2x+2]_a}{2}\right\rfloor,\qquad
  U(x)=\left\lfloor\frac{[2x+1]_a}{2}\right\rfloor,\qquad
  P(x)=\left\lfloor\frac{[4x+b]_a}{2}\right\rfloor .
$$

Each is a masked affine block followed by unmasked floor halving. For $R$ and $U$ only $x=n-1$ wraps past $a-1$. When $n$ is odd, $P(x)=2x\bmod n$. When $n$ is even, $P$ sends the first $n/2$ positions in order to the even positions and the remaining $n/2$ in order to the odd positions. Both descriptions prove the assertion.

For $a=11$, the following are literal instructions. The entries at right are the outgoing carries for the six possible incoming carries, in order.

$$
\begin{array}{c|rrr|rrrrrr}
 &K&E&Y&0&1&2&3&4&5\\\hline
 R&10&511&522&1&2&3&4&5&0\\
 U&10&511&517&0&1&2&3&4&0\\
 P& 9&255&264&0&2&4&1&3&5
\end{array}
$$

For example, the first nine mask bits of $R$ are one, with low target $10$. Their affine map is $[2^{-9}(t-10)]_{11}=[2t+2]_{11}$. Its final bit divides by two and takes the floor. The same calculation with low target $5$ gives $U$. For $P$ there are eight initial masked bits, with low target $8$.

**Proposition 2.2.** Every transformation on $H=\{1,\ldots,n-1\}$ is realized. For even $n$, every transformation on $S$ is realized.

*Proof.* Write $i\to j$ for a transformation that moves $i$ to $j$ and fixes all other positions in $S$. Conjugating $U$ by rotations gives every $i\to i+1$ with subscripts modulo $n$. Conjugating $0\to1$ by $P$ gives $0\to2$, and rotation gives every $i\to i+2$.

Put $m=n-1$ and place a labeled token at each site of $H$, leaving site $0$ vacant. Move $m\to0$, then $m-1\to m$, continuing down to $1\to2$ and finally $0\to1$. Each move enters the vacancy. The tokens undergo $C=(1\,2\,\cdots\,m)$ and the vacancy returns to $0$. Replacing the first two moves by $m-1\to0$ leaves the same vacancy after that part of the route. Now the final tokens at sites $1$ and $m$ are exchanged relative to the first tour. Thus both $C$ and $(1\,m)C$ are realized. The cycle and its neighboring transposition generate all permutations of $H$.

For even $n$, the cycle $PRP^{-1}$ lists the even sites in order followed by the odd sites in order. Relative to $R^2$ its last even site goes to $1$ and its last odd site to $0$. Therefore $PRP^{-1}=(0\,1)R^2$ and $R,P$ generate all permutations on $S$ itself.

On either set the elementary move $1\to2$ is available. Conjugating it gives any one-point move. Given a function, choose one representative of each nonempty fiber. Move each other point of that fiber to its representative, then apply a permutation taking the representatives to their prescribed, distinct output values. This realizes the function.

## How many states can one program?

Any word containing an unmasked step has rank at most $n$, where rank is the number of possible outputs on the entire carry space. The words of full rank lie in $G$. This group is solvable because its translation subgroup and its multiplier quotient are abelian. If $q>n$ and $q\ge5$, every word inducing a permutation on $q$ distinguished states must act through $G$. The restrictions of the setwise stabilizer in $G$ form a solvable group, whereas $S_q$ is nonsolvable. This gives the upper bound for even $n\ge4$.

**Lemma 3.1.** If $a=2^h+1$, $h\ge3$, every block mapping $S$ bijectively to itself acts on $S$ by an affine permutation modulo $n$.

*Proof.* Consider a segment consisting of a masked affine map followed by unmasked halving. It suffices to analyze $f(x)=\lfloor[ux+b]_a/2\rfloor$ with $0\le b<a$, $u=2^j$, $0\le j<h$. In fact $2^h=-1\bmod a$, so the other multipliers are the negatives of these powers. Reversing the input order $x\mapsto n-1-x$ changes the sign and only changes $b$. Ceiling halving follows from $\lceil r/2\rceil=n-1-\lfloor(a-1-r)/2\rfloor$ for $0\le r<a$. The reversals are affine on $S$ modulo $n$.

For $u=1$, the image before halving is a cyclic interval of length $n\ge5$. It contains an entire pair $2i,2i+1$. Indeed the longest run through the singleton $a-1$ avoiding such a pair is $a-2,a-1,0$, and away from the singleton any three consecutive residues contain a pair. Thus $f$ loses rank.

For $u\ge2$ let $q=2^{h-j}$, so $uq=a-1$ and $q\le n-1$. For $0\le x\le n-1-q$ the residues from $x$ and $x+q$ are $r=[ux+b]_a$ and $[r-1]_a$. An odd $r$ would collapse this pair. All the residues $[ux+b]_a$ for this consecutive run of $x$ must therefore be even. Increments by the even number $u<a$ change parity whenever they wrap modulo the odd number $a$. This forces $b$ even and

$$
b+u(n-1-q)<a,\qquad u(n-1-q)=(u/2-1)(a-1).
$$

For $u\ge8$ this is impossible. For $u=4$ it forces $b=0$, yielding $2x\bmod n$. For $u=2$ every even $b$ gives the rotation $x+b/2\bmod n$. All bijective returns of this form are affine.

A block returning $S$ bijectively to itself must keep all $n$ states distinct at every stage. Immediately after each unmasked step its image is therefore all of $S$. This splits the word into returns just analyzed and a final masked affine segment preserving $S$. Append $x\mapsto\lfloor[2x]_a/2\rfloor$, the identity on $S$, to that final segment. The combined segment is another analyzed return and has the same restriction. This also covers a block with no unmasked bit. The slopes obtained are generated by $2$ and $-1$. Since $2^{h-1}=-1\bmod n$, and $R,P$ give translation and doubling, the exact group consists of $x\mapsto 2^jx+c\bmod n$.

Any universal $n$-element carry set $V$ for $n\ge5$ would realize $S_n$. Some permutation word on $V$ must contain an unmasked step, since $G$ is solvable. Its full image is exactly $V$, of size $n$. The last unmasked step and the masked suffix show $V=g(S)$ for some $g\in G$. Conjugating by $g$ transfers its permutations to $S$. The affine group on $\mathbb Z/n\mathbb Z$ is solvable even for composite $n$. Lemma 3.1 therefore excludes $V$ for $a=2^h+1$. Proposition 2.2 realizes $n-1$, finishing Theorem 1.1.

## Producing three-cycles at an odd factor

**Theorem 4.1.** Suppose $n$ is odd and $n-1$ has an odd factor greater than one. The permutations induced on $S$ contain $A_n$ and every nonbijective map on $S$ is realizable. The group is $S_n$ precisely when one of the permutations

$$
x\longmapsto \left\lfloor\frac{[ux+b]_a+\epsilon}{2}\right\rfloor
 \quad (u\in\langle2\rangle,\ 0\le b<a,\ \epsilon\in\{0,1\})
$$

on $S$ has odd sign.

*Proof.* Write $n-1=Mk$ where $M$ is a power of two and $k\ge3$ is odd. Multiplication by $M$ modulo $n$ is available by iterating $P$. Divide $S$ into $M$ consecutive blocks of $k$ sites and a final singleton. We will double the coordinate inside every block while keeping the blocks in place.

Write $x=ik+j$ with $0\le i<M$, $0\le j<k$, allowing also $(i,j)=(M,0)$ for the singleton. Consider the available instruction $F(x)=\lfloor[4Mx+1]_a/2\rfloor$. Subtracting $2ia$ leaves $4Mj+1-2i$. For $j=0$ the resulting floor after reduction is $0$ if $i=0$ and $n-i$ otherwise. For $1\le j\le(k-1)/2$ the remainder lies in $(0,a)$ and the floor is $2Mj-i$. For $(k+1)/2\le j<k$ the remainder before reduction lies in $[a,2a)$, giving $M(2j-k)-i$. In every case

$$
F(x)\equiv M[2j]_k-i
       \equiv M(ik+[2j]_k)\pmod n .
$$

Thus composing $F$ with the inverse of multiplication by $M$ gives the blockwise permutation $H(ik+j)=ik+[2j]_k$ and fixes the singleton.

Put $B=R^{-k}HR^k$. The maps $B$ and $H$ agree before the final $k+1$ sites. Number these last sites $0,\ldots,k$ temporarily. On this interval $H$ doubles modulo $k$ on $0,\ldots,k-1$ and fixes $k$. The shifted map $B$ fixes $0$ and takes $j\ge1$ to $1+[2(j-1)]_k$. It follows that $BH^{-1}$ fixes $0$, sends $1$ to $k$ and sends $j$ to $j-1$ for $2\le j\le k$. We have isolated a cycle on $k$ consecutive sites.

Inverting this cycle and conjugating by rotations yields each $C_i=(i\,\, i+1\,\,\cdots\,\, i+k-1)$, indices modulo $n$. The product $C_i C_{i+1}^{-1}$ is a three-cycle on $\{i,i+1,i+k\}$. The triples form a connected hypergraph, since every neighboring pair belongs to one. Their three-cycles generate $A_n$. To see this directly, start with one triple. If a new triple meets a set already carrying its alternating group in two points, conjugation supplies the three-cycles adjoining the third point: the alternating group on at least three points is transitive on unordered pairs, and both cycle orientations are available. If the intersection has one point and $v,w$ are new, conjugation gives $(b\,v\,w)$ and $(c\,v\,w)$ for distinct old $b,c$. Their quotient is a three-cycle on $\{b,c,v\}$. Adjoin $v$, then $w$, by the two-point argument.

Consequently every ordered pair of distinct sites can be carried to every other by an even permutation. All one-point moves follow by conjugation. In the fiber construction of Proposition 2.2, a nonbijective map has a fiber with two elements $v,w$, one of them the chosen representative. If the final permutation is odd, exchange their roles as representatives and precompose that permutation with $(v\,w)$. This gives the same map with an even final permutation. Finally the decomposition by unmasked returns in Lemma 3.1 applies for any $a$. All factor permutations are drawn from the displayed list, so the sign test is both necessary and sufficient.

For $a=45$, $n=23$, this test has a small exact instance. For each $\epsilon$, the only multipliers $u$ giving bijections are $2,4,8$, with respectively $23,1,3$ offsets, all of even sign. These counts can be verified by listing $u=2^j\bmod45$ for $0\le j<12$ and $0\le b<45$, testing whether the $23$ outputs are distinct, and taking the parity of the number of inversions of each surviving list. Thus the transformations on $S$ consist of $A_{23}$ together with all singular transformations. For the remaining small odd size $n=3$, the rotation and doubling already generate $S_3$, which is also the affine group modulo three.

## The parallel complexity of the inverse

For fixed $a$, balanced products of the finitely many transition tables compute the incoming carry at each position in logarithmic depth. Equation (2.1) recovers its output bit. This gives the uniform functional $\mathrm{NC}^1$ upper bound.

For the smaller constants, examine a subgroup of the carry transformation monoid. Its identity is an idempotent $e$. Each member $g=ege$ acts bijectively on the image of $e$ and is determined by this restriction. If $a\le7$ then $n\le4$. A subgroup whose identity has rank at most four embeds in $S_4$ and is solvable. Every higher-rank group lies in $G$, since no unmasked word has that rank. The case $a=1$ is the identity inverse.

For $a=9$ it remains to consider rank five. The image of an identity of rank five is $g(S)$ by the last-unmasked-step argument. Conjugating to $S$ and applying Lemma 3.1 puts this group inside the affine group modulo five. All its subgroups are solvable. These alternatives exhaust the possible ranks because a group element has the same rank as its group identity.

Word evaluation for a fixed monoid all of whose subgroups are solvable is in uniform $\mathrm{ACC}^0$ \[6, 7\]. Relativizing each state test to a prefix (or filling the unused suffix with the identity) computes all carries in parallel. This proves the small-multiplier assertion in Theorem 1.2.

For $a\ge11$, $H$ has at least five sites. Encode a width-five permutation branching program on the first five, fixing the others. By Barrington's theorem and its uniform form \[8, 7\], the program product can represent a decision by the identity or a fixed five-cycle, which we choose to send $1$ to $2$. Each instruction uses a fixed carry word for its chosen permutation. Initialize $t=1$ from zero by a masked translation. One final bit with $y=0$ returns $t\bmod 2$ as the inverse bit, distinguishing the two outcomes.

For a polynomial-length output concatenate one such program per output bit. Repeated unmasked floor halvings reset any carry to zero in $\lceil\log_2 a\rceil$ steps. There are finitely many dictionary words with constant lengths since $a$ is fixed. Their starting positions are prefix sums of lengths, computable in uniform $\mathrm{TC}^0$, along with the positions of the answer bits. Padding at the high end fixes the total output width of the preprocessing circuit. This gives one call for the whole function, and completes the proof.

## When all selected product bits are one

For an odd $D>1$ let $J_D(M)$ be the unique submask $Z$ of $M$ satisfying $(DZ)\mathbin{\&}M=M$. Its least-significant-first construction starts with carry $c=0$. When the mask bit is zero, the chosen bit is zero. Otherwise the chosen bit makes $c+Dz$ odd. In state coordinates $v=c+1\in\{1,\ldots,D-1\}$ the zero and one transitions are respectively

$$
v\mapsto\lceil v/2\rceil,\qquad A_D(v)=[2^{-1}v]_D .
$$

The one transition outputs $v\bmod2$. This is also the selected part of (1.1) at target $2^K-1$: on unselected positions the full inverse fills the bit to produce target one, leaving exactly $\lfloor c/2\rfloor$ as outgoing carry. Thus fixing the target restricts the available carry instructions.

**Theorem 6.1.** Let odd $d,D>1$ satisfy $D=2^s d+h$ with $0\le h<2^s$. On the distinguished states $1,\ldots,d-1$, blocks of the $D$-transducer simulate both transitions of the $d$-transducer. There is a one-call uniform $\mathrm{TC}^0$ reduction from $J_d$ to $J_D$ with encoded length $O_{d,D}(K)$ on $K$-bit masks.

*Proof.* Put $Q=2^s$ and $v_D=\operatorname{ord}_D(2)$. Take $e$ to be the least nonnegative residue of $-(s+1)$ modulo $v_D$. Read $e$ ones followed by $s$ zeros. For $1\le z<d$ set $r=[2z]_d$ and $j=\lfloor 2z/d\rfloor$. Then $1\le r<d$, $j\in\{0,1\}$ and

$$
2Qz=jD+Qr-jh,\qquad 0<Qr-jh<D .
$$

The ones multiply the state by $2Q$ modulo $D$. The zeros take the ceiling after division by $Q$. Since $0\le jh<Q$, the result is exactly $r$. The block realizes doubling modulo $d$. Repeating it $\operatorname{ord}_d(2)-1$ times gives $A_d$. A single zero already acts as the desired zero transition.

Precede each simulated letter with $v_D$ ones. These restore the state, and the first such bit reports its parity. Take that bit for an original one, and return zero for an original zero. Each source letter has a bounded-length encoding for fixed $d,D$. Prefix sums of those lengths locate the probe bits and construct the word in uniform $\mathrm{TC}^0$. A final high sentinel can retain leading padding without affecting earlier bits.

For example, take $d=13$, $D=27$. Sixteen ones and one zero take state $8$ to $\lceil[32]_{27}/2\rceil=3=[16]_{13}$. At $d=13$ the blocks of three and nine ones, each followed by zero, act on $\{1,\ldots,6\}$ as $P=(1\,3)(2\,5\,6)$ and $Q=(1\,4\,3\,6\,5)$ \[3\]. The conjugates of $P^3=(1\,3)$ by $Q$ generate all permutations of the five states moved by $Q$. Starting at $1$ and probing with a final one distinguishes identity from $Q$ by parity. Resets by zeros and the same branching-program argument give functional $\mathrm{NC}^1$ completeness. Theorem 6.1 passes this to every fixed odd $D$ whose binary expansion starts with $1101$. For each bit length at least five, exactly one eighth of the odd words of that length have this prefix. The complexity of the prescribed-one inverse on other prefixes remains a separate classification problem.

## AI Assistance Disclosure

OpenAI's GPT-6.2 Astra was used in an autoresearch loop and reported this discovery to the author.

## References

1. S. A. Volkov, *Finite bases with respect to the superposition in classes of elementary recursive functions*, dissertation, 2016. [arXiv:1611.04843](https://arxiv.org/abs/1611.04843).
2. J. M. Shunia, *Arithmetic Terms, Packed Computation, and the Polynomial-Time Basis Problem*, research manuscript, 2026, parts on masked inversion and feedback.
3. Research notes prepared for J. M. Shunia, *Bitwise AND, Masked Inversion, and Short Single-Fold Diophantine Graphs*, November 13, 2026, section on fixed multiplier $13$.
4. G. Horváth, C. L. Nehaniv and K. Podoski, *The maximal subgroups and the complexity of the flow semigroup of finite (di)graphs*, Theorem 1. [arXiv:1705.09577](https://arxiv.org/abs/1705.09577).
5. P. Diaconis, R. L. Graham and W. M. Kantor, The mathematics of perfect shuffles, *Adv. Appl. Math.* **4** (1983), 175--196. [doi:10.1016/0196-8858(83)90009-X](https://doi.org/10.1016/0196-8858(83)90009-X).
6. D. A. M. Barrington and D. Thérien, Finite monoids and the fine structure of $\mathrm{NC}^1$, *J. ACM* **35** (1988), 941--952. [doi:10.1145/48014.63138](https://doi.org/10.1145/48014.63138).
7. D. A. M. Barrington, N. Immerman and H. Straubing, On uniformity within $\mathrm{NC}^1$, *J. Comput. System Sci.* **41** (1990), 274--306, Corollary 10.2. [doi:10.1016/0022-0000(90)90022-D](https://doi.org/10.1016/0022-0000(90)90022-D).
8. D. A. Barrington, Bounded-width polynomial-size branching programs recognize exactly those languages in $\mathrm{NC}^1$, *J. Comput. System Sci.* **38** (1989), 150--164. [Author's copy](https://people.cs.umass.edu/~barring/publications/bwbp.pdf).
