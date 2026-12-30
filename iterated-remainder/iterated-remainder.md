# An arithmetic basis for polynomial time with one iterated remainder

**Joseph M. Shunia**  
Independent researcher, Ann Arbor, Michigan, United States. [jshunia@gmail.com](mailto:jshunia@gmail.com).  
December 17, 2026.

## Abstract

We prove that the class $\mathrm{FP}$ of polynomial-time computable functions on the nonnegative integers has the substitution basis

$$
 \{+,\ \div,\ \mathbin{\&},\ G,\ I\},\qquad
 G(x)=2^{\lfloor\log_2(x+1)\rfloor^2}.
$$

Here $\div$ denotes integer division and $\mathbin{\&}$ bitwise conjunction. The iterated remainder $I(a,z)$ is obtained by starting with $a$ and taking successive remainders modulo the integers in the list encoded by $z$. In fact, every $f\in\mathrm{FP}$ has the form $f=I(U,V)$, where $U$ and $V$ are terms over the first four operations. For a single positive input $x$ of binary length $b$ we obtain the sharper form $f(x)=I(2^{W_b}x,Z_b)$. Two fixed terms evaluated at the word $2^b-1$ of $b$ ones give the shift factor $2^{W_b}$ and the code $Z_b$ for the list of moduli. One may require decreasing moduli of binary weight two and quotients in $\{0,1\}$. We also give forms with pairwise coprime moduli and with a strict decrease of the remainder at every division. Replacing $I$ by the function assigning to $n$ the least $x$ such that $2<x<n^{1/4}$ and $(nx)\mathbin{\&} n=n$, or zero if no such $x$ exists, gives a basis for $\mathrm{FP}^{\mathrm{NP}}$.

**2020 Mathematics Subject Classification:** 68Q15 (primary), 03D15, 68Q05 (secondary).

**Keywords:** polynomial time, iterated remainder, substitution bases, Euclidean algorithm.

## 1. Introduction

Jones and Matijasevich [1, Problem 1] asked whether the polynomial-time computable functions on the nonnegative integers admit a finite substitution basis consisting of natural arithmetic operations. The existence of a finite basis is due to Muchnik, and Jones and Matijasevich showed that a single binary function suffices [1, Theorems 2 and 3]. The definition of their binary function incorporates a bounded simulation of a register machine.

For the Kalmár elementary functions, Prunescu, Sauras-Altuzarra and Shunia [2] proved that addition, integer remainder and exponentiation to base two form a substitution basis. Exponentiation to base two is excluded in the polynomial-time case, since the binary expansion of $2^x$ has $x+1$ digits.

We prove that adjoining iterated remainder to Volkov's arithmetic basis for first-order functions with majority [3] gives a substitution basis for polynomial time. Our main result is a normal form in which iterated remainder occurs only once.

Let $f$ be a polynomial-time computable function from the positive integers to the nonnegative integers. For each $b\ge1$ there are positive integers $W$ and $m_0>\cdots>m_{t-1}$ such that

$$
 f(x)=\bigl(\cdots((2^W x\bmod m_0)\bmod m_1)\cdots\bigr)
               \bmod m_{t-1}
       \qquad (2^{b-1}\le x<2^b).
$$

Thus one may append the same number of zeros to every $b$-bit integer and perform the same divisions in the same order. The last remainder gives the whole value of $f$. Moreover, each modulus is a sum of two distinct powers of two and each quotient is zero or one.

For the basis problem it is essential that the representation be uniform in $b$. Two fixed arithmetic terms, evaluated at the word $2^b-1$ of $b$ ones, give the factor $2^W$ and an integer coding the entire list of moduli. The terms depend on $f$ alone. All information about $x$ beyond its length enters the calculation through the single factor $x$ in the initial dividend.

If the moduli are decreasing powers of two, the last reduction alone suffices. With two ones allowed in each modulus, eliminating iterated remainder from the basis is already equivalent to the equality of $\mathrm P$ and DLOGTIME-uniform $\mathrm{TC}^0$ (Corollary 7.6).

A quotient of zero leaves the dividend unchanged. One may ask whether all the divisions can be made effective on every input of the given length. With binary quotients this would leave only the map $x\mapsto 2^Wx-\sum_jm_j$. Allowing larger quotients, we obtain strict descent at every step with the same bounds on the shift and list length. The largest quotient can be kept of order $2^{b/2}$, which is best possible for lists of two or more moduli.

A different choice of moduli makes them pairwise coprime. We scale the dividend and all the moduli by the same factor, then diminish each scaled modulus by a small fixed amount. The quotients stay unchanged, and one last division removes the accumulated error. This construction sacrifices the restriction to two ones. In fact, a list satisfying both restrictions can be evaluated in DLOGTIME-uniform $\mathrm{TC}^0$ when all but the first and last quotients are binary (Proposition 8.3).

The proof of the first normal form builds on the circuit simulation of Karloff and Ruzzo [4, pp. 195–198], who proved that deciding whether the last remainder is zero is $\mathrm P$-complete. In their construction each input bit is copied in advance to all its destinations, and the destinations of each gate are marked by ones in a modulus. The principal difficulty in obtaining the normal form above is to supply a bit to arbitrarily many gates with only one copy of the input and two ones in each modulus. We use the identity

$$
                 2^h-2^l=\sum_{i=l}^{h-1}2^i\qquad (h>l).
$$

By arranging for the subtraction to occur precisely when the bit to be copied is one, we obtain all the required copies in a single borrow.

## 2. The basis and the normal form

We write $\mathrm{FP}$ for the polynomial-time computable functions of fixed finite arity on $\mathbb{N}=\{0,1,\ldots\}$, with arguments and values in binary. We allow constants and projections in forming terms and write $\langle\mathcal B\rangle$ for the functions represented by terms over $\mathcal B$. Thus $\mathcal B$ is a *substitution basis* for $\mathrm{FP}$ if $\langle\mathcal B\rangle=\mathrm{FP}$.

Volkov [3, p. 12 and Theorem 2] proposed obtaining a basis for $\mathrm{FP}$ by adjoining a suitable complete function to his five operations. Mazzanti [5, Theorem 6.1] obtained such a basis using simultaneous instances of Boolean circuit value. Our result leaves open whether the four functions proposed by Jones and Matijasevich [1, eq. (24)] suffice.

With a translation by one in Volkov's growth function we take

$$
\mathcal{A}=\{+,\ \mathbin{\dot{-}},\ \mathbin{\&},\ \div,\ G\},\qquad
 G(x)=2^{\lfloor\log_2(x+1)\rfloor^2}.\tag{2.1}
$$

Here $x\mathbin{\dot{-}} y=\max(x-y,0)$, $\mathbin{\&}$ denotes bitwise conjunction and $\div$ integer division. We put $x\div0=0$ and $x\bmod0=x$. Writing $\ell(x)$ for binary length, with $\ell(0)=0$, we have $\ell(G(x))\le\ell(x)^2+1$. We measure running time in $1+\sum_i\ell(x_i)$ and number bits from zero at the right.

To make iterated remainder a binary operation we use blocks of $w=\ell(a+1)$ bits, where $a$ is the initial dividend. Put $D=2^w$. For $z>0$ write

$$
z=eD^t+\sum_{j=0}^{t-1}(m_j-1)D^j,\qquad
 1\le e<D,\quad 1\le m_j\le D .\tag{2.2}
$$

Discard the leading digit $e$ and use the remaining digits, starting at the right, to form the *iterated remainder*

$$
 r_0=a,\qquad r_{j+1}=r_j\bmod m_j,\qquad I(a,z)=r_t .
$$

An empty list returns $a$, and we put $I(a,0)=a$. In our constructions $e=1$, so that $\ell(z)=wt+1$.

**Theorem 2.1 (Arithmetic basis).** For each fixed arity,

$$
\mathrm{FP}=\langle\mathcal{A}\cup\{I\}\rangle
    =\{I(U,V):U,V\in\langle\mathcal{A}\rangle\}.\tag{2.3}
$$

In the representation $I(U,V)$ one may require simultaneously

$$
m_0>\cdots>m_{t-1},\qquad
 m_j=2^{h_j}+2^{l_j}\quad(h_j>l_j\ge0),\qquad
 r_j<2m_j.\tag{2.4}
$$

One may also omit truncated subtraction from $\mathcal{A}$.

The restriction on binary weight concerns $m_j$ itself. Its stored digit $m_j-1$ can have many ones. The last inequality makes every division a comparison followed by at most one subtraction.

**Theorem 2.2 (Shifted input).** Let $f$ be a polynomial-time function from the positive integers to $\mathbb{N}$. For each $b\ge1$ there are $W_b\ge1$ and $Z_b$ such that

$$
f(x)=I(x\,2^{W_b},Z_b)\qquad(2^{b-1}\le x<2^b).\tag{2.5}
$$

The list satisfies (2.4). Both $2^{W_b}$ and $Z_b$ are fixed $\mathcal{A}$-terms in the unary word $2^b-1$, itself an $\mathcal{A}$-term in $x$. For a fixed multitape machine computing $f$ within a polynomial clock $T=T(b)\ge b+2$, one can arrange

$$
b+W_b=O(T\log T),\qquad t=O(T\log T),\qquad
 \ell(Z_b)=O(T^2\log^2 T).\tag{2.6}
$$

A polynomial clock may be taken to be an integer polynomial in $b$. Section 6 also treats polynomially bounded clocks constructible in uniform constant-depth threshold circuits. The bounds in (2.6) apply to the two arguments of $I$. Intermediate subterms used in their construction can be longer.

The exclusion of zero in (2.5) is necessary when $f(0)>0$, since $I(0,z)=0$. On all of $\mathbb{N}$ one may apply the theorem to $y\mapsto f(y-1)$ at $y=x+1$.

There is a second choice of moduli in (2.5). In this version we retain all the original quotients between two additional divisions.

**Theorem 2.3 (Pairwise coprime moduli).** In Theorem 2.2 one may replace (2.4) by the conditions that the moduli decrease strictly, that they are pairwise coprime, and that each quotient except possibly the first and last is zero or one. The shift factor and the code are again fixed $\mathcal{A}$-terms in $2^b-1$. In place of (2.6), with $H=T\log T$, one has

$$
       b+W_b=O(H^3),\qquad t=O(H),\qquad \ell(Z_b)=O(H^4).
$$

**Theorem 2.4 (Strict descent).** In Theorem 2.2 one may replace (2.4) by

$$
             2r_{j+1}<r_j\qquad(0\le j<t)
$$

for every $b$-bit input. The bounds (2.6) still hold, and every quotient is $O(2^{b/2})$.

Sections 3 and 4 prove the circuit construction at a fixed length. The passage from circuits to terms occupies Sections 5 and 6. For the bounds in (2.6) we use the simulation of Pippenger and Fischer [6, Theorem 4]. Section 7 proves Theorem 2.4 and treats the elimination of $I$. In Section 8 we prove Theorem 2.3 and give a formula for stopping at any prescribed modulus in a Euclidean sequence. Section 9 gives a basis for $\mathrm{FP}^{\mathrm{NP}}$ by means of a masked product.

## 3. Circuits and successive remainders

We work first at a single input length. A circuit has an ordered list of gates, each using external sources or earlier gates, and an ordered list of $q\ge1$ output bits. Output $j$ has weight $2^j$. A *destination* is a gate operand or an output position. Thus a gate value used twice has two destinations. Each destination has just one source. We allow constant bits. The gate $\operatorname{NAND}(u,v)=1-uv$ suffices for every Boolean function, since tying its inputs together gives negation and negating its output gives conjunction.

### 3.1 The NAND construction

Karloff and Ruzzo [4, p. 198] also considered moduli obtained by shifting a bounded number of integers fixed by the input length. Allender, Krebs and McKenzie [7, proof of Theorem 4] observed that the decision reduction of Karloff and Ruzzo can be carried out in DLOGTIME-uniform $\mathrm{AC}^0$. We recall the gate calculation, keeping all the output bits.

Two details of the encoding will be useful. For $z>0$ the number of moduli in (2.2) is $t=(\ell(z)-1)\div w$, and the modulus at position $j$ is $1+((z\div D^j)\bmod D)$. In particular a zero digit prescribes modulus one. The block width imposes no restriction on the calculation, since a modulus larger than $a$ can always be replaced by $a+1$.

For a circuit of $g$ NAND gates reserve $s=2g+q$ bits. Put the outputs at the bottom and the two operands of each gate above them, the first gate highest. Fill destinations of external sources with their actual bits and all other destinations with ones. Let $X$ be the resulting integer. For a gate whose operand positions have weights $2B,B$, let $c$ be the sum of the weights of all its destinations. They lie below $B$, so $c<B$.

The following identity is the gate calculation of Karloff and Ruzzo [4, pp. 196–198]. For bits $u,v$ and $0\le r<B$ with $r\mathbin{\&} c=c$,

$$
\big(((2u+v)B+r)\bmod(3B+c)\big)\bmod B=r-uvc.\tag{3.1}
$$

Indeed, if $u=v=1$ the first subtraction leaves $r-c$, which is nonnegative since every set bit of $c$ is set in $r$. Otherwise the first modulus exceeds the dividend and the second leaves $r$. The subtraction clears precisely the marked positions. They were still one since no earlier gate writes to them. Induction gives the whole output word after the last pair of remainders.

For the encoding (2.2) one may start at $2^{s+1}+X$ and prepend the modulus $2^{s+1}$. This fixes $w=s+2$ and gives $2g+1$ moduli. The circuit determines all moduli. Only $X$ requires a copy of each input bit at every one of its destinations. The two argument lengths are $s+2$ and $(2g+1)(s+2)+1$.

This gives a short proof of the unrestricted normal form. Simulate a fixed one-tape machine for $T$ steps with a stationary halting state, an output region of $O(T)$ bits and a polynomial clock covering the input. Each cell of its space-time diagram is given by a fixed Boolean function of the three neighboring cells in the preceding row, with the state stored at the head. The $O(T^2)$ copies of this function have addresses consisting of a time, a cell and a local gate number. A destination test compares those addresses with a prescribed offset or tests an input bit. Thus Lemma 5.2 below gives fixed $\mathcal{A}$-terms for the two arguments of lengths $O(T^2)$ and $O(T^4)$. Section 6 improves both estimates while imposing (2.4).

**Proposition 3.1.** Suppose instead that the external sources are the constant one and the complements of the $b$ bits of $x>0$. For any $W\ge s+1$ the same circuit can be evaluated from $x2^W$ by $b+2g$ strictly decreasing moduli independent of the values of the input bits.

*Proof.* Let $c_i$ mark the destinations of the complement of bit $i$. Put $C=2^s-1-c_{b-1}$ and $R=2^{b+W-1}$. Writing $x2^W=R+y$, we have $0\le y\le R-2^W$ and $2C<2^W$. Hence

$$
                   (R+y)\bmod(R-C)=y+C.
$$

This uses the known leading one to initialize the low $s$ bits. For $i=b-2,\ldots,0$, take $B=2^{W+i}$. The current integer is $uB+r$ with $u$ the next bit, $r<B$ and $r\mathbin{\&} c_i=c_i$. Thus

$$
(uB+r)\bmod(B+c_i)=r-uc_i.\tag{3.2}
$$

For $u=0$ there is no change. For $u=1$ we have $r\ge c_i$, so one subtraction suffices. This writes every required complement. The remaining word is $X$, ready for (3.1).

For $b\ge2$ the first modulus exceeds the second since $R/2\ge 2^W>C+c_{b-2}$. The successive powers $B$ decrease by more than any increase of the masks. The last input modulus exceeds every gate modulus, also when $b=1$, since then $2^W-C>2^s$. In (3.1) each second modulus exceeds the next first modulus, which is less than $4(B/4)=B$. $\square$

For example, the OR of the two low bits of a three-bit integer is the NAND of their complements. Here $s=3$, $W=4$ and $C=7$. We get $57,36,18,7,2$. At $x=6$ the successive values are $96,39,3,3,3,1$. The same list gives zero at $x=4$. This short construction allows unrestricted binary weights. The second division in (3.1) can also have quotient two.

### 3.2 Implication with two ones per modulus

We now use implication $u\to v=1-u(1-v)$. With the constant zero it gives NAND by $u\to(v\to0)$. We shall make copies of the *failure* bit $u(1-v)$ and use (3.2) once per copy.

**Lemma 3.2.** Let $L$ be a power of two, $P=2^kL$ with $k\ge0$, and $0\le r<L$. Starting from $(32u+16v+3)P+r$, where $u,v$ are bits, the moduli

$$
48P,\quad32P+L,\quad10P,\quad6P,\quad3P\tag{3.3}
$$

give $u(1-v)(3P-L)+r$. All five quotients belong to $\{0,1\}$.

*Proof.* In the table we suppress the summand $r$ in every entry.

$$
\begin{array}{c|r|rrrrr}
 uv&\text{initial}&48P&32P+L&10P&6P&3P\\ \hline
 00& 3P&3P&3P&3P&3P&0\\
 01&19P&19P&19P&9P&3P&0\\
 10&35P&35P&3P-L&3P-L&3P-L&3P-L\\
 11&51P&3P&3P&3P&3P&0
\end{array}
$$

In the third row the second modulus leaves $3P-L+r$. This lies in $[0,3P)$ since $r<L\le P$. In the second row $19P+r<20P$. Thus each changed entry is obtained by just one subtraction, and the final entries give the assertion. $\square$

The reason for the term $L$ in the second modulus is the expansion

$$
3P-L=2P+\sum_{j=0}^{k-1}2^j L .\tag{3.4}
$$

A single borrow produces $k+1$ copies, including the copy at $2P$ when $k=0$.

**Proposition 3.3.** Consider an implication circuit with $g$ gates and $q$ outputs. Suppose each gate $i$ has $d_i\ge1$ destinations. There is an initial word of width

$$
s=q+\sum_i(d_i+5)\le 2q+7g\tag{3.5}
$$

from which $s-q$ moduli satisfying (2.4) give the output. The only variable positions of the word are the destinations of external input bits. The list depends only on the circuit.

*Proof.* Again put the outputs at the bottom and the earliest gate highest. Give gate $i$ a block of $k+6$ bits, where $k=d_i-1$. If there are $p'$ bits below the block, put $L=2^{p'}$ and $P=2^kL$. The two operands have weights $32P,16P$. Set the bits of $3P$ and leave the other nonoperand bits of this block zero. As before, initialize all gate destinations to one and all external destinations to their prescribed values.

Upon reaching this block the state has the form in Lemma 3.2. Apply (3.3) and match the copy weights in (3.4), in decreasing order, to the destinations in a fixed order. For a copy of weight $H$ and a destination of weight $d<L$ use the modulus $H+d$. The current word is $u(1-v)H+r'$ with $r'<H$. The destination is still set. By (3.2) the copy disappears and the destination receives $1-u(1-v)$. After the last transfer nothing remains of the block. This proves the assertion about the output by induction.

The five moduli in (3.3) decrease and have two ones each. The first transfer uses $2P+d<3P$. Each later decrease of the copy weight is at least $L$, greater than any increase in the offset $d$. Every transfer modulus exceeds $L$, whereas the next block has all its moduli below $L$. The quotients for the transfers are at most one. There are $5+d_i$ steps per block, and the number of destinations of gates is at most $2g+q$. This proves (3.5). $\square$

There is no need to identify unused gates. Given gate values $v_1,\ldots,v_g$, append $t_0=1$, $t_i=v_i\to t_{i-1}$, and replace one output $y$ by $t_g\to y$. All the $t_i$ are one and every gate now has a destination. If the initial word $X$ in Proposition 3.3 is supplied, starting at $5\cdot2^s+X$ with first modulus $5\cdot2^s$ fixes $w=s+3$ and preserves (2.4). The next step is to dispense with the prepared word.

## 4. Starting with a shifted input

A sparse modulus $H+d$ can send a bit to a single position that is already set. At the start all positions below the input are zero. We need to set them even when $x$ is a power of two. The first two moduli will distinguish that case and leave a nonzero two-bit field from which we can borrow.

**Lemma 4.1.** Let $b\ge2$, $p\ge1$ and $W=p+b+1$. There is a list of $b+1$ moduli satisfying (2.4) which, on every $b$-bit input $x$, takes $x2^W$ to

$$
(2^b-1-v)2^p+(2^p-1).\tag{4.1}
$$

Here $v$ is a $b$-bit word, allowing initial zeros, from which $x$ can be recovered by a circuit of $O(b)$ gates.

*Proof.* Put $n=b-2$, $N=2^n$, $D_0=2^p$, $A=2^W=8ND_0$ and $R=NA$. Write $x=2N+y$ with $0\le y<2N$. Start with the two moduli

$$
                        2R+D_0,\qquad R+2D_0 .
$$

The first dividend is $2R+yA<4R$. When $y=0$ it stays $2R$, and otherwise it becomes $yA-D_0$. In either case the second dividend is at most $2R$. The second residue is

$$
zA+A-dD_0,\qquad
 \begin{array}{c|cc}
   &z&d\\ \hline
   y=0      &N-1&2\\
   1\le y\le N &y-1&1\\
   N<y<2N &y-N-1&3
 \end{array}\tag{4.2}
$$

Indeed, for $y>0$ the second subtraction occurs exactly when $y>N$, since $A>3D_0$. The separate case $y=0$ gives $R-2D_0$. In all three cases $0\le z<N$.

Now $A-dD_0$ consists, from the top down, of $n+1$ ones, the two bits of $4-d$, and $p$ zeros. Keep the highest one in reserve. For $i=n-1,\ldots,0$ use

$$
2^i A+2^i\,4D_0 .\tag{4.3}
$$

By (3.2) these $n$ steps consume the bits of $z$ and write their complements in the $n$ positions just below the reserved one. With $\bar z=N-1-z$, the current integer is

$$
            A/2+(4\bar z+4-d)D_0 .
$$

The second summand lies in $[D_0,A/2)$. Reducing modulo $A/2+1$ therefore subtracts once. Since $4-d\ge1$, the subtraction of one sets the bottom $p$ bits and leaves the word $4\bar z+3-d$ above them. This is (4.1) with

$$
v=4z+d .\tag{4.4}
$$

The two low bits of $v$ select a row of (4.2). In those rows $y$ is respectively $0$, $z+1$ or $N+z+1$. A ripple of carries for $z+1$ and a constant number of choices per bit suffice.

All moduli have two ones. For $n>0$ the first modulus in (4.3) is less than $R$ and the others successively halve. The last exceeds $A/2+1$. When $n=0$ there are no transfers and $R+2D_0>A/2+1$. Each transfer has quotient at most one by (3.2). $\square$

To illustrate Lemma 4.1, take $b=p=3$. Then $N=2$, $A=128$ and $D_0=8$. Append the three moduli $36,18,9$ to the four given by the lemma. Each column after the second gives the remainder on division by the number at its head.

$$
\begin{array}{c|r|rrrrrrr}
 x & 128x & 520 & 272 & 160 & 65 & 36 & 18 & 9\\ \hline
 4 &512 &512&240& 80&15&15&15&6\\
 5 &640 &120&120&120&55&19& 1&1\\
 6 &768 &248&248& 88&23&23& 5&5\\
 7 &896 &376&104&104&39& 3& 3&3
\end{array}\tag{4.5}
$$

With $D=1024$, the code in (2.2) is

$$
 Z_3=D^7+8D^6+17D^5+35D^4+64D^3+159D^2+271D+519 .
$$

At $x=6$ we have $y=2$ and $(z,d)=(1,1)$. The fourth residue is $(7-5)8+7=23$. The moduli $32+4$, $16+2$, $8+1$ send the three bits of $7-5$ to the low positions, complementing each. The answer is $5$. In particular the table implements (4.4) without any separate decoding of a residue.

**Proposition 4.2.** A Boolean circuit of $g_0$ two-input NAND gates with $b\ge2$ inputs and $q\ge1$ output bits can be evaluated on $b$-bit positive integers by (2.5) and (2.4). The width is $w=b+W=O(b+g_0+q)$ and the number of moduli is $w-q$.

*Proof.* Precede the circuit by the decoder of Lemma 4.1. Convert it to implications with constants. Make each of the $b$ external bits of $v$ occur only once by passing it through $(u\to0)\to0$ and taking all its uses from the second gate. Append the chain following Proposition 3.3. The resulting circuit has $O(g_0+b)$ gates.

Let $s$ be its word width from (3.5). In the initial word there are $b$ distinct positions for bits of $v$. All other positions are prescribed constants, including the ones reserved for gate destinations. Suppose $c$ of the prescribed bits are zero. Set $p=s+c$ and apply Lemma 4.1. From high to low the result contains the complement of $v$, then $c$ ones, then $s$ ones.

Use $b$ transfers (3.2), each with a single destination in the bottom $s$ bits, to deposit the bits of $v$. Use the next $c$ ones in exactly the same way to clear the $c$ prescribed zeros. All these destinations are distinct. The remaining word is precisely the one required by Proposition 3.3. Run its list.

The first of the $b+c$ transfers has leading weight $2^{b+p-1}=A/4$ and offset below $2^s$, hence modulus below $A/2+1$. Successive leading weights decrease by at least $2^s$. The last transfer modulus exceeds $2^s$, and all gate moduli are smaller. Thus the lists join in strictly decreasing order. Their total length is

$$
           (b+1)+(b+c)+(s-q)=2b+1+p-q=w-q .
$$

Since $W\ge1$, the shifted integer is even, so $\ell(x2^W+1)=b+W$ throughout the length class. The largest modulus $2R+D_0$ is less than $2^w$. Hence (2.2) gives a common second argument of length $w(w-q)+1$. $\square$

For $b=1$ apply the construction to the two-bit input $2x$, with a circuit that ignores the appended zero. The extra shift is absorbed into $W$.

## 5. Making fixed arithmetic terms

It remains to generate the two arguments of $I$. A construction of a circuit at each length would allow arbitrary advice unless we also controlled how the circuit is specified. We give the arithmetic details of this step. They amount to the part of Volkov's basis theorem [3, Theorem 2] needed here.

### 5.1 Products, differences and lengths

**Lemma 5.1.** Multiplication and truncated subtraction are terms over $+,\div,\mathbin{\&},G$. With these operations one can also form $\ell(x)$ and $x\bmod y$ for $y>0$.

*Proof.* Put $s=x+y+2$, $M=G(16s)$. If $h=\lfloor\log_2(16s+1)\rfloor$ then $h\ge5$ and $s<2^{h-3}$, so $M>s^4$. We have

$$
xy=M\div\big((M\div x)\div y\big).\tag{5.1}
$$

For $v=xy>0$ the inner quotient is $d=\lfloor M/v\rfloor$. In $M=dv+r$ we have $r<v\le d$, whence $M\div d=v$. A zero factor gives zero by our convention.

For $t=y$ or $1$ we have $M^2\div(M+t)=M-t$ since $t^2<M$. Thus, with $F=x+(M^2\div(M+y))$,

$$
x\mathbin{\dot{-}} y=\big(F\mathbin{\&}(M^2\div(M+1))\big)\div(F\div M).\tag{5.2}
$$

Indeed $F=M+x-y$ lies strictly between $0$ and $2M$. If $x\ge y$ the mask $M-1$ extracts $x-y$ and the divisor is one. If $x<y$ the divisor is zero. Remainder follows by subtracting $y(x\div y)$ from $x$. We can now use comparisons and finite cases, since $1\div(1+x)$ detects zero.

For $x>0$ of length $b$,

$$
             G(4x)\div G(2x)=2^{(b+1)^2-b^2}=2^{2b+1}.
$$

Given $E=2^d$ with $d\ge2$, we can recover $d$ by

$$
\left(\frac{G(E)-1}{E-1}\right)\bmod(E-1)=d.\tag{5.3}
$$

The quotient is $\sum_{j<d}E^j$, and $d<E-1$. Take $d=2b+1$ and divide by two. At zero set the length to zero. $\square$

### 5.2 Counting over addresses

Call a description of bits *bounded* if it is given by a fixed formula whose indices range over $0\le i<(b+2)^C$ for a fixed integer $C$. Shorter ranges are specified by conditions in the formula. We allow the length $b$, constants, order, addition, multiplication, the relation $u=2^i$, Boolean connectives, quantifiers and counts of tuples satisfying subformulas. An input bit may also be tested. All address calculations have polynomial bounds, and $u=2^i$ is a relation between bounded indices. Counts may be nested to fixed depth. For instance, if an ordered set of gates is described this way, the index of a gate is the number of earlier gates. A sum of bounded nonnegative values $a_i$ can count pairs $(i,j)$ with $j<a_i$.

**Lemma 5.2 (Packing).** Let $x>0$ have length $b$. Suppose a word of polynomial length in $b$ has a bounded description of its bits, with zeros beyond its end. Its value is an $\mathcal{A}$-term in $x$. If the description uses only the length, it is an $\mathcal{A}$-term in $2^b-1$. The word $2^b-1$ itself is an $\mathcal{A}$-term in $x$.

*Proof.* We represent all assignments of a fixed list of variables as digits of one integer. The following details ensure that even the spacings of the digits can be made with the stated operations.

Choose a fixed $r\ge1$ sufficiently large that $B=2m$, with $m=(b+1)^{2^r}$, exceeds all the index bounds and the output length. Replace shorter ranges by guards. Put $Q=2^{2B}$. We have $2^m=G^{\circ r}(4x)$ and thus $2^B$ and $Q$ by squaring. For $u,v\ge1$,

$$
\frac{G(2^u2^v)}{G(2^u)G(2^v)}=2^{2uv}.\tag{5.4}
$$

Starting with $R_0=Q$, use $2^m$ and $R_j$ in (5.4) to form $R_{j+1}=R_j^B$. Consequently $R_j=Q^{B^j}$ is available for each fixed $j$. Here and below every exact quotient abbreviates floor division.

With $a$ variables $i_0,\ldots,i_{a-1}$ in $[0,B)$ the table for a value $h$ is the integer

$$
        [h]=\sum_{0\le i_0,\ldots,i_{a-1}<B}
            h(i_0,\ldots,i_{a-1}) Q^{\sum_{j<a}i_j B^j}.
$$

For coordinate $j$ put $R=R_j$. Three elementary lists are

$$
\begin{aligned}
 S_j&=\sum_{i<B}R^i=\frac{R^B-1}{R-1},\\
 L_j&=\sum_{i<B}iR^i=\frac{(B-1)R^B-S_j+1}{R-1},\\
 E_j&=\sum_{i<B}2^iR^i=\frac{2^B R^B-1}{2R-1}.
\end{aligned}
$$

Multiplying by $R-1$ verifies the middle identity. The product $J=\prod_{j<a}S_j$ has a one in each digit. Replacing factor $S_j$ by $L_j$ or $E_j$ gives $[i_j]$ or $[2^{i_j}]$, since each exponent has a unique expansion in base $B$. Constants and $x$ can be repeated by multiplication by $J$.

For digits $u,v<Q/2$ the table of the test $u\ge v$ is

$$
\big(((Q/2)J+[u]-[v])\mathbin{\&}((Q/2)J)\big)\div(Q/2).\tag{5.5}
$$

There is neither a carry nor a borrow between digits. This gives equality and order, as well as the test $u=2^i$. The conjunction $[x]\mathbin{\&}[2^i]$ followed by a nonzero test reads a bit of $x$. Conjunction of truth tables is bitwise AND, and negation subtracts the table from $J$.

For a count, place the variables to be counted in the highest coordinates. If $a$ lower coordinates are to be retained, reduce the truth table modulo

$$
R_a-1=Q^{B^a}-1 .\tag{5.6}
$$

The successive blocks of $B^a$ digits add in corresponding positions. For a count over $k$ variables each sum is at most $B^k$. We may choose $r$ large enough at the outset that all such bounds are below $Q/2$, even at $b=1$. Thus the sum has no carries and is strictly smaller than the modulus. This works also for $a=0$. Existential quantification tests a count for positivity. Addition of bounded indices is ordinary table addition, and the product $uv$ is the count of pairs $i<u$, $j<v$. By naming intermediate values with bound variables one needs these arithmetic relations only on indices. This proves the formula induction without using componentwise multiplication of tables.

Finally let $F=\sum_{i<B} f_i Q^i$ be the truth table of the output bits. The required integer is

$$
\big(((Q-1)F)\mathbin{\&} E_0\big)\bmod(Q-1)
                   =\sum_{i<B} f_i2^i .\tag{5.7}
$$

Indeed the multiplier fills exactly the selected digits with ones, and the last sum is smaller than $Q-1$. Taking $f_i$ to be $i<b$ produces $2^b-1$. A description depending only on $b$ may now use this word as its input. The number of variables, the number of operations per construction and the formula itself are fixed. $\square$

## 6. From machine time to list length

We need a circuit of nearly linear size in the running time, together with a bounded description of its wiring. The usual space-time diagram with one row of $O(T)$ cells per step would give $O(T^2)$ gates and a list code of $O(T^4)$ bits. We give a version of the block simulation of Hennie and Stearns [8] and Pippenger and Fischer [6, Theorems 3 and 4] that permits direct counting of the addresses.

**Lemma 6.1.** Suppose a fixed deterministic multitape Turing machine runs in $T=T(b)\ge b+2$ steps, where $T$ is polynomially bounded and has a bounded description in $b$. There is an $O(T\log T)$-gate NAND circuit with $O(T)$ output bits for its result. The ordered gate set, the source of each operand and the output positions have bounded descriptions in $b$.

*Proof.* We use tapes with a finite alphabet, one head per tape and one cell per move. Take the answer in binary from a designated starting cell on an output tape, least significant bit first, with a blank at the end. Returning the head to that cell and reversing the word if necessary costs $O(T)$ steps on a multitape machine. Freeze the machine upon halting. After the allotted time, scan the answer to the right for a fixed number of steps, emitting zeros from the first blank onwards. Thus each output position belongs to a specified step. Let $S$ be a fixed constant multiple of $T$ covering the whole schedule, including this scan.

Keep the scanned symbols in finite control and represent the two sides of each head by stacks, nearest symbol first. After writing a symbol, a right move pushes it on the left stack and pops the right stack to obtain the new scanned symbol. A left move interchanges the roles. There is at most one operation on any one stack in a step.

For each stack use levels $i=0,\ldots,\lfloor\log_2 S\rfloor$. A level has six slots, each holding $2^i$ symbols. Its occupied slots are consecutive starting at the front. Read the stack by concatenating the occupied slots from the smallest level upwards. Start with four occupied slots per level, containing the required symbols followed by blanks. This supplies at least $4S$ symbols. Perform each push or pop at the front of level zero. After step $j$, for $1\le j\le S$, service the levels satisfying $2^{i+1}\mid j$ in increasing order of $i$. The service at level $i$ is determined by its occupancy.

- With one or two slots, take the front slot of level $i+1$, split it into halves and append them in order to level $i$.

- With three or four slots, leave the levels unchanged.

- With five or six slots, join the last two slots and put the result at the front of level $i+1$.

These operations preserve the concatenation. Each service leaves three or four slots at its own level. Between consecutive services, counting the changes just before the later one, there are at most two unit changes to that level. At level zero these come from machine steps, and elsewhere from the level below. The same bound holds from initialization to the first service and after the last. Thus before any such change the receiving level has between two and five slots, and afterwards between one and six. This also covers a simultaneous service of its two neighbors, since lower levels go first. The highest level is never scheduled for service.

Use a fixed circuit for the ordinary step. In a service of level $i$, the occupancies of two levels and the type of transfer choose, for each new symbol, one of a constant number of old symbols or a blank. Indeed each possible pair of occupancies specifies a fixed permutation of the retained symbols and the locations of any blanks. The counts take constantly many bits. A constant number of gates per symbol therefore suffices, including for an idle service. The number of gates is bounded by a constant times

$$
S+\sum_{2^{i+1}\le S} 2^i
                       \left\lfloor\frac{S}{2^{i+1}}\right\rfloor
                 =O(S\log S).\tag{6.1}
$$

Here are details of the wiring. An ordinary step has an address $j$. A service has address $(j,i)$ subject to the divisibility condition above. Order them by step, ordinary step first, then by increasing level. Within a service use a constant number of substeps for the selection bits, the parallel copies and the new counts. Further indices specify the stack, level, slot, symbol offset and one of finitely many local gates. Pad each local circuit to its fixed size. These addresses and their order use only the relations of Section 5. A split or join adds or removes an offset of $2^i$. Each event writes all the slots and counts of the levels it touches, even on an idle branch. Hence a requested old slot comes from the last earlier event touching that level. This is expressed by an order comparison and the absence of an intervening such event. If there is none, the slot is initial. At initialization the number of symbols preceding level $i$ is $4(2^i-1)$, so each initial symbol is a specified input symbol or a blank. The same last-event rule applies to the finite control. All these tests concern the schedule alone. Enumerating the valid gate addresses in order by counting their predecessors gives the asserted description. $\square$

*Proof of Theorem 2.2.* Use Lemma 6.1 and Proposition 4.2. We check that the conversion to moduli respects bounded descriptions. The decoder in (4.2) uses a fixed circuit per bit for increment and selection, with carries from the preceding bit. The implication replacements, the two gates per external bit and the final chain are specified by a gate index and a bounded number of local positions. The added gates preserve the order of magnitude in (6.1).

In Proposition 3.3, $d_i$ is a count of destinations. The number of positions below the block for gate $i$ is

$$
             q+5(g-i)+\#\{\text{destinations with source gate }j>i\},
             \qquad 1\le i\le g.
$$

This determines the exponents of $L$ and $P$. Order destinations by position. The rank of a destination among those of its source selects its copy in (3.4). Likewise a count of prescribed zero positions determines $c$, and ranking them determines the corresponding control bits. All input transfers, block positions and list positions are now specified by bounded formulas.

More explicitly, for list position $j$ let the two exponents of the modulus be $h_j>l_j$. The bit at position $jw+i$, $0\le i<w$, of $Z_b$ is one precisely when

$$
i=h_j\quad\text{or}\quad i<l_j .\tag{6.2}
$$

This accounts for subtracting one in (2.2). The delimiter is at $tw$, and the shift factor has its only one at $W_b$. All larger bits are zero. Lemma 5.2 gives fixed terms in $2^b-1$ for these two integers. Lemma 5.1 supplies the multiplication by $x$. Finally $s=O(T\log T)$, $c\le s$ and $w=2b+1+s+c$ for $b\ge2$. The exact length $w(w-q)+1$ gives (2.6). $\square$

**Uniform circuits.** The two words $2^{W_b}$ and $Z_b$ can also be generated on input $1^b$ by DLOGTIME-uniform $\mathrm{TC}^0$, that is, constant-depth polynomial-size circuits with majority gates and the usual Boolean gates. Indeed one may test a count against all polynomially many thresholds in parallel, padding with constants to turn each threshold test into a majority. Arithmetic on bounded addresses can be expressed using order, bit tests and counts, as in Lemma 5.2. Equivalently one may use the first-order characterization with majority of Barrington, Immerman and Straubing [9], in the form recalled in [10, Section 2]. Polynomial address ranges are represented by tuples of fixed length. Conversely a majority is a count comparison, and a bit test on an index uses division with remainder by a bounded power of two, returning zero if the power exceeds the index. Thus the same proof allows any polynomially bounded $T$ whose unary encoding on $1^b$ is in this uniform class. This identification is optional for an ordinary polynomial clock.

*Proof of Theorem 2.1.* For a tuple $(x_1,\ldots,x_k)$ of fixed arity put $b_i=\ell(x_i)$ and encode it by the positive integer whose binary expansion starts with one and continues, for each $i$ in order, with $b_i$ ones, a zero and the $b_i$ bits of $x_i$. At $x_i=0$ this appends just a zero. The length is $1+k+2\sum_i b_i$. By Lemma 5.2 and a separate case at zero, $2^{b_i}$ is an $\mathcal{A}$-term. Concatenating a word of length $h$ and value $v$ to $u$ amounts to $u2^h+v$, so the encoding is a fixed term. The decoder reads each unary length and then the specified number of bits. Compute $f$ on valid codes and return zero on invalid codes. This gives a polynomial-time function on positive integers. Substitution into Theorem 2.2 proves the required inclusion with all the restrictions. Lemma 5.1 eliminates $\mathbin{\dot{-}}$.

For the reverse inclusion, $G(x)$ has at most $\ell(x)^2+1$ bits. The remaining operations of $\mathcal{A}$ have polynomial bit cost. For $I$ put $S=\ell(a)+\ell(z)+2$. Each residue is at most $a$. Scan the digits of $z$ from the low end, retaining the last digit read until the next one is seen. Discard the final buffered digit. There are at most $S/w$ divisions on at most $w+1$ bits. Ordinary long division gives $O(Sw)$ bit time, including the scan, and $O(S)$ space. In particular the coarser cubic time estimate follows by charging $O(S^2)$ per division. For a term of depth $e$ with constants of at most $C$ bits on inputs of total length $N$, every subterm value $v$ satisfies

$$
                 \ell(v)+2\le(N+C+2)^{2^e}.
$$

Indeed a bound $M\ge2$ on the argument lengths plus two gives a bound $(M-2)^2+3\le M^2$ on the result length plus two. Induction on $e$ proves the assertion and hence polynomial evaluation time. $\square$

## 7. The shift and the moduli

### 7.1 A short term for the first argument

Our choice $W_b=b+1+s+c$ uses the wiring of the circuit. With more padding we can write down the first argument using only doubling, $G$ and division.

**Corollary 7.1.** For each $f$ in Theorem 2.2 one may take, for some fixed $r\ge1$,

$$
 P=G^{\circ r}(4x),\qquad H=G(P),\qquad
 U(x)=H\div\big((H\div P)\div x\big)
$$

as the first argument, retaining (2.4) and a list depending only on $b$.

*Proof.* Here $P=2^W$ with $W=(b+1)^{2^r}$. Increase $r$ until $W$ exceeds the shift of Proposition 4.2 by at least four at every length, using the convention for $b=1$ following that proposition. Since $W\ge(b+1)^2$, we have $H=2^{W^2}\ge(Px)^2$, and the proof of (5.1) gives $U(x)=Px$.

Increase $p$ in Lemma 4.1 by the surplus. Route the $b$ bits as before and use the highest $c$ ones to clear the prescribed zeros. This leaves a run of surplus ones immediately above the $s$-bit circuit word. Every integer at least four is a sum of twos and fives. Remove the run from the top in groups of these sizes. If $L$ is the weight of the lowest bit of a group, remove two ones by $3L$, or five ones by $17L,9L,5L$. In the latter case the coefficients of $L$ are $31,14,5,0$, with the lower word unchanged. Each list decreases, each quotient is one, and every modulus of the next group is below $L$. Pairing from the top after one group of five for odd surplus is a bounded prescription. The construction of $Z_b$ therefore still gives a fixed term. $\square$

### 7.2 A sharp lower bound on the shift

For a fixed list of positive moduli write $R(a)$ for the final residue starting from $a$, independently of any packing.

**Proposition 7.2.** For $a\ge0$ and $c>0$ one has

$$
R(a+c)=R(a)+c\qquad\text{or}\qquad R(a+c)<c .\tag{7.1}
$$

In particular, if two consecutive $b$-bit inputs satisfy $f(x+1)\le f(x)$, any representation (2.5) has $W_b\ge\ell(f(x+1))$.

*Proof.* As long as the two values differ by $c$ in the original order, let $r$ be the lower value reduced modulo the next modulus $m$. The upper residue is $(r+c)\bmod m$. Either it equals $r+c$, or it is at most $r+c-m<c$. Once below $c$ it stays there. Take $a=x2^{W_b}$ and $c=2^{W_b}$ for the last assertion. $\square$

This bound is attained for each $b\ge2$ and $k\ge b$ by the map $x\mapsto2^k+1-x$ on $b$-bit inputs. At $x=2^{b-1}$ the next value has length $k$. Conversely,

$$
                  x2^k\bmod(2^k+1)=2^k+1-x .
$$

This sharpness example uses one modulus of weight two and allows arbitrary quotients.

### 7.3 Strict descent

A reduction by a positive modulus $m$ changes $r$ precisely when $r\ge m$. In that event $r'=r\bmod m$ satisfies $2r'<r$, since $r\ge m+r'$ and $m>r'$. We call a list *strict* on a set of inputs if every reduction changes the current value for every input in the set. The moduli of such a list necessarily decrease.

**Proposition 7.3.** Let $S=2^W$ and $T=2^{b-1}$. Suppose the first two reductions from $xS$ are strict for $T\le x<2T$. Then the second modulus is less than $S$, and the ordered pair of quotients determines $x$. In particular, if the two quotients have respective maxima $Q_1$ and $Q_2$, then $Q_1Q_2\ge T$.

*Proof.* The first modulus $m$ is at most $TS$. If all first remainders were at least $S$, each would exceed its predecessor by $S$, by (7.1). The last would therefore be at least $TS\ge m$. Thus some first remainder is less than $S$, and the second modulus is at most this remainder. Equal pairs of quotients at distinct inputs would leave two residues differing by at least $S$. Since both quotients are positive, there are at most $Q_1Q_2$ pairs. $\square$

The resulting bound $\max(Q_1,Q_2)\ge2^{(b-1)/2}$ is sharp up to a constant factor, even if we include all subsequent quotients in the maximum. Write $x_0,\ldots,x_{b-1}$ for the digits of $x$, beginning with the least significant.

**Proposition 7.4.** Let $b\ge2$. Consider $g$ NAND gates acting on input bits and earlier gates, with $q\ge1$ output positions supplied by gates. The circuit admits a strict representation (2.5) with

$$
 t=2b+2g+2,\qquad b+W_b=O(b\log b+g+q).
$$

Every quotient is less than $4\cdot2^{\lceil(b-1)/2\rceil}$.

*Proof.* We first specify the initial word for evaluating the gates. We then show how to obtain it from a shifted input by successively dividing the input word into halves.

**The gates.** Put $U=2^{q+1}16^g$ and $H_j=U/16^{j+1}$ for $0\le j<g$. Give each operand of gate $j$ weight $2H_j$ and output position $k$ weight $2^k$. Let $c_j$ be the sum of the weights of all destinations of gate $j$, counting both occurrences if a gate supplies both operands. Write $2d_i$ for the corresponding sum for $x_i$. We start the gate calculation with the word

$$
5\sum_j H_j+2\sum_j c_j+2\sum_i x_i d_i .\tag{7.2}
$$

Each destination of a gate yet to be evaluated thus has twice its weight in the word. On evaluating the gate we replace this coefficient two by the value of the gate.

In fact let $H=H_j$, $c=c_j$ and let $u,v$ be the two operands. When gate $j$ is reached the word is $(5+2u+2v)H+r$, where $2c\le r<H$. To see the upper bound, each later base-sixteen digit is at most $5+4+4=13$ and the output field is at most $2(2^q-1)<2^{q+1}$. Reduce successively by

$$
                            4H+c,\qquad H .
$$

For $u+v=0,1,2$ the first remainders are respectively $H+r-c$, $3H+r-c$, $H+r-2c$. Each is at least $H$ and less than $4H+c$. The second remainder is $r-(1+uv)c$, as required since $2-(1+uv)=1-uv$. Both reductions are strict. For instance, with $H=4$, $c=1$ and $r=2$, the words $22,30,38$ give $5,13,4$ modulo $17$ and then $1,1,0$ modulo $4$. After the last gate only the output is left.

**Splitting the input.** Take an ordered binary tree whose leaves, from left to right, are the $b$ input positions. Split each interval of two or more positions into two intervals differing in size by at most one. We use the internal vertices in preorder, visiting the left subtree first. For such a vertex $v$ write $n_v$ for the number of leaves below it and $p_v$ for the number below its left child. Put

$$
 \alpha_v=2^{p_v+1}+1,\qquad
 B_v=U\,2^{4+\sum_{w>v}(n_w+4)},
$$

where the sum is over later internal vertices. At leaf $i$ put $B_i=d_i$. Give every left child the number $\epsilon_v=1$ and every right child the number $\epsilon_v=2$. At the root $o$ put $\epsilon_o=0$ and write $B=B_o$. Define

$$
 A=5\sum_jH_j+2\sum_jc_j-\sum_i\epsilon_i d_i,\qquad
 K=A+\sum_{v\ {\rm internal}}(\alpha_v-\epsilon_v)B_v .
$$

Here $A>0$, since $2\sum_i d_i\le4\sum_j H_j$.

We shall obtain (7.2) from $K+2xB$. Each internal vertex $v$ initially has coefficient $\alpha_v-\epsilon_v$ in $K$. When its parent has been processed, this coefficient has become $\alpha_v+2y_v$, where $y_v$ is the integer in the corresponding interval of input bits. The root already has this form. A leaf $i$ contributes $(\epsilon_i+2x_i)d_i$ to $A$ when its parent is processed.

At vertex $v$, write $p=p_v$, $y_v=L+2^p h$, $0\le L<2^p$, and denote the left and right weights by $B_l,B_r$. On the word $(\alpha_v+2y_v)B_v+r$ use the moduli

$$
                    2^{p+1}B_v-2B_r,\qquad B_v-B_l .
$$

The quotients are $h+1$ and $1+2L$, with respective remainders

$$
\begin{aligned}
 &(1+2L)B_v+r+2(h+1)B_r,\\
 &r+2(h+1)B_r+(1+2L)B_l .
\end{aligned}
$$

The second line gives precisely the prescribed contributions to the children. This also verifies the bounds for both divisions. Indeed $A$ with any subset of the leaf contributions lies in $[0,U)$ by (7.2). For consecutive internal vertices $v,w$ we have $B_v=2^{n_w+4}B_w$, and the coefficient of $B_w$ is less than $2^{n_w+2}$. At the last vertex the weight is $16U$. Thus every suffix following $v$, including the second line, is less than $B_v/2$ by backwards induction. Both child weights are at most $B_v/16$. The first line is therefore less than $(2^{p+1}-1)B_v+B_v/2$, and the second is less than $B_v-B_l$. At the end all leaf contributions have been made and the result is (7.2).

**The first four divisions.** It remains to produce $K+2xB$ while keeping the quotients small. Let $R=2^{\lfloor(b-1)/2\rfloor}$, $J=2^{\lceil(b-1)/2\rceil}$ and $D=4J$. Thus $x=Rh+L$ with $J\le h<2J$ and $0\le L<R$. Put

$$
 \begin{aligned}
 S&=4D^4B, & M&=(S-2B)/4, & N&=(D^3+D^2+2D)B,\\
 \delta&=4N+2RB, & \Delta&=(D-1)N-M=(D^2-2D+1/2)B .
 \end{aligned}
$$

The choice of $N$ makes $\Delta$ large compared with the desired word and small compared with $N$. Starting with $xS$, use the following four divisions, where $z=\Delta+2xB$.

$$
 \begin{array}{c|c|l}
 \text{modulus}&\text{quotient}&\text{remainder}\\ \hline
 RS-\delta & h & LS+h\delta\\
 M & 4L+1 & (4(h-J)+1)N+z\\
 N & 4(h-J)+1 & z\\
 \Delta-K & 1 & K+2xB
 \end{array}
$$

The identities follow by substitution. For the inequalities use $D\ge8$, $2^b=2RJ\le D^2/8$ and $K<2^{b+1}B$, the last by the root coefficient and the suffix bound. These give

$$
 2J\delta<S,\qquad 2K+2xB<\Delta,\qquad
 \Delta<z<2D^2B<N .
$$

The first remainder is thus less than $RS-\delta$. The second is less than $(D-2)N<M$, and the last two are below their moduli.

All quotients are positive and less than $D$, since the two children of any vertex have at most $\lceil b/2\rceil$ leaves. We used four initial divisions, two at each of $b-1$ internal vertices and two at each gate. Finally $S$ is a power of two and $\sum_v n_v\le b\lceil\log_2 b\rceil$, by counting the internal ancestors of each leaf. This proves the asserted shift bound. $\square$

*Proof of Theorem 2.4.* Apply Lemma 6.1. For the constants use $x_{b-1}=1$ and its negation, and pass any direct output through two negations. These changes cost $O(q+1)$ gates. Proposition 7.4 gives (2.6). At $b=1$ take $S=2^{q+1}$ and the single modulus $S-f(1)$, where $f(1)<2^q$.

For uniformity, at depth $k$ take the intervals with endpoints $\lfloor bi/2^k\rfloor$ and $\lfloor b(i+1)/2^k\rfloor$, stopping at singletons. The internal vertices are exactly the intervals of length at least two. Ordering them by increasing left endpoint and then decreasing length gives preorder. Thus the tree, the ranks of the vertices and the exponents in the weights have bounded descriptions in the sense of Section 5.

After expansion, $Z_b$ is a sum and difference of polynomially many powers of two with such exponents. This includes the subtraction of one in each stored digit and the delimiter in (2.2). For completeness, take the positive and negative sums separately. Number the summands $2^{e_i}$ in their order of enumeration. Choose a polynomial $a$ so large that their sum is less than $2^a-1$. By Lemma 5.2 we can form $\sum_i2^{ai+e_i}$ and $2^a$ by fixed terms in $2^b-1$. Reduction modulo $2^a-1$ gives the desired sum. Taking the difference and forming $S$ by the same lemma proves the assertion. $\square$

### 7.4 Eliminating iterated remainder

Write $x\mathbin{\#} y=2^{\ell(x)\ell(y)}$ for the smash function. The four operations $+,\div,\mathbin{\&},\mathbin{\#}$ suffice for the preparation of both arguments, since

$$
       G(x)=u\mathbin{\#} u,\qquad u=(x+1)\div2 ,
$$

and Lemma 5.1 supplies truncated subtraction. Some provision for growth is necessary. In $\{+,\mathbin{\dot{-}},\mathbin{\&},\div,I\}$ each operation increases the maximum argument length by at most one. Even if multiplication and fixed shifts are allowed, a fixed term then has at most linear output length, whereas $G(2^b-1)$ has $b^2+1$ bits.

**Corollary 7.5.** Let $\mathcal C\subseteq\mathrm{FP}$ contain constants, projections, $+,\div,\mathbin{\&},\mathbin{\#}$ and be closed under composition. Then $\mathcal C=\mathrm{FP}$ if and only if some binary function in $\mathcal C$ agrees with $I$ on all pairs satisfying (2.4).

*Proof.* Necessity follows from $I\in\mathrm{FP}$. Conversely substitute $U,V$ from Theorem 2.1 in the agreeing function. Every pair so produced satisfies the restrictions, and the answer is already the required integer. $\square$

For comparison, if each modulus has just one set bit, the whole list reduces to its smallest modulus by divisibility. On a decreasing nonempty list one need only read the last digit and add one. This can already be done in $\langle\mathcal{A}\rangle$ by Lemma 5.2, using the two input words as parameters. Indeed, use $a+z+1$ to set the length bound and repeat $a$ and $z$ in the tables in the same way as $x$. The digit index is given by (2.2) with $t=(\ell(z)-1)\div w$ for $z>0$. Handle an empty list separately.

For $\mathcal{A}$ itself the elimination problem has the following interpretation.

**Corollary 7.6.** An $\mathcal{A}$-term agrees with $I$ on all pairs satisfying (2.4) if and only if $\mathrm P$ equals DLOGTIME-uniform $\mathrm{TC}^0$.

*Proof.* Suppose such a term exists. By Theorem 2.1 and substitution, every $\mathrm{FP}$ function then has an $\mathcal{A}$-term. Each operation of $\mathcal{A}$ is in uniform $\mathrm{TC}^0$. For division this is the theorem of Hesse, Allender and Barrington [10, Corollary 6.3]. For $G$, locate the highest one of $x+1$ and square its position to locate the output one. This uses only bounded address arithmetic. Fixed composition preserves the class by padding intermediate results to polynomial lengths. Encoding a bit string by prefixing a one gives the asserted inclusion for languages. The reverse inclusion follows by evaluating the uniform circuits in polynomial time.

Conversely, under the stated equality the predicate asking for bit $i$ of $I(a,z)$ belongs to uniform $\mathrm{TC}^0$. Use the input words with their lengths marked and $i$ in unary, taking $i<\ell(a)$ since $I(a,z)\le a$. By the first-order characterization [9], this predicate has a bounded description. Positions in the marked input are accessible by comparisons, offsets and bit tests on $a,z$ and the index $i$. The same two-input use of Lemma 5.2 therefore gives an $\mathcal{A}$-term even for unrestricted $I$. $\square$

## 8. Iterated remainder and the Euclidean algorithm

Karloff and Ruzzo [4, pp. 193–195] drew attention to the resemblance between iterated remainder and the Euclidean algorithm. Lin-Kriz and Pan [11] also studied the parallel complexity of iterated remainder and the greatest common divisor. In Euclid's algorithm the remainder in one division supplies the divisor in the next. In (2.2) all the divisors are given in advance. We consider first how much freedom there is in choosing them, and then what happens when they do form a Euclidean sequence.

For a list $\mathbf m=(m_1,\ldots,m_t)$ write $R(a;\mathbf m)$ or $R(a;m_1,\ldots,m_t)$ for the final remainder, independently of the encoding of the list.

### 8.1 Pairwise coprime moduli

The idea is to multiply the dividend and all the moduli by $K$ and then diminish each new modulus by the same small amount $\delta$. Each subtraction now leaves an extra $\delta$. We arrange for the entire excess to disappear in one last division.

**Lemma 8.1.** Let $B\ge m_1>\cdots>m_t\ge1$, with $t\ge1$. There are a positive integer $s=O(t^2\ell(B))$ and a strictly decreasing list $\mathbf n$ of $t+2$ pairwise coprime positive integers, all less than $2^s$, such that

$$
R(2^s a;\mathbf n)=R(a;m_1,\ldots,m_t)\qquad(0\le a\le B).\tag{8.1}
$$

The middle $t$ quotients on the left are the quotients on the right. Given $B$ and the list in binary, $2^s$ and $\mathbf n$ are computable in DLOGTIME-uniform $\mathrm{TC}^0$.

*Proof.* We seek integers $K,\delta,D>0$ such that

$$
D>B,\qquad D\mid\delta,\qquad K\equiv1\pmod D,\qquad
 K>(B+1)\delta .\tag{8.2}
$$

Let $r_0=a$ and write $r_{i-1}=q_i m_i+r_i$, $0\le r_i<m_i$. Put $c_i=q_1+\cdots+q_i$, with $c_0=0$. Since $\sum_{j=1}^i q_jm_j=a-r_i$, we have $c_i\le B$. Now

$$
 Kr_{i-1}+\delta c_{i-1}
   =q_i(Km_i-\delta)+Kr_i+\delta c_i .
$$

The last two terms have sum at most $K(m_i-1)+\delta B<Km_i-\delta$. Thus the successive remainders from $Ka$ with moduli $Km_i-\delta$ are exactly $Kr_i+\delta c_i$. Reduction modulo $D$ gives $r_t$.

To start with a shift, we need a first modulus $P=2^s-K>BK$. Then $2^s a=aP+Ka$, as required. It remains to choose the parameters so that the members of

$$
P,\quad Km_1-\delta,\ \ldots,\ Km_t-\delta,\quad D\tag{8.3}
$$

are pairwise coprime. Their strict decrease follows from $P>BK$ and (8.2).

Let $C$ be the odd part of

$$
                 \prod_{i=1}^t m_i
                 \prod_{1\le i<j\le t}(m_i-m_j).
$$

Take the least odd prime $p$ not dividing $C$ and the least power $D=p^e>B$. Take $j$ least with $2^j>2CD(B+1)$, and then $h$ least with

$$
       2^h>2^jD(B+1),\qquad 2^{h+j}\not\equiv1\pmod p .
$$

At most two consecutive values of $h$ need be tried. Choose the odd representative $0<w<2D$ of the inverse of $2^h C$ modulo $D$. This is possible since $D$ is odd. Set

$$
 \begin{aligned}
 L&=Cw, & Q&=2^j-L, & s&=h+j,\\
 K&=2^hL, & P&=2^hQ, & \delta&=DQ .
 \end{aligned}
$$

Since $L<2CD$ we have $Q>BL$, whence $P>BK$. Also $K\ge2^h>(B+1)DQ$, proving (8.2).

The integers $L,Q$ are odd and coprime, so $\gcd(K,\delta)=1$. A prime dividing two of the middle moduli in (8.3) would divide $K(m_i-m_j)$ and hence $K$, which is impossible. Modulo $D$ each middle modulus is congruent to $m_i$, which is prime to $p$. Modulo $Q$ it is congruent to $Km_i$, which is prime to $Q$ since every odd prime divisor of $m_i$ divides $L$. Being odd, the middle modulus is therefore prime to $P$ as well. Finally $P\equiv2^s-1\not\equiv0\pmod p$.

We give the uniformity details, since the construction uses both a prime and a modular inverse. Write $l=\ell(C)$. The prime $p$ is polynomially bounded in $l$. Indeed

$$
             2^n\le \binom{2n}{n}\le (2n)^{\pi(2n)} ,
$$

where $\pi(y)$ counts the primes at most $y$. The lower bound follows by multiplying $(n+i)/i$ for $1\le i\le n$. For the upper bound, each power of a prime contributes at most one to the exponent of that prime in the binomial coefficient, by the factorial formula. Taking $n=(l+4)^2$ gives more than $l+1$ primes up to $2n$. We may therefore find $p$ by testing all candidates and all possible proper divisors greater than one in parallel.

Since $D\le pB$, the definitions give $s=O(l+\ell(B))=O(t^2\ell(B))$. To obtain $w$, put $F=2^h C$ and find $1\le d<p$ with $Fd\equiv1\pmod p$ by parallel trials. Then

$$
             Fd\sum_{i=0}^{e-1}(1-Fd)^i
                      =1-(1-Fd)^e\equiv1\pmod D .
$$

Reduce $d\sum_{i<e}(1-Fd)^i$ modulo $D$ and add $D$ if necessary to make the result odd. All exponents are polynomially bounded and all integers have polynomial bit length. The products and divisions are in DLOGTIME-uniform $\mathrm{TC}^0$ by Hesse, Allender and Barrington [10, Corollary 6.3]. This also gives the odd part of the product defining $C$ by locating its lowest set bit. $\square$

For example, with $B=10$ and moduli $5,3,2$ one can take $K=144$, $\delta=D=11$ and $s=11$. The resulting list is $1904,709,421,277,11$. At $a=9$ the two calculations are

$$
 \begin{aligned}
 9&\longmapsto4\longmapsto1\longmapsto1,\\
 18432&\longmapsto1296\longmapsto587\longmapsto166
          \longmapsto166\longmapsto1 .
 \end{aligned}
$$

The middle quotients in the second line are $1,1,0$, as in the first.

*Proof of Theorem 2.3.* Apply Lemma 8.1 to the list of Theorem 2.2 with $B=2^{b+W_b}$. The initial dividend $2^{W_b}x$ is less than $B$ and the list fits in blocks of $b+W_b$ bits. The new shift is $W_b+s$. All the new moduli are less than $2^s$, so they fit in the new blocks of $b+W_b+s$ bits. On input $1^b$ the construction is in DLOGTIME-uniform $\mathrm{TC}^0$ by Section 6 and the lemma. Hence Lemma 5.2 gives the required terms. Writing $H=T\log T$, we have $t,\ell(B)=O(H)$, so $s=O(H^3)$. There are $t+2$ blocks besides the leading digit. $\square$

Applying the same lemma to Theorem 2.4 gives pairwise coprime moduli and strict descent simultaneously, with the size bounds of Theorem 2.3. Indeed the first quotient is $a>0$, the middle quotients are preserved, and the last dividend is at least $\delta c_t\ge D$. The bound on the largest quotient in Theorem 2.4 need no longer hold.

If the list may depend on the input, the dividend itself can be included in the coprimality condition.

**Corollary 8.2.** Deciding whether the final remainder is zero is $\mathrm P$-complete under logarithmic-space reductions even when the dividend and all moduli are pairwise coprime, the moduli decrease strictly and every quotient except possibly the last is zero or one.

*Proof.* Represent the characteristic function of the complement of a language in $\mathrm P$ by Theorem 2.2, prefixing a one to the input string. Write $a>0$ for the shifted dividend and discard any initial moduli greater than $a$. For the remaining list put

$$
 L=2a(a+1)\prod_i m_i\prod_{i<j}(m_i-m_j),\qquad
 D=\delta=L+1,\qquad K=L^2 .
$$

Then (8.2) holds with $B=a$. Start at $Ka$ and use $Km_i-D$ followed by $D$. The first calculation in the proof of Lemma 8.1 preserves all the old quotients and returns the exact answer. Each new modulus is prime to $L$, and every prime dividing $Ka$ or a difference $K(m_i-m_j)$ with $i<j$ divides $L$. Also $Km_i-D$ is prime to $D$ since $m_i\mid L$. All moduli fit the block width for $Ka$. The reduction is in DLOGTIME-uniform $\mathrm{TC}^0$ and hence in logarithmic space. Membership in $\mathrm P$ follows by direct division. $\square$

We next impose the two restrictions on the moduli simultaneously.

**Proposition 8.3.** Suppose the moduli are pairwise coprime and have exactly two set bits each. If all quotients except possibly the first and last are zero or one, then $I$ agrees on these inputs with an $\mathcal{A}$-term.

*Proof.* Take $w=\ell(a+1)+1$ to bound the bit lengths of the moduli. At most one is even. Each odd modulus is $2^j+1$ with $1\le j<w$. If $2^d$ is the exact power of two dividing $j$, then $2^{2^d}+1$ divides $2^j+1$. Thus each $d$ occurs at most once. There are at most $2+\lfloor\log_2 w\rfloor$ moduli, hence only polynomially many binary quotient strings. Set aside the first and last moduli and perform the first division. Denote its remainder by $a$ and number the intervening moduli from zero. For each binary string and every prefix of this list test in parallel whether

$$
                 0\le a-\sum_{i=0}^j q_i m_i<m_j .
$$

Exactly the true string passes, by uniqueness of division. Its last difference supplies the dividend for the final division. Lists of at most two moduli are immediate. These tests are in DLOGTIME-uniform $\mathrm{TC}^0$, so the argument of Corollary 7.6 applies. $\square$

### 8.2 Initial segments of the Euclidean algorithm

For a decreasing list ending at $M$, the identity $R(x;\mathbf m)=x\bmod d$ holds for all $x$ if and only if $d=M$ and $M$ divides every modulus. Indeed, $M$ is the least positive input giving zero, and each modulus gives zero. Conversely every division then preserves the residue modulo $M$.

In particular, let

$$
 m_0=A>m_1=B>\cdots>m_k=M>0,\qquad
 m_{i+1}=m_{i-1}\bmod m_i\quad(1\le i\le k),
$$

where $k\ge1$, and put $N=m_{k+1}$. The dividend $x$ is arbitrary. If $N=0$, the answer is $x\bmod\gcd(A,B)$. If $N>0$, we are stopping part way through the greedy expansion of $x\bmod A$ in the Euclidean remainders. Such expansions occur, for instance, in Gouicem's algorithm for modular division [12, Example III.2]. We give a formula for the remainder at the stopping point.

**Proposition 8.4.** For a supplied list $m_0,\ldots,m_k$ as above, the function $R(x;m_0,\ldots,m_k)$ is in DLOGTIME-uniform $\mathrm{TC}^0$. On the corresponding packed inputs it agrees with an $\mathcal{A}$-term.

If only $x,A,B,M$ are supplied, with the promise that $M$ occurs after $A$, two applications of the extended gcd suffice, with $\mathcal{A}$-terms for the remaining operations. If $N$ is also supplied, one application suffices.

*Proof.* We may suppose $N>0$. Put $y=x\bmod A$ and partition $[0,A)$ as follows. Initially there is one interval of length $A$ and none of length $B$. At step $i$ write $m_{i-1}=q_i m_i+m_{i+1}$. Subdivide each interval of length $m_{i-1}$, from left to right, into $q_i$ intervals of length $m_i$ and one of length $m_{i+1}$. Leave intervals of length $m_i$ intact. All intervals are closed on the left and open on the right. After each division the remainder is the distance of $y$ from the left endpoint of its interval. This follows by ordinary division within the old interval.

Let $u_i,v_i$ count the long and short intervals after step $i$. Thus

$$
(u_0,v_0)=(1,0),\qquad
 (u_i,v_i)=(q_i u_{i-1}+v_{i-1},u_{i-1}).\tag{8.4}
$$

Write $u=u_k$, $v=v_k$, $t=u+v$ and $\epsilon=k\bmod2$. We have $A=uM+vN$ and $u\ge v\ge1$. The endpoints in increasing order are

$$
S_j=jM-(M-N)\left\lfloor\frac{(j+1)v-\epsilon}{t}\right\rfloor
                   \qquad(0\le j\le t).\tag{8.5}
$$

To see this, consider any stage, using $u,v,\epsilon$ temporarily for the counts and parity at that stage. At an endpoint preceded by $\alpha$ long and $\beta$ short intervals put $\Delta=v\alpha-u\beta$. We claim

$$
                 -v+\epsilon\le\Delta<u+\epsilon .
$$

Initially $\Delta=0$. Under the next subdivision with quotient $q$, the counts become $qu+v,u$ and the parity becomes $1-\epsilon$. At an old endpoint the new difference is $-\Delta$. At a new endpoint after $h$ long intervals in a subdivided interval it is $hu-\Delta$, where $\Delta$ refers to the old left endpoint and $1\le h\le q$. For $0\le h\le q$ the induction hypothesis and integrality give

$$
           -u+1-\epsilon\le hu-\Delta<qu+v+1-\epsilon .
$$

This proves the claim. At the $j$th endpoint we have $\Delta=jv-t\beta$, so the bounds determine $\beta$ as the floor in (8.5).

Only three indices need be tested. In fact $tS_j=jA+(M-N)\Delta$, and $|\Delta|\le u$ gives $|tS_j-jA|<A$. Thus if $S_j\le y<S_{j+1}$ and $H=\lfloor ty/A\rfloor$, then $H-1\le j\le H+1$. Among these indices in $[0,t)$ take the largest with $S_j\le y$. The desired remainder is $y-S_j$.

It remains to compute the counts without iterating (8.4). Dividing $A=u_{i-1}m_{i-1}+v_{i-1}m_i$ by $m_{i-1}m_i$ gives

$$
 \frac{v_i}{m_i}=\frac{A}{m_{i-1}m_i}-\frac{v_{i-1}}{m_{i-1}},
 \qquad
 v=AM\sum_{i=1}^k\frac{(-1)^{k-i}}{m_{i-1}m_i}.
$$

Compute $\lfloor(2k+1)AM/(m_{i-1}m_i)\rfloor$ for all $i$ in parallel. Take the alternating sum, divide by $2k+1$ and round to the nearest integer. The error before rounding is less than $k/(2k+1)$, so this gives $v$ exactly. Now $u=(A-vN)/M$. This proves the first assertion by [10, Corollary 6.3] and Lemma 5.2.

For the second assertion, the extended gcd of $A,B$ gives $g=\gcd(A,B)$ and a coefficient $c$ with $cB\equiv g\pmod A$. If $M=g$ return $x\bmod g$. Otherwise $N>0$. By (8.4),

$$
 \begin{pmatrix}u&v\\ w&z\end{pmatrix}
   =\prod_{i=1}^k\begin{pmatrix}q_i&1\\1&0\end{pmatrix},
 \qquad
 \begin{pmatrix}A\\B\end{pmatrix}
   =\begin{pmatrix}u&v\\w&z\end{pmatrix}
    \begin{pmatrix}M\\mathbb{N}\end{pmatrix},
$$

with factors in increasing order from left to right. The determinant is $(-1)^k$, whence

$$
                   vB-zA=(-1)^{k-1}M .
$$

Since $A\ge v(M+N)\ge3vg$, the residue $r=c(M/g)\bmod(A/g)$ determines both $v$ and the parity of $k$. Indeed $v=\min(r,A/g-r)$, and $k$ is odd exactly when $v=r$. If $N$ is known, compute $u=(A-vN)/M$ and use (8.5). Otherwise the displayed identity gives $z$. The determinant also gives $\gcd(v,z)=1$, so a second extended gcd yields $d,e$ with $dv+ez=1$. Hence

$$
                         N=(dA+eB)\bmod M .
$$

This includes $k=1$, when $v=1$ and $z=0$. We may take $0\le c<A/g$ and, for $z>0$, $0\le d<z$. Signed quantities here and in the alternating sum can be represented by their positive and negative parts. $\square$

For instance take $A=34$, $B=21$, $M=5$ and $x=17$. Since $13\cdot21-8\cdot34=1$, we have $r=31$, $v=3$ and $\epsilon=0$. Thus $z=2$, and $3-2=1$ gives $N=(34-21)\bmod5=3$. We obtain $u=5$ and $H=4$. The three endpoints are $13,18,21$, so the answer is $17-13=4$. The successive moduli were $34,21,13,8,5$.

### 8.3 Can the greatest common divisor replace iterated remainder?

Starting with the larger argument, Euclid's algorithm takes polynomial time, since every two divisions at least halve that argument. Thus Theorem 2.1 gives $\gcd(a,b)=I(U(a,b),V(a,b))$ with $U,V$ over $\mathcal{A}$. Appendix A gives a direct construction with $168$ operations when intermediate values may be reused. The converse question is whether

$$
\langle\mathcal{A}\cup\{\gcd\}\rangle=\mathrm{FP} .\tag{8.6}
$$

Here $\gcd(0,0)=0$, and only the greatest common divisor is returned. The coefficients in Proposition 8.4 are additional information.

**Proposition 8.5.** There are $\mathcal{A}$-terms $U,V$ such that

$$
                   I(a,z)=\gcd(U(a,z),V(a,z))
$$

on all pairs satisfying (2.4) if and only if $\mathrm P$ equals DLOGTIME-uniform $\mathrm{TC}^0$.

*Proof.* Apply the proposed identity to the representation of an arbitrary polynomial-time characteristic function in Theorem 2.1. A greatest common divisor is odd precisely when at least one argument is odd. Thus two parity tests on $\mathcal{A}$-terms and a disjunction decide the language in DLOGTIME-uniform $\mathrm{TC}^0$. Conversely, under the stated equality Corollary 7.6 gives a term $U$ for $I$ on these pairs. Take $V=U$. $\square$

There is a further restriction suggested by Theorem 2.2. If one argument $C_b$ of a gcd depends only on the input length and has polynomial bit length, then $X\mapsto\gcd(X,C_b)$ on polynomially many input bits is in *nonuniform* $\mathrm{TC}^0$. For $C_b>0$ supply its prime powers as circuit constants. For each prime dividing $C_b$ test all these powers for divisibility into $X$ in parallel, retain the largest successful power or one, and multiply the retained powers. There are at most $\ell(C_b)$ tests, and [10, Corollary 6.3] applies. For $C_b=0$ return $X$. This argument also allows a fixed number of such gcd operations interspersed with $\mathcal{A}$-terms.

Question (8.6) allows both arguments to depend on the input and the result of a gcd to enter further arithmetic operations. We leave this question open. For the decision problem one may ask whether there are $\mathcal{A}$-terms $U,V$ such that, on the same pairs,

$$
             I(a,z)=0\quad\Longleftrightarrow\quad
             \gcd(U(a,z),V(a,z))=1 .
$$

Such a representation would reduce every language in $\mathrm P$ to a single test of coprimality by applying Theorem 2.1 to the characteristic function of its complement.

## 9. A masked inverse and small multiples

### 9.1 An equivalent elimination problem

The elimination problem has an equivalent formulation in terms of multiplication. For odd $D$, define the *masked inverse* $\operatorname{MI}(D,M)$ to be the unique nonnegative integer $Y$ satisfying

$$
Y\mathbin{\&} M=Y,\qquad (DY)\mathbin{\&} M=M .\tag{9.1}
$$

Set $\operatorname{MI}(D,M)=0$ for even $D$. To see uniqueness and existence, read $M$ from right to left. A zero forces the corresponding bit of $Y$ to be zero. At a one, changing bit $i$ of $Y$ changes $DY$ by $2^i$ modulo $2^{i+1}$, since $D$ is odd. Exactly one choice therefore makes the required product bit one. This also proves $\operatorname{MI}\in\mathrm{FP}$.

**Proposition 9.1.** Let $\langle\mathcal{A}\rangle\subseteq\mathcal C\subseteq\mathrm{FP}$, with $\mathcal C$ closed under substitution. A function in $\mathcal C$ agrees with $I$ on all pairs satisfying (2.4) if and only if $\operatorname{MI}\in\mathcal C$.

*Proof.* By Theorem 2.1 the agreement condition is equivalent to $\mathcal C=\mathrm{FP}$. We show that one application of $\operatorname{MI}$, with $\mathcal{A}$-terms before and after it, suffices to evaluate any function in $\mathrm{FP}$.

Number the vertices of a NAND circuit in topological order from zero to $v-1$, counting both incoming edges even if they coincide. Put

$$
 g_i=i+2vi^2,\qquad B=2^{\ell(2v+2)},\qquad
 D=1+\tfrac12\sum_{(i,j)}B^{g_j-g_i},\qquad
 M=2\sum_{i\in J}B^{g_i},
$$

where the first sum is over edges and $J$ consists of the gates and the inputs of value one. The positive differences $g_j-g_i$ are distinct for distinct ordered pairs. Indeed reduction modulo $2v$ determines $j-i$ and then division determines $j+i$.

Let $h_i$ be the value at vertex $i$. We claim that $Y=2\sum_i h_i B^{g_i}$ solves (9.1). The first condition is immediate. In

$$
               (D-1)Y=\sum_{(i,j)}\sum_r h_rB^{g_r+g_j-g_i}
$$

each edge contributes at most once at any exponent. Every coefficient of $DY$ is therefore at most $2v+2<B$, so there are no carries. By uniqueness of differences only the parents of vertex $j$ can contribute to the digit at $g_j$. At an input this digit of $DY$ is $2h_j$. At a gate with parents $p,q$ it is $2h_j+h_p+h_q$. For parent sums $0,1,2$ the bit of weight two is set precisely when $h_j$ is $1,1,0$, respectively. This proves the second condition. Since $D$ is odd, $Y=\operatorname{MI}(D,M)$.

The words have $O(v^3\log(v+1))$ bits. For the circuits of Section 3 obtained from a machine tableau, the multiplicity of each displacement is a count of edges with given label difference. The input bits, these counts and the positions of the output digits have bounded descriptions. Hence Lemma 5.2 gives fixed terms both for $D,M$ and for reading the output from $Y$. $\square$

The word $\operatorname{MI}(D,M)$ records the values of all vertices of the circuit. Reading the designated vertices accounts for the final term in this construction. For iterated remainder, Theorem 2.2 arranges the output bits in their prescribed order during the calculation itself.

### 9.2 Small multiples with prescribed bits

In (9.1) the same mask prescribes where $Y$ may have ones and where $DY$ must have them. Suppose instead that we bound the size of $Y$ and take $D=M=n$. We seek a small multiple of $n$ with a one in every position where $n$ has a one. Put

$$
\mathcal X(n)=\{x\in\mathbb{N}: 2<x<n^{1/4},\quad (nx)\mathbin{\&} n=n\}.\tag{9.2}
$$

For $n>0$ the least significant one of $n$ forces $x$ to be odd, so the lower bound may equivalently be written $1<x$.

**Theorem 9.2.** Deciding whether $\mathcal X(n)$ is nonempty is $\mathrm{NP}$-complete, even for odd $n$. Counting its elements is $\#\mathrm P$-complete under parsimonious reductions.

More precisely, let $V(a,u)$ be a polynomial-time predicate on binary strings, where $a$ has length $b$ and $u$ has length $m=p(b)$ for a fixed polynomial $p$. Write $\widehat a$ for the integer with binary expansion $1a$. There is an $\mathcal{A}$-term $N$ such that, for $n=N(\widehat a)$, the elements of $\mathcal X(n)$ are in bijection with the strings $u$ satisfying $V(a,u)=1$.

For each $b$ there is an $h$ such that every $n$ so obtained is odd of length $8h+1$. The bits of $a$ occur unchanged in $b$ prescribed positions of $n$, each once. All other bits are fixed. If the comparison at position $6h-1$ is omitted, keeping $n$ unchanged in the product, exactly $2^{m+1}-1$ multipliers satisfy the remaining conditions.

### 9.3 Two masks in one integer

For $Z=2^h\ge2$, take $0\le F,D<Z$ and $0<W<Z$ odd. Consider the system

$$
0<s<Z,\qquad s\mathbin{\&} F=s,\qquad (Ws)\mathbin{\&} D=0 .\tag{9.3}
$$

Here we can choose the allowed positions of $s$ independently of the positions tested in $Ws$.

**Lemma 9.3.** Put

$$
A=Z^2-1-ZF,\qquad C=Z-W+ZD,\qquad n=Z^8+Z^4 C+A .\tag{9.4}
$$

Then $x=1+Z(Z-s)$ maps the solutions of (9.3) bijectively onto $\mathcal X(n)$. Omitting the test at position $h-1$ in $Ws$ amounts to omitting the test at position $6h-1$ in $nx$.

*Proof.* Since $0<A,C<Z^2$, we have $Z^8<n<Z^8+Z^6<(Z^2+1)^4$. Thus $x\le Z^2$ and the three terms in $nx=Z^8x+Z^4 Cx+Ax$ occupy disjoint blocks. The low $h$ bits of $A$ are ones, so $Ax\equiv-1\pmod Z$ is necessary. Hence $x\equiv1\pmod Z$. In the prescribed range these are precisely the integers $1+Z(Z-s)$ with $0<s<Z$. All are odd, as required by the leading bit of $n$.

The ones of $c$ are retained in $c+d$ if and only if $c\mathbin{\&} d=0$. Indeed disjoint summands produce no carry, whereas the lowest common one would be lost. This argument applies also to any number of low bits. Now

$$
 A(x-1)\equiv Zs\pmod{Z^2},\qquad
 C(x-1)\equiv ZWs\pmod{Z^2}.
$$

Since $A\div Z=Z-1-F$ and $C\div Z=D$, the two comparisons require $s\mathbin{\&}(Z-1-F)=0$ and $(Ws)\mathbin{\&} D=0$, respectively. The first condition says exactly that $s\mathbin{\&} F=s$. The test on $D$ starts at position $4h+h$ of $nx$. Truncating it to $h-1$ bits therefore drops just the comparison at $6h-1$. $\square$

For example, $Z=4$, $F=W=3$ and $D=2$ give $n=67843$. The choices $s=1,2,3$ give $x=13,9,5$, respectively. Of the products $Ws=3,6,9$ only $9$ has its bit of weight two clear. Thus $\mathcal X(67843)=\{5\}$. Both $13n$ and $9n$ lack just the bit of weight $2^{11}$ among the ones required by $n$.

### 9.4 One additional test

Suppose $D\mathbin{\&} F=D$, and let $r$ be the number of ones in $F-D$. Then (9.3) has exactly $2^r-1$ solutions. Choose the $r$ bits of $s$ at these positions freely and set the bits outside $F$ to zero. At a position $i$ tested by $D$, changing bit $i$ of $s$ changes $Ws$ by $2^i$ modulo $2^{i+1}$, since $W$ is odd. Proceeding from right to left therefore determines all remaining bits uniquely. Only the zero choice gives $s=0$.

Now allow $D$ a single one outside $F$, at position $h-1$. Deciding (9.3) from the three $h$-bit words $F,W,D$ is then $\mathrm{NP}$-complete. An $h$-bit guess suffices for membership, and the reduction below proves hardness under this restriction.

*Proof of Theorem 9.2.* Adjoin a bit $t$ to the $m$ bits of $u$ and form

$$
 R(t,u)=(t\vee u_1\vee\cdots\vee u_m)\oplus(t\wedge V(a,u)).
$$

Thus $R(0,u)=\bigvee_i u_i$ and $R(1,u)=1-V(a,u)$. We use AND, XOR and copy gates, with all wires zero at the zero input. In a circuit for $V$, replace the constant one by $t$ and negation by XOR with $t$. This preserves $R$ since the value of $V$ matters only at $t=1$. Express $v\vee w$ as $v\oplus w\oplus(v\wedge w)$ and let a gate with no parents give zero.

For each $a_i$ use a vertex $z_i$ which copies $t$ if $a_i=0$ and has no parents otherwise. Supply $t\oplus z_i$ in place of $a_i$. Only the edges from $t$ to the $z_i$ depend on $a$. Insert copies to give each binary gate distinct parents and append a final vertex copying $R$.

Number the $v$ vertices in topological order, starting with $t,u_1,\ldots,u_m$ and ending with the final copy. Use the marks $g_i=i+2vi^2$ of Proposition 9.1. Put $d=\ell(4v+2)$, $p_i=dg_i$, $h=p_{v-1}+1$ and $Z=2^h$. With $\delta_j=1$ at an AND gate and zero elsewhere, take

$$
F=\sum_{i<v-1}2^{p_i},\qquad D=\sum_{m<j<v}2^{p_j},\qquad
 W=1+\sum_{i\to j}2^{p_j-p_i-\delta_j}.\tag{9.5}
$$

The positive differences of the marks are distinct. Since $d>1$, the edge exponents are distinct and lie between $1$ and $h-1$. Thus $W$ is odd and all three integers are less than $Z$.

Write $s=\sum_{i<v} s_i2^{p_i}$ with $s_i\in\{0,1\}$ and $s_{v-1}=0$, as required by $F$. In radix $2^d$ the digit of $2Ws$ at $g_j$ is

$$
             2s_j+2^{1-\delta_j}\sum_{i\to j}s_i .
$$

Indeed the edge $i\to j$ contributes $2^{1-\delta_j}s_r$ at $g_j-g_i+g_r$. By uniqueness of differences this position is a mark only when $r=i$. Each of at most $2v$ edges adds at most two to any coefficient, so none exceeds $4v+2<2^d$.

Bit $p_j$ of $Ws$ vanishes precisely when the bit of weight two of this digit vanishes. At an AND gate with parents $i,k$ this forces $s_j=\lfloor(s_i+s_k)/2\rfloor=s_i s_k$. At every other gate it forces $s_j$ to be the parity of the parent bits. Thus the internal bits are uniquely determined by $(t,u)$. The sole test outside $F$, at $p_{v-1}=h-1$, requires $R=0$ since $s_{v-1}=0$. Before this test every nonzero $(t,u)$ gives a solution, and $(0,0)$ gives the excluded value $s=0$. Of these $2^{m+1}-1$ solutions precisely those with $t=1$ and $V(a,u)=1$ survive. Lemma 9.3 transfers both assertions to $n$.

Since $W$ is odd, $Z-W=(Z-1)-(W-1)$ complements bits $1$ through $h-1$ of $W$. If $z_i$ has index $j$, the edge from $t$ to $z_i$ places $1-a_i$ at position $p_j$ of $W$. Thus position $4h+p_j$ of $n$ contains $a_i$ itself. All remaining positions are fixed at each length.

Use the machine tableau of Section 3 for $V$. Its wiring, the fixed gate replacements and the chain of disjunctions have bounded descriptions. So do the marks, the edge exponents and the positions in (9.4), with $h=O(v^3\log(v+1))$. Lemma 5.2 gives the required $\mathcal{A}$-term.

Each candidate $x$ has a unique $\ell(n)$-bit encoding with leading zeros allowed. The conditions $2<x$, $x^4<n$ and $(nx)\mathbin{\&} n=n$ are testable in polynomial time. The bijection proves both hardness assertions. For counting machines in the sense of Valiant [13, p. 411], use the sequence of choices as witness, requiring unused bits to be zero. $\square$

### 9.5 Least and greatest multipliers

Write $\mathrm{FP}^{\mathrm{NP}}$ for the functions computable in polynomial time with an $\mathrm{NP}$ oracle. Let $E(n)$ denote either the least or the greatest element of $\mathcal X(n)$, with value zero when the set is empty.

**Theorem 9.4.** For either choice of $E$,

$$
                  \mathrm{FP}^{\mathrm{NP}}=\langle\mathcal{A}\cup\{E\}\rangle .
$$

One occurrence of $E$ suffices, and its argument $n$ can always be chosen odd with $\mathcal X(n)$ nonempty.

*Proof.* An $\mathrm{NP}$ oracle tests whether a prescribed prefix extends to an $\ell(n)$-bit member of $\mathcal X(n)$, allowing leading zeros. Test the empty prefix, then try zero first for the minimum and one first for the maximum. This uses at most $\ell(n)+1$ queries and gives one inclusion by closure under substitution.

Conversely, following Krentel [14, Theorem 3.1], fix a deterministic oracle machine with a polynomial clock and encode its input as in the proof of Theorem 2.1. A witness $u$ gives the successive replies, certificates for affirmative replies and the claimed $k$-bit output. Reserve polynomially many positions for each part, with $k\ge1$. The verifier simulates the machine with these replies, checks the certificates and output, and requires unused reply bits to be zero. Negative replies require no certificate, so answering every query negatively always gives a feasible transcript.

The lexicographically greatest feasible reply string is correct. Indeed after a correct prefix the next query is determined. A one is possible precisely when that query has a certificate, since all later replies may provisionally be zero.

In the proof of Theorem 9.2, immediately before the final copy of $R$, insert copies of the reply bits in reverse chronological order. These occupy the highest available positions of $s$, the first reply most significant. Since $x=1+Z(Z-s)$ decreases with $s$, the least $x$ gives the greatest feasible reply string. For the greatest $x$, replace each of these copies by the XOR of the reply with $t$. On every accepting input $t=1$, so this reverses the order.

Let $q_i$ be the position in $s$ of output bit $i$. Put

$$
 s=Z\mathbin{\dot{-}}\big((E(n)\mathbin{\dot{-}}1)\div Z\big),\qquad L=\sum_{i<k}2^{h+i-q_i}.
$$

Since $v\ge k$ and $g_{j+1}-g_j\ge 2v+1$, the positions $p_j$ are separated by at least $k+1$. The output is therefore

$$
\big((Ls)\div Z\big)\mathbin{\&}(2^k-1).\tag{9.6}
$$

Indeed in the summand $2^{h+i-q_i}s$ the bit at $q_i$ moves to $h+i$. Higher bits move above the output field. The part below $q_i$ is less than $2^{q_i-k}$, so all the lower contributions together are less than $\sum_{i<k}2^{h+i-k}<Z$.

Each $q_i>k$ since $t$ occupies position zero. By the spacing of the $q_i$, the exponents in $L$ are distinct and less than $h$. All have bounded descriptions, so Lemma 5.2 supplies $L,Z,2^k$ as $\mathcal{A}$-terms. To expand the product in (9.6) use

$$
                 Ls=Z^4\div\big((Z^4\div L)\div s\big).
$$

This follows from the proof of (5.1) since $(Ls)^2<Z^4$. The bound $Z^4$ is independent of $s$, so even after expansion $E$ occurs only once. $\square$

### 9.6 The least shift for a decision problem

Put $F(n)=1$ if $\mathcal X(n)\ne\varnothing$ and $F(n)=0$ otherwise. We have seen that $F$ has the form $I(U,V)$ with $U,V$ over $\mathcal{A}$ if and only if $\mathrm P=\mathrm{NP}$. The same equivalence holds for either extremum, since $E(n)>0$ decides nonemptiness and the prefix search is in $\mathrm{FP}$ if $\mathrm P=\mathrm{NP}$.

We now allow the shift and the list to be chosen independently at each length, without any uniformity condition. For a Boolean function $f$ on positive integers let $\sigma_f(b)$ be the least $W\ge1$ for which a single list of positive moduli gives $f(x)$ from $2^W x$ by strict descent on the entire interval $2^{b-1}\le x<2^b$. Write $C_f(b)$ for the minimum number of NAND gates computing $f$ on that interval.

**Proposition 9.5.** For $b\ge2$ one has

$$
 \sigma_f(b)=O(b\log b+C_f(b)),\qquad
 C_f(b)=O\big((b+\sigma_f(b))^2\big).
$$

In particular,

$$
\mathrm{NP}\subseteq\mathrm{P/poly}
 \quad\Longleftrightarrow\quad
 \sigma_F(b)\ \text{is polynomially bounded}.\tag{9.7}
$$

*Proof.* The first estimate follows from Proposition 7.4, adding a bounded number of gates for constants and the output. For the second, put $w=b+\sigma_f(b)$. Each strict reduction loses at least one bit, so $t\le w$. Hardwire the moduli in a Boolean circuit. Let $l_0=w$ and let $l_i$ be the length of the $i$th modulus for $1\le i\le t$. The dividend at this division has at most $l_{i-1}$ bits. Binary long division tries the shifted divisor at $l_{i-1}-l_i+1$ positions, from highest to lowest. Each comparison and conditional subtraction costs $O(w)$ gates by passing a borrow from right to left. The number of trials over all divisions is $w-l_t+t\le2w$.

Recall that $\mathrm{P/poly}$ consists of the languages with polynomial-size Boolean circuits, one for each input length [15, Chapter 6]. We take positive integers in their usual binary expansions and may reject strings beginning with zero by one extra test. If $\mathrm{NP}\subseteq\mathrm{P/poly}$, the first estimate applies to $F$. Conversely, given a polynomial bound on $\sigma_F$, the second estimate gives polynomial-size circuits for $F$. By Theorem 9.2 any language in $\mathrm{NP}$ is obtained by fixing some of the input bits of these circuits and placing the argument in the remaining positions. The length increase is polynomial. This proves (9.7). $\square$

Thus to prove $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ it would suffice to show that no polynomial bounds $\sigma_F(b)$ for all $b$. The exponential bound of Proposition 7.3 concerns the value of a quotient. Its binary length need only be linear in $b$.

## Appendix A. A straight-line program for the greatest common divisor

Theorem 2.1 gives no small numerical bound for a particular function. For the gcd one can dispense with the circuit simulation. We give the construction since it shows how a prescribed list of moduli can carry out comparisons between two changing integers.

**Proposition A.1.** There is a straight-line program of at most $168$ operations over $\mathcal{A}\cup\{I\}$ for $\gcd(x,y)$ on $\mathbb{N}^2$. The last operation is the only occurrence of $I$. The intermediate integers have $O((1+\ell(x)+\ell(y))^4)$ bits.

Here an operation produces one register, and previously computed registers may be used repeatedly. In particular $\mathbin{\dot{-}}$ counts as one operation.

**The two registers.** We use the binary gcd algorithm of Stein [16]. Put

$$
 \lambda(v)=v\mathbin{\dot{-}}(v\mathbin{\&}(v\mathbin{\dot{-}}1)),\qquad
 u=x+y,\quad a=u\div\lambda(u),\quad b=y,\quad
 d=\lambda(u\mathbin{\dot{-}}(x\mathbin{\&} y)).
$$

For $v>0$, $\lambda(v)$ is the largest power of two dividing $v$. Since $u-(x\mathbin{\&} y)$ is the bitwise disjunction of $x,y$, we have $\gcd(x,y)=d\gcd(a,b)$ for $u>0$. Indeed $\gcd(u,y)=\gcd(x,y)$ and removing the power of two from $u$ gives the odd part of this gcd. When $u=0$ the conventions for subtraction and division give $a=b=d=0$, and both registers stay zero throughout.

Set $m=2\ell(u+4)$ and $D=2^m$. Initially $a,b<\sqrt D$. In one round put $e=b\bmod2$, take $f=e$ if $a\ge b$ and $f=0$ otherwise, and put $z=f(a-b)$. The update is

$$
a'=a-z,\qquad 2b'=b-ea+2z .\tag{A.1}
$$

For $u>0$ the first register is odd. If $b$ is even we halve it. Otherwise the smaller register survives and the new second register is half the absolute difference. The gcd is preserved, $a',b'<\sqrt D$ and $2a'b'\le ab$. Thus after $m$ rounds the second register is zero and the answer is $d$ times the first.

**A round of divisions.** Use the following place values and masks, the same in every round.

$$
 \begin{aligned}
 F&=D^{14}, & S&=D^3/2, & X&=D^7, & Y&=D^9,\\
 \beta&=DY, & Q&=2F+Y-1, &
 J_a&=(D^5-D^3)/3, & J_d&=D^2J_a .
 \end{aligned}
$$

In particular $J_a=2S\sum_{i=0}^{m-1}4^i$. The task of one round is to send

$$
       2(Da+b)F+\beta+\eta\quad\hbox{to}\quad
       2(Da'+b')+\eta,\qquad 0\le\eta<1 .
$$

The fraction $\eta$ accounts for lower places in the full integer. All divisions can equivalently be made after multiplying dividend and moduli by their common scale.

Use first the five moduli

$$
2DF-Y-X-2D,\quad 2Q,\quad Q-\beta-J_a,\quad
       2\beta-J_d,\quad\beta .\tag{A.2}
$$

Writing $T=2Da+b+\eta$, after the first three divisions the values are respectively

$$
 \begin{aligned}
 &2bF+(D+a)Y+aX+2Da+\eta,\\
 &eQ+(D+a-b)Y+aX+T,\\
 &(D+a-b+eD)Y+aX+eJ_a+T .
 \end{aligned}
$$

These follow by subtracting the indicated moduli $a,\lfloor b/2\rfloor,e$ times. Each value lies in the required range. Indeed $0\le T<S$, $D\ge64$, $a,b<\sqrt D$, and the parts following $2bF$ and $eQ$ are less than $2DY$. The third value is less than $3DY$. Since $0\le D+a-b+eD<3D$, its quotient on division by $2D$ is $f$. Indeed it reaches $2D$ precisely when $e=1$ and $a\ge b$. The last two moduli in (A.2) consequently leave

$$
((a-b)\bmod D)Y+aX+fJ_d+eJ_a+T .\tag{A.3}
$$

Indeed $aX+J_a+2J_d+T<Y$, so the subtraction of $J_d$ in the fourth modulus does not change the quotient.

For $(U,V)=(Y,D^2S)$ and then $(X,S)$ take the moduli

$$
2^iU-4^iV\qquad(i=m-1,\ldots,0).\tag{A.4}
$$

These move bit $i$ of the word at $U$ to the place $4^iV$. The quotient is precisely that bit. To check this, subtract the proposed multiple. The remaining word at $U$ is less than $2^i$. The masks $J_a,J_d$ mark the places $2\cdot4^iS,2\cdot4^iD^2S$. Each destination in (A.4) is therefore vacant when used. The two groups of paired bits, including $T$, occupy less than $SD^4=X/2$, since each base-four digit is at most three. Even allowing another $4^iV$, this part is below $X$. For $U=Y$ there is also the term $aX$, and $(a+1)X<Y$. These bounds put the remainder below $2^iU-4^iV$.

For $(V,c)=(D^2S,2D-2)$ and then $(S,1)$ take the pairs

$$
3\cdot4^iV+2^ic,\quad 4^iV\qquad(i=m-1,\ldots,0).\tag{A.5}
$$

At place $4^iV$ the digit is twice the corresponding flag $f$ or $e$ plus the bit just moved. The first division subtracts $2^ic$ from the low part precisely for digit three. The second clears the digit. To justify that all these subtractions are possible, observe that their sum is $(2D-2)z+ea$, since $f=1$ implies $(a-b)\bmod D=a-b$. Even after all of them the low part is

$$
              T-(2D-2)z-ea=2(Da'+b')+\eta\ge0 .
$$

Thus no partial sum can cause a borrow from a higher place. This proves the round calculation, using $\tau=6m+5$ moduli.

**The two arguments of $I$.** Put $F_0=F^m$, $H=D^3F_0$ and $P=2H=2^W$, so that $W=14m^2+3m+1$. The initial dividend is

$$
A=H+2(Da+b)F_0+\beta\bigl(F_0\div(F-1)\bigr).\tag{A.6}
$$

Here $H\le A<2H-1$, since $\beta<F-1$ and $2(Da+b)+1<D^3-1$. Thus $\ell(A+1)=W$. Take $H$ as the first modulus. Then use the round just described multiplied throughout by $F^j$, for $j=m-1,\ldots,0$ in order. Each scaled modulus is less than $H$, since the unscaled moduli are less than $2DF$. The last term in (A.6) supplies $\beta$ at each scale. In units of $F^j$ the lower places contribute $\eta=\beta\sum_{i<j}F^{i-j}<1$. After the last round we have $2Da_m$, where $a_m$ is the surviving register. A last modulus $q=2D-d$ gives $da_m=\gcd(x,y)$, since $da_m\le u<q$.

We give the code of the list explicitly. For $J=P^m$ write

$$
 L_c(Z)=\frac{Z^m-c^m}{Z-c}
       =\sum_{i=0}^{m-1}Z^{m-1-i}c^i .
$$

Pack moduli as digits to base $P$, first modulus least significant, temporarily omitting the subtraction of one in (2.2). The parts (A.4) and (A.5) of one round have respective codes

$$
 \begin{aligned}
 U_0&=(J+D^2)\bigl(X L_2(P)-S L_4(P)\bigr),\\
 V_0&=S(J^2+D^2)(P+3)L_4(P^2)+(J^2+2D-2)L_2(P^2).
 \end{aligned}
$$

For instance the first $m$ digits of $U_0$ use $Y=D^2X$, and the factor $P+3$ in $V_0$ places the two members of each pair in consecutive digits. Starting with $U_0+J^2V_0$, prepend the five moduli in (A.2) from right to left by $v\mapsto Pv+r$ for a modulus $r$. Denote the resulting round code by $C$. Set $Z=P^\tau$ and $E=P^{m\tau+1}$. The second argument is

$$
B=H+PC\,\frac{E/P-F_0}{Z-F}
      +E(P-1+q)-\bigl(E\div(P-1)\bigr).\tag{A.7}
$$

The fraction is $\sum_{j=0}^{m-1}F^jZ^{m-1-j}$, which places the largest scale first. The last subtraction removes one in each digit preceding the final modulus. The term $E(P-1+q)$ supplies the digit $q-1$ and the leading one. Hence $I(A,B)=\gcd(x,y)$.

**Operation count.** We specify how to form these powers without variable exponentiation. For $n=u+4$ put

$$
 D=(G(4n)\div G(2n))\div2,\quad
 F_0=(G(D^4)\div G(D))\div G(D),\quad K_0=G(G(D)).
$$

With $K=G(P)=P^W$ and $\gamma=G(D^2)\div D$, use

$$
 \begin{aligned}
 E&=G(P\div\gamma)\div G(\gamma),&
 J^2&=K\div\bigl(G(P\div D)\div G(D)\bigr),\\
 J&=\bigl((K\div(J^2-1))\div P\bigr)\mathbin{\&}(J^2-1),&
 Z&=(J^2)^3P^5 .
 \end{aligned}
$$

The first row follows by subtracting squares of exponents, using $W-2(4m^2-m)=m\tau+1$. For $J$ expand the geometric quotient, noting that $W\equiv m+1\pmod{2m}$. Only the four values $L_c(Z')$ with $c=2,4$ and $Z'=P,P^2$ occur. Their numerators are differences between $J$ or $J^2$ and $D$ or $D^2$.

For a product $v=v_1\cdots v_r$ with $v^2\le K_*$ use

$$
        v=K_*\div\bigl((\cdots((K_*\div v_1)\div v_2)
                                      \cdots)\div v_r\bigr).
$$

For $v>0$ the inner quotient is at least $v$ and the remainder on dividing $K_*$ by $v$ is smaller than $v$. For $v=0$ use total division. Use $K_0=2^{m^4}$ for products through the five opening moduli, all below $P$, and $K$ for the remaining products, all below $P^{m\tau+3}$. Indeed $m^4\ge2W$ and $W>2(m\tau+3)$ for $m\ge6$. A stored quotient $K_*\div v_1$ saves one operation on a later product.

The following table counts all operations, including the last application of $I$.

$$
\begin{array}{lrr}
 \text{Quantities formed} & \text{Cost} & \text{Total}\\ \hline
 u,a,b,d,n,D                                      &17&17\\
 G(D),K_0,D^2,D^3,D^4,X,Y,\beta,F                  &17&34\\
 F_0,H,P,K,2D                                      & 8&42\\
 A,q                                               &14&56\\
 S,D^5,J_a,J_d,Q,\ \text{five opening moduli}       &19&75\\
 \gamma,E,J^2,J,P^2,Z                              &23&98\\
 U_0                                               &17&115\\
 V_0                                               &18&133\\
 C                                                 &18&151\\
 B,\ I(A,B)                                        &17&168
\end{array}
$$

The first row uses ten operations through $d$ and seven more for $n,2n,4n,D$. In the second row form the powers of $D$ by adding exponents $1+1,2+1,2+2,3+4,7+2,9+1,7+7$, retaining each inner quotient. This costs $2+3+6\cdot2$ operations including the two applications of $G$. Use the quotient for $D^3$ again in $H$. In forming $A$ reuse the quotients for $D$ and $\beta$. Thus $Da+b$ takes three operations and $q$ one. Doubling the product of $Da+b$ by $F_0$ takes four including the product. The last term of (A.6) takes four and the two additions give fourteen in all. For (A.2) use $D^5=X\div D^2$, $J_d=(X-D^5)\div3$ and the retained quotient for $F$.

For $E,J^2,J,P^2,Z$ the costs are $6,4,4,3,6$, respectively, retaining $K\div P$ and $K\div J^2$. Each $L_c$ costs three. Use $K\div S$ again in $V_0$. For $C$ the initial combination costs three operations and each prepended modulus costs three. In (A.7) the fraction costs four, its product with $PC$ costs three using $K\div P$, and the rest costs nine before the final $I$. The largest register is $K=2^{W^2}$, proving the bit bound.

## AI Assistance Disclosure

The author used OpenAI language models to assist with mathematical arguments, computational checks, and the preparation and editing of the manuscript.

## References

[1] J. P. Jones and Y. V. Matijasevich, [Basis for the polynomial time computable functions](https://doi.org/10.1515/9783110848632-023), in R. A. Mollin (ed.), *Number Theory*, de Gruyter, Berlin, 1990, 255–270.

[2] M. Prunescu, L. Sauras-Altuzarra and J. M. Shunia, [A minimal substitution basis for the Kalmár elementary functions](https://doi.org/10.1093/logcom/exag010), *Journal of Logic and Computation* **36** (2026), no. 3, exag010.

[3] S. A. Volkov, [Finite bases with respect to the superposition in classes of elementary recursive functions](https://arxiv.org/abs/1611.04843v3), dissertation, Moscow State University, 2009, English translation, arXiv:1611.04843v3 (2016).

[4] H. J. Karloff and W. L. Ruzzo, [The iterated mod problem](https://doi.org/10.1016/0890-5401(89)90008-4), *Information and Computation* **80** (1989), 193–204.

[5] S. Mazzanti, [New substitution bases for complexity classes](https://doi.org/10.1002/malq.201800055), *Mathematical Logic Quarterly* **66** (2020), 37–50.

[6] N. Pippenger and M. J. Fischer, [Relations among complexity measures](https://doi.org/10.1145/322123.322138), *Journal of the ACM* **26** (1979), 361–381.

[7] E. Allender, A. Krebs and P. McKenzie, [Better complexity bounds for cost register automata](https://doi.org/10.4230/LIPIcs.MFCS.2017.24), in *42nd International Symposium on Mathematical Foundations of Computer Science*, LIPIcs **83** (2017), 24:1–24:14.

[8] F. C. Hennie and R. E. Stearns, [Two-tape simulation of multitape Turing machines](https://doi.org/10.1145/321356.321362), *Journal of the ACM* **13** (1966), 533–546.

[9] D. A. Mix Barrington, N. Immerman and H. Straubing, [On uniformity within $\mathrm{NC}^1$](https://doi.org/10.1016/0022-0000(90)90022-D), *Journal of Computer and System Sciences* **41** (1990), 274–306.

[10] W. Hesse, E. Allender and D. A. Mix Barrington, [Uniform constant-depth threshold circuits for division and iterated multiplication](https://doi.org/10.1016/S0022-0000(02)00025-9), *Journal of Computer and System Sciences* **65** (2002), 695–716.

[11] Y. Lin-Kriz and V. Y. Pan, [On parallel complexity of integer linear programming, GCD and the iterated mod function](https://dblp.org/rec/conf/soda/Lin-KrizP92), in *Proceedings of the Third Annual ACM-SIAM Symposium on Discrete Algorithms*, 1992, 124–137.

[12] M. Gouicem, [Modular multiplication and division algorithms based on continued fraction expansion](https://doi.org/10.1109/ARITH.2015.21), in *22nd IEEE Symposium on Computer Arithmetic*, 2015, 137–143.

[13] L. G. Valiant, [The complexity of enumeration and reliability problems](https://doi.org/10.1137/0208032), *SIAM Journal on Computing* **8** (1979), 410–421.

[14] M. W. Krentel, [The complexity of optimization problems](https://doi.org/10.1016/0022-0000(88)90039-6), *Journal of Computer and System Sciences* **36** (1988), 490–509.

[15] S. Arora and B. Barak, [Boolean circuits](https://doi.org/10.1017/CBO9780511804090.009), in *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Chapter 6.

[16] J. Stein, [Computational problems associated with Racah algebra](https://doi.org/10.1016/0021-9991(67)90047-2), *Journal of Computational Physics* **1** (1967), 397–405.
