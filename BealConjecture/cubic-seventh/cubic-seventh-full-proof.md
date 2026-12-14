# Cubic–seventh reduction: local proofs and quaternion coverage

Companion proof, December 14, 2026. This note concerns the four candidate exponents \(p=11,13,17,19\) in the signed primitive equation
\[
 X^3+Y^7=Z^p,\qquad |X|,|Y|,|Z|\ge2.
\]
All signs are included. Put \(t=-X^3/Y^7\) so \(1-t=Z^p/Y^7\). Let \(F=\mathbf Q(\zeta_{21})\), \(K=\mathbf Q(\theta)\), \(\theta=\zeta_7+\zeta_7^{-1}\), with \(\theta^3+\theta^2-2\theta-1=0\); \(\mathfrak r\) is the unique prime of K over 7. Prime 3 is inert. Write \(Z_o\) for the odd part of \(|Z|\).

## Dependencies and order of proof

- For irreducibility assume only \(p\log Z_o < 214,195,173\) respectively for \(p=11,13,\ge17\). These follow by rounding up [Zhou, arXiv:2510.05448v2, Proposition 6.5](https://arxiv.org/pdf/2510.05448v2#page=22). The terminal search additionally uses the external valuation, full-height and local-inequality certificates of the accompanying replay. Those are separate IUT-based assumptions, not implications of effective abc.
- The motivation is [Golfieri–Pacetti (GP), arXiv:2412.08804, §§4, 6.2, 7, 8](https://arxiv.org/pdf/2412.08804#page=21). For the local/trace input use the geometry of the Euler cyclic cover and [Golfieri–Pacetti–Rodriguez Villegas (GPRV), arXiv:2603.17978, Theorem 7.4 and Appendices A and B](https://arxiv.org/pdf/2603.17978#page=51). We give a direct abelian summand over K, normalize at weight one, and only use character formulas over F, not an expected trace formula at primes of smaller residue degree. For the toric degeneration use [Billerey–Chen–Dieulefait–Freitas, On Darmon's Program I, §7](https://arxiv.org/pdf/2205.15861#page=39). The explicit 7-Swan calculation below can replace the printed cases of [Cazorla García–Villagra Torcomian, Proposition 6.10](https://arxiv.org/pdf/2503.21568v2#page=35). Alternatively GP Corollary 7.5 applied to their plus motive with q,r=3,7 and coefficients 1 gives exponent ≤3 at both wild primes. Regard any application of recent preprint results, and any unverified finite certificate, as explicit inputs.
- No general cubic-field Serre conjecture is required. Weight-two modularity follows from the residual 7 switch and [Khare–Thorne, Theorem 1.1](https://arxiv.org/pdf/1503.03796#page=2). Prescribed level uses [Breuil–Diamond, Théorème 3.2.2, p. 937](https://smf.emath.fr/system/files/2017-08/ens_ann-sc_47_905-974.pdf#page=34). Use the standard conductor/discriminant identity, semistable reduction and Tate module comparison for abelian varieties, Raynaud's finite-flat tame weights, cyclic base change, local-global compatibility, Jacquet–Langlands and the Eichler mass formula.
- Logical order: construct the abelian threefold and its local bounds **before** any irreducibility or modularity claim. Use r37.py for absolute irreducibility in the exponent characteristic. Independently check the 7 switch for modularity, then prescribe weight and level. Cover every Hilbert component by the definite spaces. Only then apply terminal masks and height certificates.

## A rational abelian threefold, with determinant fixed

Consider the smooth completion C of
\[
 y^{21}=f(x)=t^{-7}x^{-4}(1-x)^{-10}(1-tx)^{10}.
\]
The four exponents at \(0,1,1/t,\infty\) are prime to 21; the cover is connected of genus 20 by Riemann–Hurwitz. For the deck generator \(\sigma:y\mapsto\zeta_{21}y\), each nontrivial character has two-dimensional first cohomology (equivalently, the rank-one local system on the four-punctured sphere has Euler characteristic −2 and no end invariants). Two automorphisms over \(\mathbf Q\) are
\[
 \alpha:(x,y)\mapsto(1/(tx),1/y),\qquad
 \beta:(x,y)\mapsto\big((1-tx)/(t(1-x)),t^3x^2(1-x)^4(1-tx)^{-4}y^8\big).
\]
Indeed \(f(\alpha x)=1/f(x)\), and \(f(\beta x)/f(x)^8\) is the 21st power of the stated multiplier. The two maps on x commute and square to 1. The same holds for their lifts because a discrepancy would be a rational deck transformation, necessarily trivial. They act on deck characters by −1 and 8, generating the subgroup \(H=\operatorname{Gal}(F/K)\) of order four.

Take the image A in the Jacobian of an integral multiple of the rational idempotent given by the primitive deck-character projector times the H-average. The projectors commute, are defined over \(\mathbf Q\), and are self-adjoint. On the twelve primitive characters there are three free H-orbits; the invariant space projects isomorphically to one two-dimensional component per orbit. Thus A is an abelian threefold over \(\mathbf Q\). The scalars from the primitive cyclotomic algebra fixed by H give self-adjoint real multiplication by K defined over K. Integrally \(\sigma^3+\sigma^{-3}\) preserves A, generates \(\mathcal O_K\), and its Galois conjugates are the other embeddings of \(\theta\). Consequently each Tate component is two-dimensional over the corresponding coefficient field, has determinant cyclotomic by the polarization and weights 0,1 at every embedding. Over F the component identifies with a primitive eigenspace of C. This is the weight-one Euler normalization, not the trace divided by the norm of the prime. The isogeny projector need not be integral at 3 or 7: use characteristic-zero good-prime traces before reducing a stable lattice at these primes.

At a prime of F of residue size Q prime to 21, let \(\chi\) be its order-21 power-residue character. Away from the boundary the component trace is
\[
 -\sum_x \chi^{-4}(x)\chi^{-10}(1-x)\chi^{10}(1-tx)\chi^{-7}(t).
\]
Use character value zero at a zero argument. This is the direct eigenspace point count (GPRV Theorem 7.4); replacing the chosen primitive character by its inverse does not matter. At conjugate primes all three coefficient conjugates occur, by the cyclotomic action on \(\chi\) and rationality of t. In particular, this statement also holds when a rational prime splits in K but has residue degree two in F, by evaluating over the latter residue field.

## Boundary places not over 3 or 7

Suppose q is the rational residue characteristic. At \(q\mid X\) the valuation of t is a positive multiple of 3; at \(q\mid Y\) it is a negative multiple of 7. The GPRV Theorems B.1, B.3 hypotheses are respectively
\[
 (21,-4,-10)=(21,-14,10)=1,\qquad
 (21,6,-10)=(21,-4,10)=1
\]
with parentheses here denoting gcd. The two primitive tail components exhaust the dimension. The tame cover is unramified on this summand: at the first degeneration the ramification index at the joining point is \(21/\gcd(21,-14)=3\), at the second \(21/\gcd(21,6)=7\); these divide the indicated valuations, and the tail coefficients are units. This is also the finite-order inertia calculation in GP Theorem 2.9. Unramifiedness outside F descends at these places since \(F/K\) is unramified there. Good reduction of A, including in case q=p, follows by applying Néron–Ogg–Shafarevich at an auxiliary characteristic. Write u for t stripped of its uniformizer power. With \(J(i,j)=\sum_x\chi^i(x)\chi^j(1-x)\), the traces on the Euler eigenspace are
\[
 -\chi^{-7}(u)J(-4,-10)+\text{complex conjugate}\quad(q\mid X),\qquad
 -\chi^{-3}(u)J(-4,10)+\text{complex conjugate}\quad(q\mid Y).
\]
For example, at zero the second term uses \(\chi^{7}(u)J(-14,10)\) with the same minus sign. At infinity the other Jacobi sum is \(J(6,-10)\). Use \(J(i,j)=J(-i-j,j)\) by inversion and \(\chi(-1)=1\). These are the actual component counts in the proof of GPRV B.1 and the corresponding computation in B.3. At q=2 the same formulas hold over \(\mathbf F_{64}\).

At \(q\mid Z\), set \(s=1-t,\ u=1-x,\ v=s/u\). The local semistable base has \(uv=s\). The radicand is \(x^{-4}(t+v)^{10}t^{-7}\), a unit reducing to 1 at the node. The two reductions are \(y^{21}=x^{-4}\) and \(y^{21}=(1+v)^{10}\), both rational after normalization. There are 21 transverse nodes of thickness \(v_q(s)=p v_q(Z)\), all split over the unramified extension containing \(\mu_{21}\). The other branch sections on each component are disjoint and tamely fully ramified, with smooth normalization. The dual graph has first Betti number 20. This description also holds in the one-parameter family over \(\mathcal O[[s]]\) at s=0 in both characteristics, and away from s=0 over \(\mathcal O((s))\) the normalized cover is smooth. Thus one can use the period argument of BCDF §7, Proposition 7.4 and proof of Theorem 7.5, on this full-rank toric degeneration. Every period valuation is a multiple of \(v_q(s)\); equivalently the monodromy pairing on graph cycles is the edge pairing with all lengths \(v_q(s)\). The p-torsion is unramified for \(q\ne p\), finite flat for \(q=p\) (all Kummer classes of periods are units modulo pth powers). These properties pass to the A-summand at p, since the projector denominators divide 84, and descend across the unramified extension. At \(q\ne p\) the two-dimensional trace over K is \(\pm(1+Nv)\), where v now denotes the K-place: the toric line and the lattice line split over F, whose local unramified degree over K is at most two, and the determinant fixes the common sign.

At \(q=p\mid Z\) the same unramified sign twist gives an extension of 1 by the cyclotomic character modulo p. Lift the unit Kummer class to the p-completed units tensored with the coefficient ring. The local \(H^1_f(K_v,\mathbf Q_p(1))\) description gives a crystalline extension of weights 0,1 with cyclotomic determinant; twist back. Thus a crystalline weight-two lift exists also in this case. At good reduction use the original Tate lift. None of these arguments uses global irreducibility.

## Residual switches and the two wild bounds

Write \(V\) for the component of A. All comparisons over F below may be checked at the good degree-one primes of F (rational primes \(q\equiv1\bmod21\)), since the others have Dirichlet density zero in F, then by Chebotarev and Brauer–Nesbitt. Compare semisimplifications; restriction to a wild group of characteristic distinct from the coefficient characteristic is semisimple and retains its whole action.

**Switch at 7.** The smooth character sum mod 7 becomes the order-3 cover
\(w^3=t x(1-x)/(1-tx)\), up to inversion of character. With \(v=2x-(1+w^3)\) one obtains \(v^2=w^6+(2-4/t)w^3+1\). The quotient by \((w,v)\mapsto(1/w,v/w^3)\) has \(u=w+1/w,\ V=v(w+1)/w^2\) and \(V^2=(u+2)(u^3-3u+2-4/t)\). With \(s=1/(u+2), W=Vs^2,\ y'=(W-(1-3s))/2\), we get \(y'^2+(1-3s)y'=-s^3/t\). Set \(s=-9t x',\ y'=27t y''\). This is the elliptic curve
\[
 E:\ y''^2+(x'+1/(27t))y''=x'^3.
\]
The involution exchanges the two nontrivial deck eigenspaces, hence either has the elliptic trace. This shows that the switch uses \(t^{-1}\), not t, in Tate normal form.

At 3 scale E to \(y^2+3Xxy-Y^7y=x^3\), with \(\Delta=-27Y^{21}Z^p,\ c_4=9X(9X^3+8Y^7)\). If \(3\nmid YZ\), Ogg gives conductor exponent ≤3 since \(v_3(\Delta)=3\). If \(3\mid Y\) or \(3\mid Z\), \(v_3(c_4)=4\) or 2 respectively, \(v_3(j)<0\), hence at most tame quadratic twist of multiplicative. In every case Swan ≤1: if wild action is nontrivial there are no inertia invariants by determinant one on inertia. This transfers to A over K by the mod-7 comparison over F; restriction to the tame extension multiplies Swan by its ramification index on both sides, and K at 3 is unramified over \(\mathbf Q_3\).

**Switch at 3.** Reducing the order-21 character mod 3 gives an order-7 eigenspace, up to applying the cube automorphism to that character, of
\(w^7=x(1-tx)/(1-x)\). With \(v=2tx-(1+w^7)\), \(v^2=w^{14}+(2-4t)w^7+1\). Quotient by \((w,v)\mapsto(1/w,v/w^7)\), with \(u=w+1/w,\ V=v(w+1)/w^4\). The quotient is
\[
 C^+:\ V^2=(u+2)(D_7(u,1)+2-4t),\quad
 D_7(U,a)=U^7-7aU^5+14a^2U^3-7a^3U.
\]
It has RM by K by the same paired-character construction; the deck quotient on the genus-six curve has genus zero, and each paired component of its Jacobian projects to one of the eigenspaces. This proves the required comparison over F. The order of the chosen primitive character may permute the three RM embeddings, harmless below.

At 7, substituting \(U=Yu\) shows the eight branch points of \(C^+\) are \(-2Y\) and the seven roots of
\[
 R(U)=D_7(U,Y^2)+2Y^7+4X^3.
\]
The 2-torsion of its genus-three Jacobian is the even-subset space on the eight points modulo complements, equivalently the deleted permutation representation on the seven roots. The pro-7 wild group acts faithfully through reduction from its 2-adic image (kernel pro-2). If R is reducible over \(\mathbf Q_7\), there can be no nontrivial 7-group acting on the roots. If \(7\mid X\) or \(7\mid Z\), take \(U_0=-2Y\) or \(2Y\) respectively. Then \(R(U_0)=4X^3\) or \(4Z^p\), \(R'(U_0)=49Y^6\), and the quadratic Taylor coefficient is divisible by 49. The remaining nonleading coefficients are divisible by 7. Thus \(R(U_0+7h)/7^3\) has simple linear reduction with unit slope and a Hensel root. In the remaining irreducible case \(7\nmid XZ\), the polynomial discriminant has valuation 7, from the Dickson derivative or \(\operatorname{disc}(R)=\pm7^7(16X^3Z^p)^3\). Its reduction is the seventh power of a linear polynomial, and every root-field extension here is totally ramified: an unramified extension of degree seven would have discriminant valuation 0, incompatible with the odd polynomial valuation by the index-square formula. By conductor–discriminant the 7-point permutation representation has Swan at most \(7-6=1\). Nontrivial wild subgroups act by full 7-cycles, so the 2-adic Jacobian has precisely the same wild codimensions of invariants (invariants commute with reduction for odd-order groups). Restrict to the tame cubic K at 7, multiplying this bound by 3. The three RM components have equal Swan by Galois conjugacy over \(\mathbf Q_7\), hence ≤1 per component. Transfer by the mod-3 comparison over F and divide by the common tame ramification factor.

Here the use of different Tate characteristics is justified by the usual semistable filtration: after a finite Galois extension giving semistable reduction, each inertia element acts on the abelian part by an algebraic automorphism, on the torus and dual lattice by integral matrices. Traces of inertia on the graded pieces are rational and independent of auxiliary Tate prime. The same holds after composition with each integral RM endomorphism defined over K, so resolving the three coefficient traces with the invertible embedding matrix of \(1,\theta,\theta^2\) gives independence for each component. In particular, the above Swan upper bounds give full conductor exponents ≤3 at 3 and 7 for the characteristic-p component. This is also why local semisimple inertia traces lie in K.

## Absolute irreducibility at p

If reducible over the closure, the semisimplification of \(V\bmod\mathfrak p\) is \(\chi\oplus\bar\epsilon\chi^{-1}\). Here \(\mathfrak p\) is a prime of K over the exponent p, and \(\bar\epsilon\) denotes the mod-p cyclotomic character. The characters are distinguished by complex conjugation. Their conductors away from p divide \(3\mathfrak r\), since the two conductor exponents agree at such places, and their sum is ≤3 at either bad prime. At p use finite flatness over unramified fields: Raynaud's theorem gives inertia digits 0 or 1 at each of the three residue embeddings (for the inert place they are the exponents \(s_1+p s_2+p^2 s_3\) of a niveau-three character).

The totally positive unit \(\theta^{78}\) is 1 mod \(3\mathfrak r\). The order of \(\theta\) mod 3 is 13, since it has norm 1 and is not 1, and \(\theta\equiv2\bmod\mathfrak r\) has order 3. The norm of \(\theta\) is 1. Mixed digits would give a singleton or its complement in the reciprocity relation, forcing one conjugate of \(\theta^{78}\) to equal 1 modulo \(\mathfrak p\). Applying this to all conjugate units forces all three conjugates to equal 1, i.e. \(\theta^{78}=1\bmod p\mathcal O_K\). In the basis \(1,\theta,\theta^2\) its residues at p=11,13,17,19 respectively are (8,0,8), (9,8,9), (13,5,5), (1,17,1), all impossible.

After switching constituents, \(\chi\) is unramified at p. The class number is one by the Minkowski bound \(42/27<2\). The ray group for \(3\mathfrak r\) with all signs has exponent dividing 2: its odd part would be a quotient of the order-13 and order-3 groups above, killed simultaneously by \(\theta\); each local group and each sign has 2-part of exponent at most 2. Hence at any good q split completely in F the trace at every prime of K over q must be \(\pm(1+q)\bmod\mathfrak p\). Since the three coefficient conjugates occur for the same chosen \(\mathfrak p\), a computed trace T must satisfy
\[
 T^2-(1+q)^2=0\pmod{p\mathcal O_K}.
\]
Here p is unramified; no assumption about matching signs is needed.

The integer script r37.py tests every smooth t and both endpoint sets above, even allowing arbitrary nonzero leading units. It writes an element of \(\mathbf Z[\zeta_{21}]\) in the tensor basis formed by powers of \(\zeta_{21}^7,\zeta_{21}^{15}\), removes the last power in each factor by the geometric sum, checks that the sum is real and in the cubic subfield, then squares in the cubic quotient ring. There is no possible trace for \(q\nmid Z\) in these lists:

| p | primes forced to divide \(Z_o\) |
|---|---|
| 11 | 43, 211, 379, 547 |
| 13 | 43, 337, 379, 421 |
| 17,19 | 43, 127, 211 |

The product of each row raised to p exceeds \((68/25)^h\) for h=214,195,173 respectively and \(e<68/25\). Thus the height assumption contradicts reducibility. This has been checked both by a separate JavaScript calculation and the accompanying Python replay. Restriction to \(G_{K(\mu_p)}\) remains absolutely irreducible: otherwise an invariant line and its translates give a system of two lines (one line or a scalar subgroup with cyclic quotient contradicts absolute irreducibility). A tame generator above p surjects onto the cyclotomic quotient, so it exchanges the lines and has eigenvalue ratio −1. Finite-flat tame weights forbid this: at common niveau h the absolute difference of the two exponents is at most \((p^h-1)/(p-1)<(p^h-1)/2\).

## Modularity and the prescribed conductor

The rational point (0,0) on E has order three. Reducibility of \(E[7]\) would give a rational 21-isogeny. The four possible rational j-invariants have denominators \(2^a,\ a\in\{1,3,7,21\}\); see e.g. [Chiloyan–Lozano-Robledo, discussion of 21- and 27-isogenies](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/tlm3.12024#page=14) or the rational-isogeny classification. The Tate normal form with \(T=1/t\) has \(j=27(9-8T)^3/(T^3(1-T))\). At every prime \(\ell\mid Z\), \(v_\ell(j)=3[\ell=3]-p v_\ell(Z)\). None of the denominators is possible, including \(\ell=2\) for any of our prime p. This uses the equation, not a blanket claim about arbitrary rational parameters. Irreducibility implies absolute irreducibility by oddness. At 7 the integral model \(y^2+3Xxy-Y^7y=x^3\) is semistable: if \(7\mid YZ\), \(c_4\) is a unit; otherwise \(\Delta\) is. Thus the tame exponents are the ordinary pair or the fundamental niveau-two pair (also the ordinary pair for multiplicative reduction). The same no-exchange argument implies absolute irreducibility over \(\mathbf Q(\mu_7)\), hence over K.

The semisimplified residual-7 components of A and E match on \(G_F\), as proved above. Restriction of a semisimple representation to a normal subgroup is semisimple. The nonzero space of \(G_F\)-intertwiners carries an action of the Klein group \(\operatorname{Gal}(F/K)\). Any eigenvector intertwines up to a quadratic twist over K. Absolute irreducibility on the E side makes that map an isomorphism. Thus the actual residual-7 component of A is absolutely irreducible, including on \(G_{K(\mu_7)}\), and modular of weight two by the modularity of rational elliptic curves, cyclic base change to K and quadratic twist. The base change is cuspidal (cyclic degree 3, or use irreducibility). The 7-adic RM lift is almost everywhere unramified, de Rham and of weights 0,1. Apply Khare–Thorne Theorem 1.1 and compatibility at good primes to obtain modularity of the p-component. This is the direct version of the GP §6.2 switch and does not require a cubic Serre conjecture or a global Beal result.

Use Breuil–Diamond Théorème 3.2.2 with determinant cyclotomic and S the places above \(3,7,p\). At 3,7 take the actual characteristic-zero components, retaining their Weil–Deligne types; for nonzero monodromy take the special line and its residual character divided by \(\bar\epsilon\). At p use the crystalline weight-two lifts proved above. For the potentially ordinary places take the corresponding line and its residual character divided by \(\bar\epsilon\); its Hodge–Tate-weight-one restriction to an open inertia subgroup distinguishes it and ensures descent. There is no p=5 exception. This gives a Hilbert cusp form of parallel weight two, trivial central character and level dividing \((3)^3\mathfrak r^3\) with the stated inertia types at 3,7 and residual traces elsewhere. All unramified prime tests omit the coefficient prime q=p.

## Why the two definite computations exhaust the space needed

At a split-algebra local GL₂ factor a principal series with trivial central character has even conductor. Any component discrete at 7 can be transferred to the algebra ramified at 7 and all real places. If not, its conductor at 7 is ≤2, and any discrete component at 3 can be transferred to the algebra ramified at 3 and all real places. This includes conductor-two discrete types, not just the odd exponents.

If both are principal series, the exponent at 3 is 0 or 2. In the latter case the two inertia characters are inverse tame characters of \(\mathbf F_{27}^\times\), of order dividing 26. They cannot have order divisible by 13. Indeed the prescribed inertia type comes from A and its semisimple traces lie in K by the semistable filtration argument above, whereas a primitive order-13 trace has degree six. Equivalently, at the auxiliary 7-component any order-13 inertia image would survive reduction in \(\mathrm{GL}_2(\mathbf F_7)\), whose order has no factor 13. Thus the only nontrivial possibility is quadratic scalar inertia. Twisting by the restriction of the quadratic character of \(\mathbf Q(\sqrt{-3})\) removes it, changes no other conductor and preserves the squared trace tests and the allowed signs at 2. The resulting form has level dividing \(\mathfrak r^2\) and is still principal series at 7.

There is no such form. The indefinite algebra ramified at exactly two real places gives the Hurwitz triangle group (2,3,7); see [Elkies, §1](https://arxiv.org/pdf/math/0409020#page=2). The narrow class number is one: \(\theta\) and its conjugates have one positive and two negative signs, and −1 gives the remaining sign generator. Thus the weight-two space at \(\mathfrak r^2\) has dimension the genus of the connected quaternionic curve. The index is \(|\mathbf P^1(\mathcal O/\mathfrak r^2)|=56\) by strong approximation. Elliptic elements of orders 2,3,7 have respectively 0,2,0 fixed cosets: their discriminants are −4, −3 and a unit multiple of \(\theta^2-4\) of valuation exactly 1. The first is nonsquare mod 7, the second has two simple roots, and the last cannot be a square mod \(\mathfrak r^2\). Orbifold area gives \(2g-2=56/42-2(1-1/3)=0\), so the dimension is one.

To exhibit a discrete member of this one-dimensional space, use the class-one algebra at 7 below with the maximal subgroup at 3 and central units times \(U_D^1\) at 7. Its functions are on \(C_8/\{\pm1\}\), since the unit \(\zeta_7\) projects to 1 and i to the order-two element. An order-four character of this quotient cannot be a one-dimensional norm character (trivial central character forces such a character to have order at most two). It therefore supplies a cuspidal constituent, discrete at 7 of conductor ≤2 by local Jacquet–Langlands. This fills the genus-one space and contradicts the assumed principal-series component. No indefinite Hecke computation is required.

## Definite algebras, local characters and dimensions

Use the global Jacquet–Langlands correspondence at every real place and at the chosen finite place. Write \(U_D^j=1+\mathfrak P_D^j\) in a local division algebra, with \(U_D^0=\mathcal O_D^\times\). The GL₂ conductor of a discrete-series representation is the least \(m\ge1\) such that its division correspondent is trivial on \(U_D^{m-1}\); see [Martin, §2 before Lemma 2.1](https://arxiv.org/pdf/1804.04234#page=8). In particular a bound of 3 requires only reduction mod \(\mathfrak P_D^2\), and all levels ≤2 have trivial action of \(U_D^1\).

For residue size R at the division place, write an element mod \(\mathfrak P_D^2\) as \(a+b\Pi\), with \(a,b\in\mathbf F_{R^2},\ \Pi a=\bar a\Pi,\ \Pi^2=0\), using bar for the Rth power. Modulo central units this gives
\[
 \mathbf F_{R^2}^{+}\rtimes(\mathbf F_{R^2}^{\times}/\mathbf F_R^{\times}),
 \quad z(g)=b/a,\qquad z(gg')=z(g')+(\bar a'/a')z(g).
\]
For a residue-unit coset \(r\) let \(j_g(r)=[ar]\) and
\(w_g(r)=z(g)\bar r/r\), which is independent of the scalar representative.
Then
\[
 w_{gg'}(r)=w_{g'}(r)+w_g\bigl(j_{g'}(r)\bigr).
\]
Indeed, the coefficient of \(\Pi\) in \(gg'\) is \(ab'+b\bar a'\).
The array `S7` in `d7.py` computes \(w_g(r)\) directly. The field
term assembled by `stem` and `wex` in `d3-blocks.py` equals
\((b/\bar a)\overline{ar}/(ar)=w_g(r)\).
Every representation has some character of the additive subgroup. Conjugation by residue units moves its parameter \(\lambda\) under the norm-one group. Therefore one need only test the zero character and one per nonzero norm, using **all** \(R+1\) residual multiplicative cosets for each. In particular the zero-character block is not a Steinberg-only test.

At the split place 3 of the ramified-7 algebra take \(\pi=3,\ k_3=\mathbf F_{27}\). For conductor ≤2 use the usual projective line at \(3^2\), of size 756. For exact conductor 3 take a \(K_0(\pi^3)\)-fixed vector (trivial central character) and translate by \(\mathrm{diag}(\pi,1)\); it is fixed by the subgroup with upper-right entry divisible by \(\pi\), lower-left by \(\pi^2\). Let \(I^+\) be the subgroup with lower-left divisible by \(\pi\) and diagonals equal modulo \(\pi\). On it the map
\[
 \begin{pmatrix}a&b\\c&d\end{pmatrix}\longmapsto
 (b/a,c/(\pi a))\bmod\pi
\]
is an additive quotient; its kernel fixes the translated vector. Project into its Fourier characters. Each nonzero component with a zero parameter would be fixed by \(I^+\) with one further entry vanishing. More precisely, to deduce smaller conductor, the original translated vector is also fixed by diagonal units. Group its Fourier components into orbits under these units. The sums for an orbit are still diagonal-unit invariant, so the orbit with first parameter zero is fixed by \(K_0(\pi^2)\) and that with second parameter zero by its conjugate by \(\mathrm{diag}(\pi,1)\). The zero orbit gives lower level as well. This proves no such component occurs at exact conductor 3. For the remaining characters, diagonal conjugation scales the two nonzero parameters inversely; it suffices to use \((1,n)\) for \(n\in k_3^\times\). The index is \((27+1)(27-1)=728\). At the split place 7 of the ramified-3 algebra only the ordinary projective line of size 56 is needed.

For the two definite algebras the Eichler maximal-order mass is \(|\zeta_K(-1)|(R-1)/4=(R-1)/84\), where \(\zeta_K(-1)=-1/21\) follows for example from the two nontrivial cubic Dirichlet characters mod 7 and the generalized Bernoulli formula. Use projective unit groups. Narrow class number one and the full signature map imply totally positive units are squares.

### Ramification at 7

Let \(L=\mathbf Q(\zeta_7)\), \(D=L+Li,\ i^2=-1,\ ia=\bar a i\). At finite places away from 7 the order \(\mathcal R=\mathcal O_L+\mathcal O_L i\) is maximal split, as is clear from the trace determinant in the basis \(1,\zeta_7,i,\zeta_7i\). Its reduced discriminant is \((\theta^2-4)=\mathfrak r\). At 7 the extension is ramified and −1 is not a residue square, so the algebra is division there and the order maximal. The norm is \(A\bar A+B\bar B\). A norm-one element has exactly one of A,B nonzero: each nonzero coefficient contributes at least three to the trace by AM–GM and the trace of 1 is three. A surviving coefficient has all complex absolute values 1, hence is a root of unity in L. Thus the projective group is dihedral of order 14 and exhausts the mass 1/14. There is one class.

The generator d7.py uses centered tuples \(A=\sum_{i=0}^6 a_i\zeta_7^i\), \(|\sum a_i|\le3\). The trace identity \(2\operatorname{Tr}(A\bar A)=7\sum a_i^2-(\sum a_i)^2\) bounds the enumeration for every chosen prime generator. If \(c_j=\sum a_i a_{i+j}\) cyclically then the norm coordinates in \(1,\theta,\theta^2\) are \((c_0-2c_2+c_3,c_1-c_3,c_2-c_3)\). Pair hash tables against the generator and divide by the 28 left units; the code checks \(N\mathfrak q+1\) neighbors. At split q use all three conjugate generators. Numerical real-root tests only select generators; exact norm, distinct conjugates, and existence of norm representatives certify the choices.

With \(\Pi=\zeta_7-\zeta_7^{-1}\), \(\zeta_7=1+\Pi/2\bmod\mathfrak P_D^2\). In the convention \(a+b\Pi\) above, A contributes constant \(\sum a_i\) and derivative \(\sum i a_i/2\), while B has the **negative** derivative multiplied by i. At a coset represented by r in \(\mathbf F_{49}^\times/\mathbf F_7^\times\), the additive character to evaluate on the right is at \((b/a)\bar r/r\). At 3 represent \(\zeta_7\) by the matrix with rows \((0,-1),(1,\theta)\), and choose a matrix i checked to square to −1 and anticommute with \(\zeta_7-\zeta_7^{-1}\). These generate the full local matrix ring. For a projective residue line choose a matrix g taking the first column to that line; then \(g\operatorname{diag}(l,1)\) over all nonzero residue l runs through the Fourier cosets. Matrix multiplication, reduction to these representatives and evaluation of the two additive characters give the packed input. No nonidentity projective unit fixes a point on \(\mathbf P^1(\mathbf F_{27})\): involutions have nonsquare discriminant, order-seven elements are nonsplit since \(7\nmid26\). The dimensions are \(8\cdot728/14=416\) and \(8\cdot756/14=432\).

Block identifier \(100e+n'\) uses e the F₇ norm of the additive parameter, with 0 for the zero character, and \(n'=0\) for the level-two split factor or 1 through 26 for the Fourier cases. ALL=1 enumerates all 189. By the **base-field** algebra automorphism \(\zeta_7\mapsto\zeta_7^2,\ i\mapsto i\), the uniformizer maps to \(2\Pi\bmod\mathfrak P_D^2\), and the norm parameter changes by a factor of 4 or its inverse. This permutes the split-place characters (all included), and permutes the prime ideals over each testing rational prime. Every test is symmetric under this last permutation, including the HGM masks. Thus e=0,1,3 suffice, giving the default 81 blocks. This is not an assumption of arbitrary Galois conjugacy at the fixed coefficient prime.

### Ramification at 3

The other algebra is \(D'=K(r)+K(r)i,\ r^2+r+1=0,\ ir=\bar r i,\ i^2=-1\). Here \(-1\) is nonsquare mod 3 in \(\mathbf F_{27}\); the order \(\mathcal R'=\mathcal O_K[r]+\mathcal O_K[r]i\) has reduced discriminant (3) and is maximal. Its norm-one projective group is dihedral of order 6, by the same AM–GM argument with sixth roots of unity. Put \(s=1+2r\), \(b=\theta+\theta^2\), and \(U=((2-b)s+b i)/2\). Then \(U^2=\theta^2-4\), so \(\zeta_7\) embeds as \((\theta+U)/2\). A right ideal I giving the other class equals the maximal order away from 2, and locally at 2 consists of matrices with both columns in
\(4\mathcal O_{K,2}^2+4\zeta_7\mathcal O_{K,2}^2\).
This lattice is stable under \(\zeta_7\) by its quadratic equation. In basis \(1,r\) take
\(s=\left(\begin{smallmatrix}1&-2\\2&-1\end{smallmatrix}\right)\),
\(i=\left(\begin{smallmatrix}a&1-a\\1&-a\end{smallmatrix}\right)\)
with \(a^2-a+2=0,\ a\equiv2\bmod4\).
Then \(4\zeta_7\bmod4\) has rows \((2\theta+2+b,b),(-b,2\theta+2-b)\). Its image has equation \(x+(1+2b)y=0\bmod4\). Thus I has norm ideal (4) and left order containing \(\zeta_7\).

The second projective unit group has order exactly 7. A projective finite-order element has a norm-one lift with trace in K, permitting only orders 1,2,3,7 (real cyclotomic subfields). A finite subgroup of \(\mathrm{SO}(3)\) containing a seven-cycle must here be cyclic or dihedral of order 14. The latter would have a norm-one lift of a conjugating involution squaring to −1, identifying the algebra with the ramified-7 algebra, impossible. The two distinct classes account for mass \(1/6+1/7=13/42\). For the implementation use the accompanying b37-d3.cpp and d3-blocks.py. There are 27 additive norm choices in \(\mathbf F_{27}\), all paired with the split level \(\mathfrak r^2\). Keep all quotient multiplicative cosets for the zero parameter also. In computing quaternionic functions, a stabilizer acting by nontrivial character forces a zero value on that orbit; the computation must include this check. The parent’s separate data supply the neighbor-generation and replay certificates for this algebra.

## What the finite matrices prove

For a weight-two trivial-character form of the specified local kind, pick the indicated local projections (and spherical vectors elsewhere). This gives a nonzero simultaneous Hecke vector in the finite quaternionic space. Orbit coordinates have multipliers of order dividing 21. Choose a finite extension of the p-adic field containing the Hecke and character values, scale so a coordinate is a unit, and reduce. Projection onto local additive parameters can be made after fixing the embedding of the roots of unity; as the parameters vary they exhaust all such characters. Stabilizer equations and transition sums remain valid. This gives a nonzero common eigenvector over an algebraic extension; no semisimplicity or assumption on the coefficient degree of an unknown comparator is needed.

For a rational q split in K, let \(A_q,B_q,C_q\) be the three commuting individual Hecke matrices. The tests use the three elementary symmetric polynomials in \(A_q^2,B_q^2,C_q^2\), not the individual eigenvalues. At \(q\equiv1\bmod21\) the coefficient value to be conjugated is \(U=T_q^2\). Otherwise use the formulas over \(\mathbf F_{q^2}\) and \(U=T_{q^2}+2q\), since the determinant at degree one is q. The three conjugates of U give integral elementary symmetric values; hence every tested eigenvalue lies in \(\mathbf F_p\). At \(q\mid Z\) use \(U=(q+1)^2\) rational. The inert rational prime 2 has K-norm 8. Exactly one variable is even. In \(\mathbf F_{64}\), t stripped of its 2-power is 1 in the residue field. The endpoint Jacobi counts are −16 for X even and 9 for Y even, giving \(T_2^2=0,25\) respectively. Z even gives \(\pm9\) for \(T_2\). Thus one tests \(T_2=0,\pm5,\pm9\bmod p\), with the appropriate parity in each branch.

The h37.py script generates the symmetric triples and their permitted residue classes. For \(q\nmid Z\), let h denote the discrete log of \(Z^p\) modulo \(g=\gcd(21,q-1)\) in a fixed generator. If \(q\nmid XY\), then
\(h=\log(1-t)-7\log t\bmod g\):
reduce separately modulo the factors 7 and 3 and use \(\log(-1)=0\bmod g\). If \(q\mid X\), h vanishes modulo \(\gcd(7,g)\), and the stripped t has log −h modulo \(\gcd(3,g)\). If \(q\mid Y\), h vanishes modulo \(\gcd(3,g)\), and the stripped t has log h modulo \(\gcd(7,g)\). For extension degree two use the generator raised to \(q+1\) on the base field. All expressions allow signed Z. The branch \(q\mid Z\) is separate. These masks are necessary, not claimed sufficient.

The b37.cpp solver uses a finite field containing \(\mu_{21}\), with primitive generators verified by full multiplicative cycles; Zech logarithms implement addition. Thus even eigenvectors defined only over a further extension are covered: the simultaneous linear kernels for the rational symmetric eigenvalues have unchanged dimensions on extension. Restriction to each space is checked by lifting the resulting coordinates back to the whole module. Noncommutativity of any required restricted pair aborts. No exclusion is made from an assumed absence of residual nonsemisimple congruences.

Reproduction for the ramified-7 input begins as follows. Select the corresponding accompanying ramified-3 generator for the other algebra with the same prime order. For q=p absolutely **no restriction** may be imposed at either Hecke or signed-base stage; for a clean p=13 replay omit q=13 in both input generators. The saved solver itself also skips q=p with a sentinel triple.

```sh
g++ -O3 -march=native -std=c++17 b37.cpp -o b37
python3 r37.py
python3 h37.py 2 13 29 41 43 127 > h37.in
python3 d7.py 2 13 29 41 43 127 > m7
./b37 h37.in 11 17 19 < m7 > o7
python3 h37.py 2 29 41 43 127 > h13.in
python3 d7.py 2 29 41 43 127 > m13
./b37 h13.in 13 < m13 > o13
```

These are starting lists, not claims that six primes alone clear all cases. Further split primes may be appended, including by replaying only block identifiers surviving a previous necessary test. Every such restriction requires saving the earlier exhaustive block transcript, prime lists, the final signed-base sieve and applicable independent height certificates. Assertions must be enabled. The accompanying C++ runs provide the computational exclusions; this note supplies coverage reasoning and is not a second independent full computational replay.


### Terminal outcomes (corrected signed replay)

The ramified-3 computation retains 10 unsigned base/parity pairs for 11,
192 for 13, and none for 17 and 19. The ramified-7 computation at 17 and
19 leaves only 27. At 11 it leaves the absolute bases 27, 81, 729,
279671081, and at 13 it leaves 27, 243, 729, 702985. The rational terminal
certificates leave only \(p=13, |Z|=7655, |Y|<2^{32}\) and
\(p=13, |Z|=243, |Y|<2^{28}\) for a direct CRT search. A fresh scan and
integer audit leave no candidate for either sign of \(Z\) in either case.
No restriction at 13 is used in characteristic 13.

Square bases are excluded by Poonen–Schaefer–Stoll's classification of
\(X^2+Y^3=Z^7\) (Duke Math. J. 137, 2007, 103–158, Theorem 1.1):
none of the possible absolute square-term bases there is itself a
\(p\)-th power for \(p=11,13,17,19\). The only leftover cube not already
square is \(|Z|=27\). Negate all three variables if necessary and put
\(A=3^p\). The factors of \(Y^7=(A-X)(A^2+AX+X^2)\) are coprime,
since \(3\nmid X\) and \(\gcd(A,X)=1\). Thus \(A-X=d^7\) and
\(e^7=d^{14}-3Ad^7+3A^2\) for integers \(d,e\). For \(|d|\ge121\)
we have \(|d|^7>A\) and \(|d|^5>6A\); the difference of \(e^7\) from
\((d^2)^7\) is nonzero and smaller in magnitude than \(|d|^{12}\),
already less than either neighboring seventh-power gap. The remaining
\(|d|\le120\) with \(3\nmid d\) are checked exactly by
`check-small-cubes.py`. The base 729 is already square.
