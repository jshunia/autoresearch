# The all-height characteristic-5 switch for the quartic–quintic family

Proof supplement to the corrected conditional Beal draft. This replaces weak Serre modularity over the real quadratic field in the finite quartic–quintic sieve. It does not replace the height hypotheses.

## 2. An all-height 5-isogeny exclusion in the quartic–quintic family

Let X⁴+Y⁵=Zᵖ be primitive and nonzero, p≥11 prime. Put a=X², d=Zᵖ. The elliptic curve E: y²=x³−2ax²+dx is the quadratic twist used for the characteristic-5 switch in the quartic–quintic proof. If E has a rational 5-isogeny, then Z is even and the following very restricted branch is necessary.

Choose the two abscissas r,s of the four nonzero points in its kernel. They are nonzero and distinct and have rational sum S and product R. Duplication gives
\[
 (x²-d)²=4R(x²-2ax+d)\quad(x=r,s).
\]
Taking the remainder modulo x²−Sx+R gives S²=5R−2d+d²/R and 8a=(1+4d/R−d²/R²)S. Write 5R/d−1=u/v in lowest terms, v>0, W=u+v. Substitution gives
\[
 -Y^5/Z^p = u(u-4v)^5/(64vW^5),
\qquad
 X^4/Z^p = A^2 B/(64vW^5),
\]
where A=u²+22uv−4v² and B=u²+4v². None of u,v,W,u−4v,A is zero. Let δ=[2|u], e=[5|W]. The gcd of the first numerator and denominator is precisely G=2^(6δ)5^(5e): away from 2,5 the linear factors on opposite sides are coprime; at 2, even u gives odd v,W and numerator valuation ≥6; at 5 the smaller of v₅(W),v₅(u−4v) is one when 5|W, since 5∤v. Hence
\[
 |Z|^p=64v|W|^5/G,\quad X^4=A^2 B/G,\quad |Y|^5=|u(u-4v)^5|/G.
\]
The last identity and gcd give u=2^δ U⁵ for signed U. The odd part of v is a p-th power. The squareclass of B is 5^e. Every odd common prime of A and B is 5: subtract to get 2v(11u−4v), then use gcd(u,v)=1 and 11²·4+4²=500. A common prime 5 forces 5|W.

If Z is odd, u must be even. Write v=Vᵖ and u=2U⁵. If U is odd, B has valuation 3 at 2, impossible by its squareclass. Thus U is even and B/4=U¹⁰+v²≡1 mod 8 forces e=0. The two factors A/4 and B/4 are odd, and coprime by the preceding resultant; their product with A/4 squared is X⁴. Hence U¹⁰+v²=L⁴ for a positive odd integer L. The positive coprime odd numbers L²±U⁵ multiply to V^(2p); they are distinct 2p-th powers and sum to 2L². This contradicts [Bennett–Skinner, Theorem 1.1](https://doi.org/10.4153/CJM-2004-002-2) at n=2p,C=2.

If Z is even then u is odd. If v is even, W is odd and B≡1 mod 8 forces e=0. Thus A² B=X⁴ and gcd(A,B)=1, so B=L⁴. The positive coprime integers (L²±u)/2 multiply to v². The odd one is D^(2p), the even one 2^α C^(2p), with α=2p v₂(Z)−12≥10. Their sum L² contradicts [Bennett–Skinner, Theorem 1.2](https://doi.org/10.4153/CJM-2004-002-2) with n=p, coefficient of the square 1 and inputs D²,C² except possibly C=D=1. In that case 2^α+1 lies strictly between consecutive squares since α is even.

Only v odd, W even remains. Then u is odd, B≡5 mod 8 forces e=1. Write W=5D; the factors become B=5(5D²−2Dv+v²), A=25(D²+4Dv−v²), and v=Vᵖ. Consequently B=5L⁴ or 125L⁴, since away from 5 every prime of B has valuation divisible by 4 and the 5-valuation is odd. The second possibility requires 5∥W and v≡2D mod 5. In both cases v₂(W)=(p v₂(Z)−6)/5 is positive integral. No exclusion of this last branch follows just from the factorization.

In the excluded branches E[5] is irreducible over Q, hence absolutely irreducible by oddness. At 5 it is semistable: Δ=−64Y⁵ d² and c₄=16(4a²−3d) show this immediately. Absolute irreducibility remains upon restriction to Q(ζ₅), since otherwise the cyclic quotient would permute two lines and a tame generator above 5 would have eigenvalue ratio −1. Semistable inertia has ratio of order 4 or 6 after semisimplification. Thus on the odd-Z branch one can replace the weak Serre assumption by [CKVT, Theorem 4.1](https://arxiv.org/pdf/2605.02632#page=8), modularity of E over Q, cyclic base change and quadratic twist over K, then [Khare–Thorne, Theorem 1.1](https://arxiv.org/pdf/1503.03796#page=2) applied to the weight-two 5-adic Frey lift. This argument concerns characteristic 5 only. It does not prove irreducibility in characteristic p or exclude irreducible comparators. For even Z it shows a failure of the switch via a rational 5-isogeny would require the last branch.

## 3. Completing the rational 5-isogeny exclusion, including p=11

This supplements §2, . It removes the *weak Serre over Q(√5)* assumption in the quartic–quintic proof. It does not remove the (separate) exponent-p height and comparator deficits in the Beal argument.

Suppose we are in §2's last branch. Then v=V^p is positive odd, W=5D, v₂(D)=k≥1, and the odd part of |D| is a p-th power, since gcd(D,v)=1 and |Z|^p=64v|D|⁵. Thus p divides 6+5k. Now
\[
 (D-v)^2+4D^2=B/5=c^2 L^4,\qquad c=1\text{ or }5
\]
with L odd positive. The two positive integers (cL²±(D−v))/2 are coprime since a common prime would divide D and v; they have product D² and opposite parity. Hence for odd coprime integers a,b,
\[
 b^{2p}+2^{2k}a^{2p}=cL^2.
\]
For c=1 this is impossible by Bennett–Skinner Theorem 1.2 with n=p and powers of a²,b²; the exceptional |ab|=1 gives 1+4^k between consecutive squares. For c=5 and k≥2 the equation fails mod 8. Hence c=5, k=1 and p=11.

Write r=a^11,s=b^11 taking signs so that
\[
 D=2rs,\qquad v=D\pm(s^2-4r^2)=V^{11},\qquad
 u=5D-v=U^5,\qquad s^2+4r^2=5L^2.
\]
Here a,b,L are odd and 5∤ab by primitivity. Reduction modulo 121 **forces 11|a**. The complete image of (r,s,D,v,u) is (0,±1,0,±1,∓1), with four choices and independent signs on s,v. The following is an exact finite verification (also run in JavaScript):

~~~python
M = 121
P = lambda n: {pow(i,n,M) for i in range(M)}
A, B, C = P(11), P(5), {5*x % M for x in P(2)}
S = set()
for r in A:
    for s in A:
        if r%11 == s%11 == 0:
            continue
        D = 2*r*s % M
        for e in (-1,1):
            v = (D + e*(s*s-4*r*r)) % M
            u = (5*D-v) % M
            if v in A and u in B and (s*s+4*r*r)%M in C:
                S.add((r,s,D,v,u))
assert S == {(0,s,0,v,M-v) for s in (1,120) for v in (1,120)}
~~~

Use [Bennett–Skinner, §§2–3, Lemmas 2.1, 3.2, 3.3](https://doi.org/10.4153/CJM-2004-002-2) with coefficients (1,4,5), unknowns (b²,a²,L), exponent 11, choosing the sign of L to have L≡−1 mod 4. This is their case (iii), b in their notation equal to a²≡BC/4≡1 mod 4. Primitivity is automatic: 5 does not divide ab and any prime dividing L and one of a,b would divide both. Moreover 11|a implies |ab|>1. The curve
\[
 \mathcal E:\ y^2=x^3+5Lx^2+5a^{22}x
\]
has discriminant 2⁴·5³·a⁴⁴ b²². It has rational 2-torsion, and 𝓔[11] is irreducible since a reducible representation would supply a rational cyclic 22-isogeny. The cited lemmas give a weight-two newform with trivial character and level 2²·5²·2=200. At 11 the curve is multiplicative with discriminant valuation 44v₁₁(a), divisible by 11. This is why 11 is absent from the lowered level even here.

For completeness one need not rely on completeness of a table of forms. The dimension of S₂^new(Γ₀(200)) is 5. Indeed the full spaces at levels 20,40,50,100,200 have dimensions 1,3,2,7,19 by the genus formula; all other divisors have genus zero. The corresponding new dimensions are 1,1,2,1,5 by the usual oldform multiplicities. Five distinct rational newforms are supplied by modularity and the following models y²=x³+A x²+B x+C, taken from [Cremona's database](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999), lines 739–748. The displayed pairs of traces are distinct.

| Label | (A,B,C) | (v₂Δ,v₅Δ) | (a₃,a₁₁) |
| :-- |:-- |:-- |:-- |
| 200a1 | (0,125,−1250) | (11,8) | (−3,1) |
| 200b1 | (1,−3,−2) | (4,3) | (−2,−4) |
| 200c1 | (0,−50,125) | (4,7) | (0,4) |
| 200d1 | (−1,−83,−88) | (4,9) | (2,−4) |
| 200e1 | (0,5,−10) | (11,2) | (3,1) |

These conductor and trace entries may be verified without a database. The discriminants have only the two primes displayed and all valuations below 12, so the models are minimal. At 5 each c₄ is divisible by 5, hence additive with exponent 2. At 2, models b,d translate x↦x+1, y↦y+1, model c translates y↦y+1; each has 4|a₆ and v₂(b₈)=2, giving type III. In models a,e put respectively (x,y)↦(x+3,y+x+4) and (x+3,y+x+8); the resulting five coefficients are (2,8,8,144,−864), (2,8,16,16,−32), giving type II*. Ogg's formula gives conductor exponent 3 in each case. The pairs above are q minus the count of affine points over F_q.

At 3, neither a nor b can vanish mod 3: otherwise the equation becomes 1=−L². Hence 𝓔 has good reduction and even trace of absolute value ≤3 by its rational 2-torsion and Hasse. This rules out curves a,e. At 11 one must **not** compare unramified traces at the coefficient prime. Each remaining comparator has good ordinary reduction there (a₁₁=±4), so the unramified one-dimensional constituent of its 11-torsion has Frobenius eigenvalue a₁₁ mod 11. This follows directly by reduction to the étale torsion and the Frobenius characteristic polynomial. The other constituent is ramified by the determinant. For the multiplicative Frey curve the unique unramified constituent of its 11-torsion has eigenvalue ±1 by Tate uniformization, allowing the unramified quadratic twist. This is a contradiction.

Consequently the rational 5-isogeny obstruction is excluded in every branch, for every prime p≥11 and without a height restriction. The switch of §2 now always applies. No claim is made that this proves absence of all primitive (4,5,p) solutions: it only establishes modularity of their Frey variety subject to the given geometric comparison, independently of the weak Serre manuscript.

