# Applications of the Grand Riemann hypothesis

Three research notes give conditional proofs for four questions about primes and elliptic surfaces. A fourth paper gives an unconditional geometric criterion and an independent check on the rank calculations. Each TeX file compiles on its own. The papers spell out the classical analytic hypotheses they use. The links to [constantterm/gln at 9924a353b78b](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) identify where those inputs are intended to come from. None of the new arguments has been verified in Lean. The papers and computational checks were developed with assistance from OpenAI Codex.

| Question | Principal result | Files |
| --- | --- | --- |
| How many Goldbach sums admit prescribed Hecke signs? | Theorem 1.2 and Proposition 4.1 in the Hecke paper | [PDF](output/pdf/hecke-signs.pdf) · [TeX](hecke-signs.tex) |
| How large are the gaps within one sign class? | Theorem 1.3 in the same paper | [PDF](output/pdf/hecke-signs.pdf) · [TeX](hecke-signs.tex) |
| Can a finite set of fibre counts recover ranks and their Galois action? | Theorems 1.1, 1.2 and 6.2 in the Nagao paper | [PDF](output/pdf/nagao.pdf) · [TeX](nagao.tex) |
| How quickly do joint Frobenius angles equidistribute in short intervals? | Theorems 1.1, 1.2 and 7.1 in the joint Sato–Tate paper | [PDF](output/pdf/joint-sato-tate.pdf) · [TeX](joint-sato-tate.tex) |

The separate [two-prime supplement](output/pdf/legendre.pdf) ([TeX](legendre.tex)) proves a rank-zero criterion for all elliptic K3 surfaces with section and 17 nonidentity fibre components. Its first four sections are independent of the anonymous results.

The original four-page note is archived unchanged as [PDF](original/prime-intervals.pdf) and [TeX](original/prime-intervals.tex).

## What the results say

### Prescribed signs

For each of two self-dual unitary cuspidal representations over $\mathbb Q$ of degree $r_i\ge 2$, prescribe a sign $\sigma_i$ and a fixed threshold $0\le\eta_i<1/r_i$. Require $\sigma_i a_{\pi_i}(p)>\eta_i$ in unitary normalization. For large $X$ and $C\log^2 X\le H\le X/4$, at least $cH$ even integers in $(X,X+H]$ have at least $cX/\log^2 X$ representations with the prescribed signs on distinct prime summands. The constants depend on the data. The two representations can coincide. The second sign can even depend on the first prime.

The threshold $1/r$ is sharp for a deduction from the first two moments and support $[-r,r]$ alone. The stronger assumptions of Section 7 give an asymptotic count of pairs for positive-mass continuity sets when $H/\log^2 X\to\infty$. This is an average over sums. The proof gives no representation guarantee for a particular even integer.

For consecutive primes of one prescribed class with gaps $d_j$, the bounds are

$$
d_j\ll\sqrt{p_j}\log p_j,\qquad
\sum_{p_j\le X}d_j^2\ll X\log^3(2X).
$$

An isolated gap of length $2H$ produces just $H$ empty starting positions in Lebesgue measure. The mean-square bound permits an exceptional measure of order $X\log^2 X/H$. At $H=C\log^2 X$ this leaves Cramér's conjecture open.

### Elliptic K3 surfaces

The identity $-A_v=\operatorname{tr}(\mathrm{Frob}_v\mid V_\ell)$ is exact for the stated convention at singular fibres. The logarithmically weighted rank sum has error $O(\sqrt X\log^2(2X))$ with a sharp cutoff and $O_W(\sqrt X)$ for a fixed smooth weight. Restricting the prime sum to a Frobenius class recovers the corresponding value of the geometric Mordell–Weil character, with the class density factor.

For the finite rank test, Theorem 1.2 gives an explicit error $4B/\sqrt X$. Proposition 6.1 bounds the conductor appearing in $B$. Theorem 6.2 separates rational representations by testing finite twists. For fixed ground field the sufficient prime norm cutoff grows at most quadratically in $1+\log R$, where $R$ is the product of the excluded prime norms. Enumerating all the possible finite representations may be expensive.

On the surface $(t^3-t)y^2=x^3-x$ over $\mathbb Q$, the two tests at $X=2^{19}$ give multiplicity one for the trivial and quadratic characters. These exhaust the geometric rank bound of two. There is an independent geometric computation via $\operatorname{End}(E_{\overline{\mathbb Q}})$ in Section 7.

### An unconditional two-prime criterion

If the fibre configuration removes 19 classes, the residual space has dimension three. For a good place put $s=-A_v$. Discard $s\in\{-3,-1,1,3\}$ and form the set of negative square classes of $(s-e)^2-4$ for $e=\pm1$ with $|s-e|<2$. Theorem 4.1 of the supplement proves that **geometric rank zero is equivalent to finding two such places with disjoint sets**. In rank one the two-dimensional orthogonal complement forces a common class. In rank zero, openness in the ternary orthogonal group and Chebotarev produce separating primes. This is a variant of the discriminant method of van Luijk and Charles.

For $c\,t(t-a)y^2=x(x-1)(x-t)$ the supplement gives the rank and the character on the free part over number fields using a theorem of Ahlgren, Ono and Penniston. Over the rationals it proves a quantitative Nagao formula without RH via the Rankin–Selberg prime number theorem. Of the 21 rational parameters with $a,1-a$ units outside 2 and 3, exactly 16 have geometric rank zero. The primes 5, 7 and 11 suffice for all 16 certificates. The other five have geometric rank one. Section 5 separately checks 168 multiplicities with the conditional finite bound, using only fibre counts through $2^{14}$.

### Joint angles

For a fixed joint group $\mathrm{SU}(2)^k$ and a fixed finite Galois condition, the discrepancy of angle boxes divided by the length $H$ for the logarithmically weighted sum is

$$
\ll T^{-1/2}(1+\log T)^{k-1}\qquad(T\ge2).
$$

Take $T=H/(\sqrt X\log(2X))$ for every interval and $T=\sqrt H/\log(2X)$ for the root mean square over starting points in $[X,2X]$. In the latter assertion the supremum over boxes lies inside the norm. For small boxes use Theorem 1.2 instead, which takes account of the vanishing density at angles 0 and $\pi$. Theorem 7.1 treats a general compact Lie group with a boundary condition. A product Sato–Tate distribution requires independence of the factors.

## How to check the work

Use Python 3.10 or later with the standard library and run the following from this directory. Run with assertions enabled.

```sh
python3 checks/kummer.py
python3 -B checks/legendre.py
python3 checks/tau_pairs.py
python3 checks/identities.py
python3 checks/lean_sources.py /path/to/gln
python3 checks/rebuild.py
```

- `kummer.py` encloses the two rank estimates using integer arithmetic and verifies the small-prime inputs by direct point counting. The same script appears in the Nagao appendix.
- `legendre.py` uses the logarithm routines in `kummer.py`. It computes the double character sums, verifies all 168 intervals using exact arithmetic, and compares the result with the rational CM list and the three small-prime tables.
- `tau_pairs.py` computes Ramanujan's coefficients by two independent formulas. For $X=10000$, $H=512$, the first prime in $(X/2,2X/3]$ and normalized traces above $0.49$ and below $-0.49$ respectively, there are 1,319 ordered pairs and 248 distinct even sums. This is a finite illustration.
- `identities.py` checks the two-moment polynomial, the triangular convolution identity, the Selberg sieve inversion and the finite covering of omitted angle and circle indices.
- `lean_sources.py` needs a local Git clone containing the pinned revision. It reads two files with `git show`, checks their hashes and checks declaration names and text in the linked ranges. It builds nothing. See [the source guide](SOURCES.md) for the division of assumptions.
- `rebuild.py` uses pdfLaTeX and Poppler. It makes a fresh directory for each paper, compiles with shell escape disabled and checks references, typesetting warnings, embedded fonts, page text and external links. It also checks the original note's hashes and the Nagao appendix. Use `python3 checks/rebuild.py --out /path/to/empty-directory` to save a fresh build when local font or TeX versions differ. The default leaves all manuscripts and PDFs untouched.

These checks do not test the zero hypotheses or establish originality. The relation between the formal declarations and the conventional assumptions, as well as the new proofs, remains subject to mathematical review.

