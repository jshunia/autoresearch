# The anonymous proof of the Grand Riemann hypothesis

**Joseph M. Shunia · December 29, 2026**

[Read the paper](output/pdf/grand-riemann-hypothesis.pdf) · [Browse the Lean dictionary](companion/index.md) · [View the submission fields](arxiv-fields.txt)

The paper reconstructs the zero assertion for the completed standard $L$-function of a unitary cuspidal representation of $\mathrm{GL}_r$ over a number field. The mathematical source is the anonymous [constantterm/gln development at revision 9924a353b78b](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). The line links throughout the paper use this exact revision.

## Reading the argument

* Sections 1 and 2 give the normalization, the comparison with earlier proofs and the reduction to partial Euler products. The proof works over the given field. Pairs, lifts and Sato–Tate are outside its scope.
* Sections 3 and 4 give the rank-one argument. The leading constant of the one-sided prime estimate cancels the pole of a Laplace transform. The remaining issue of real zeros is handled by taking residues over cyclic fixed fields.
* Sections 5 through 8 construct the two classes and compute their pairings. The determinant calculation in Section 6 and the finite difference in Section 8 explain how the line of symmetry enters for a zero of any multiplicity.
* Section 9 uses the quantitative sign inequality. The twelve-step argument follows the source. The five-step alternative at the end of the section is a separate calculation in the paper.
* Section 10 finishes the proof and derives a smoothed prime estimate. Section 11 identifies the formal targets and records the scope of the source audit.

The nine results marked *Input* are taken from the formal development. Additional local results used in the proofs are cited where they enter. The paper does not give independent proofs of the underlying arithmetic models, unramified Ramanujan theorem or intersection theory. The source checks below inspect text, import paths and file hashes. The shorter polarization argument and the smoothed prime corollary have no accompanying Lean formalization here.

## Which results enter the proof?

The shortest route from a formal result to the completed standard $L$-function uses [the partial-product assertions](companion/index.md#statement-and-reduction) RankOne and RiemannHypothesis together with Proposition 2.1 and the classical functional equation. To follow the actual zero exclusion in more detail, use the following table.

Paper | Result used from the source | Where it enters
---|---|---
[Input 2.2](companion/index.md#ramanujan-input) | Unramified Ramanujan bound | Absolute convergence, auxiliary local factors and the removal of prime powers
[Input 3.2](companion/index.md#the-graph-estimate) | Limit curves and periodic places | Lemma 3.3 and the one-sided prime estimate of Proposition 3.1
[Input 5.3](companion/index.md#common-zeros-and-leading-tests) | Vanishing for the two faces | Both fibre annihilations in Proposition 7.3
[Input 6.1](companion/index.md#intersection-theory-and-the-sign-inequality) | Intersection numbers and chains | The determinant exponent, square-zero fibre and existence of an exceptional place
[Input 6.4](companion/index.md#intersection-theory-and-the-sign-inequality) | Real sign estimate in the completed ring | The complex sign bound in Proposition 6.5
[Input 7.2](companion/index.md#classes-and-reflected-labels) | Theta series with divisor coefficients | The label of a zero and the fixed-layer computations
[Input 7.4](companion/index.md#classes-and-reflected-labels) | Reflection on lattice charts | The exponent in the second row of (7.12)
[Input 8.1](companion/index.md#pairings) | Local degrees, transport and positivity | The vanishing and nonvanishing pairings in Proposition 8.3
[Input 9.1](companion/index.md#polarization-and-conclusion) | Local divisor estimates | The uniform cost bound and orthogonality in Proposition 9.4

For rank one, Proposition 3.1 is also a natural starting point. The remaining analytic work is in [the Landau and cyclic residue arguments](companion/index.md#hecke-zeros). In higher rank compare Propositions 8.3 and 9.4. They give incompatible conclusions for the same two classes.

## Build the paper

The build uses Python 3.9 or newer, pdfLaTeX, BibTeX and the Poppler tools pdfinfo, pdffonts and pdftotext. It runs without Lean, a gln checkout or a network connection.

~~~sh
python3 build.py
~~~

The build compiles from the bibliography, makes the arXiv source archive, extracts it into a fresh directory and recompiles with only the supplied files. It checks TeX warnings, font embedding, extracted text and link targets. It also refreshes the metadata, PDF, compiled bibliography and companion archive.

File | Contents
---|---
[main.tex](main.tex) | Editable manuscript
[links.tex](links.tex) | Generated source links included by the manuscript
[references.bib](references.bib) and [main.bbl](main.bbl) | Bibliography source and compiled bibliography
[arxiv-fields.txt](arxiv-fields.txt) | Suggested title, author, abstract, comments and classifications
output/grand-rh-arxiv.tar.gz | Submission archive containing main.tex, links.tex and main.bbl at its root
output/grand-rh-companion.zip | Standalone copy of the paper, sources and audit scripts

## Reproduce the source audit

Use a checkout or unpacked source tree at the revision linked above. Set the path below to its root. With this directory inside the original checkout, the checkout path can be omitted.

~~~sh
GLN=/path/to/gln
python3 companion/audit.py "$GLN" --pdf output/pdf/grand-riemann-hypothesis.pdf
python3 companion/imports.py "$GLN" | diff -u companion/imports.txt -
python3 companion/weights.py
~~~

The [dictionary](companion/index.md) groups 272 targets in 158 Lean files by proof step. The audit resolves each name in [targets.txt](companion/targets.txt) to a unique declaration line, checks [the file digests](companion/source.sha256) and compares all 164 distinct source links in the PDF with the selected targets. It also compares the challenge and configuration hashes with the values from [Andrew V. Sutherland’s verification report](https://math.mit.edu/~drew/gln/). The placeholder at the challenge target and the proof in Results/Main.lean are indexed separately.

After editing the target list or changing which links occur in the paper, regenerate the index with the following commands. Regeneration requires Git, the pinned revision and unchanged indexed Lean files.

~~~sh
python3 companion/audit.py "$GLN" --write
python3 build.py
~~~

## What the import counts measure

The [import report](companion/imports.txt) counts distinct local source files, including each root, by following the import commands used in this revision. It excludes external libraries. Counts for different roots overlap. The three direct imports of GaussianModel.AllRanks.Main are broken down into disjoint sets in the report. The rank-one and Ramanujan trees are contained in its 8,118 files. Results.Main reaches 128,001 files. This gives an upper bound for the sources involved in the route through AllRanks.Main. Computing the dependency set of an individual proof term would require elaborated data.

To obtain a sorted SHA-256 manifest for all 8,118 files, run

~~~sh
python3 companion/imports.py "$GLN" --manifest all_ranks > /tmp/grand-rh-sources.sha256
sha256sum /tmp/grand-rh-sources.sha256
~~~

The resulting digest can be compared with the corresponding entry at the end of the import report. The other available roots are listed by the script's --help option.

The script [weights.py](companion/weights.py) checks the exponent identities for both choices in Section 9. It assumes the degree and approximation estimates stated there.
