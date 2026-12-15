# Submission details

## Files to upload

| Destination | Source archive | What readers receive |
| --- | --- | --- |
| [arXiv](https://info.arxiv.org/help/ancillary_files.html) | `beal-arxiv.zip` | A single pdfLaTeX source and the electronic appendix under `anc/`. The programs, weights, input data, reference outputs, license and checksums are included. |
| [Hexagon](https://hexagonmath.org/about) | `beal-hexagon.zip` | A single pdfLaTeX source with both Python listings in the paper. Appendix A.1 links to the complete electronic appendix on GitHub. |

Each archive has `beal.tex` at its root. Choose pdfLaTeX if prompted. Use the PDF for review. Both packages use the same 61-page manuscript. Appendix A.1 on page 53 links to the [GitHub archive](https://github.com/jshunia/autoresearch/blob/bd9fbe821ccf54d1a2221923f735e2b29056b77f/BealConjecture/output/pdf/beal-arxiv.zip) at commit `bd9fbe821ccf`. The computational files in its `anc/` directory match those in the arXiv package. The archive on GitHub also contains an earlier version of the manuscript. For the Hexagon revision, upload the local `beal-hexagon.zip` listed above.

## Copy-ready fields

**Title for Hexagon**

A proof of the Beal conjecture via inter-universal Teichmüller theory

**Title for arXiv (TeX)**

`A proof of the Beal conjecture via inter-universal Teichm\"uller theory`

**Author**

Joseph M. Shunia

**Affiliation**

Independent researcher, Ann Arbor, Michigan, United States

**Email**

[jshunia@gmail.com](mailto:jshunia@gmail.com)

**Category**

math.NT — Number Theory

**2020 Mathematics Subject Classification**

11D41 (primary), 11F41, 11F80, 11Y50 (secondary)

**Keywords**

Beal's conjecture, generalized Fermat equations, Frey curves, Hilbert modular forms, explicit height bounds

**Abstract**

We deduce Beal's conjecture from Zhou's explicit reduction and height inequalities for generalized Fermat equations. The reduction leaves four families of signatures, $(3,4,p)$, $(3,5,p)$, $(3,7,p)$ and $(4,5,p)$. We combine local trace comparisons with bounds on the odd part of the $p$th-power base. For three of the families we compute Hecke operators over the maximal real subfields of the fifth and seventh cyclotomic fields. In the quartic–quintic case we exclude a rational $5$-isogeny on a comparison elliptic curve to establish modularity. In the cubic–seventh case we use two quaternion algebras to cover the possible local types. Once one base is fixed, rational combinations of the height inequalities bound a second base. The remaining searches use exact integer arithmetic.

Zhou's estimates rely on Mochizuki's inter-universal Teichmüller theory (IUT), including the disputed log-volume comparison in Corollary 3.12 of IUT III. We take no position on the validity of this comparison. Our concern here is with the Diophantine consequences of Zhou's estimates.

<details>
<summary>Copy the MathJax source for arXiv or Hexagon</summary>

**Abstract for arXiv**

```text
We deduce Beal's conjecture from Zhou's explicit reduction and height inequalities for generalized Fermat equations. The reduction leaves four families of signatures, $(3,4,p)$, $(3,5,p)$, $(3,7,p)$ and $(4,5,p)$. We combine local trace comparisons with bounds on the odd part of the $p$th-power base. For three of the families we compute Hecke operators over the maximal real subfields of the fifth and seventh cyclotomic fields. In the quartic-quintic case we exclude a rational $5$-isogeny on a comparison elliptic curve to establish modularity. In the cubic-seventh case we use two quaternion algebras to cover the possible local types. Once one base is fixed, rational combinations of the height inequalities bound a second base. The remaining searches use exact integer arithmetic.

Zhou's estimates rely on Mochizuki's inter-universal Teichm\"uller theory (IUT), including the disputed log-volume comparison in Corollary 3.12 of IUT III. We take no position on the validity of this comparison. Our concern here is with the Diophantine consequences of Zhou's estimates.
```

**Abstract for Hexagon**

```text
We deduce Beal's conjecture from Zhou's explicit reduction and height inequalities for generalized Fermat equations. The reduction leaves four families of signatures, $(3,4,p)$, $(3,5,p)$, $(3,7,p)$ and $(4,5,p)$. We combine local trace comparisons with bounds on the odd part of the $p$th-power base. For three of the families we compute Hecke operators over the maximal real subfields of the fifth and seventh cyclotomic fields. In the quartic-quintic case we exclude a rational $5$-isogeny on a comparison elliptic curve to establish modularity. In the cubic-seventh case we use two quaternion algebras to cover the possible local types. Once one base is fixed, rational combinations of the height inequalities bound a second base. The remaining searches use exact integer arithmetic.

Zhou's estimates rely on Mochizuki's inter-universal Teichmüller theory (IUT), including the disputed log-volume comparison in Corollary 3.12 of IUT III. We take no position on the validity of this comparison. Our concern here is with the Diophantine consequences of Zhou's estimates.
```

</details>

**arXiv comments**

61 pages. Appendix A describes the exact computations. Code and data are included as ancillary files. The proof uses Zhou's IUT estimates, including the disputed comparison in Corollary 3.12 of IUT III.

**Hexagon comments**

This revision adds a link in Appendix A.1 to the complete source archive on GitHub, including the programs, input data and reference outputs needed to reproduce the computations. The mathematical content is unchanged.

**AI provenance for author review**

OpenAI Codex assisted with mathematical review, checking sources, writing and running verification code, editing the manuscript and preparing the LaTeX sources.

## Author review before deposit

- Theorem 1.1 states the deduction from the results of Section 2. The abstract and introduction identify the disputed step in IUT III and take no position on it. The computations establish the finite exclusions using the cited results. They do not settle the dispute.
- Review the change in Section 7.6, Case 3, on pages 27–28. The factorization now uses the parity of the valuation of B at 5. It no longer requires an upper bound on that valuation.
- Confirm the author details, date, distribution license and AI provenance, including any other tools used in earlier work. Hexagon uses ORCID and asks about AI use and human understanding. Its [submission terms](https://hexagonmath.org/about) require a reasonable belief in the correctness of the submitted work. The mathematical claim here is the implication in Theorem 1.1.

## Local checks

Both archives compiled after extraction with three passes of pdfLaTeX and shell escape disabled. All eight arithmetic stages passed. The final two stages were run separately from the same clean extraction. The independent Python check reproduced the four counts in Proposition A.4. The PDF contains 35 bibliography entries and 69 bookmarks.

To repeat the checks, extract the arXiv archive and run the following commands from `anc/` with a fresh working directory. See `README.txt` there for prerequisites and individual stage names.

```sh
python3 check.py
sh run.sh ../beal-work
python3 cubic-seventh-low/terminal.py
```
