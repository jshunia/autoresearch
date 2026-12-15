# A proof of the Beal conjecture via inter-universal Teichmüller theory

Joseph M. Shunia · 14 December 2026

[Read the preprint](output/pdf/beal.pdf) · [LaTeX source](beal_conditional_preprint.tex) · [Submission details](output/pdf/submission.md)

The paper deduces Beal's conjecture using Zhou's bounds. The abstract and Section 1 identify the dependence on Mochizuki's inter-universal Teichmüller theory, including the disputed log-volume comparison in Corollary 3.12 of IUT III. Section 2 specifies the mathematical results used.

## Upload packages

- [arXiv source and electronic appendix](output/pdf/beal-arxiv.zip) includes the complete programs, weights and data for the computations in the paper.
- [Hexagon source](output/pdf/beal-hexagon.zip) includes the two short Python checks in the manuscript. Appendix A.1 links to the [complete computational archive](https://github.com/jshunia/autoresearch/blob/bd9fbe821ccf54d1a2221923f735e2b29056b77f/BealConjecture/output/pdf/beal-arxiv.zip).

## Reproducing the computations

Extract the arXiv archive and change into `anc/`. With Python 3.11 or later, NumPy, g++ with C++17 support and 2 GiB of working space, run the following commands. Choose a fresh working directory and keep assertions enabled.

```sh
python3 check.py
sh run.sh ../beal-work
```

The calculations run offline. The file `anc/README.txt` explains how to run each stage separately. For the four final searches alone, run `python3 cubic-seventh-low/terminal.py` from `anc/`. The counts appear in Proposition A.4.

## Earlier materials

The master PDFs, standalone family notes, older archives and `ASSUMPTIONS.md` document earlier versions. Use the preprint above and its electronic appendix for the current statements, prime lists and reference outputs.

| Family | Earlier files |
| --- | --- |
| Cubic–quartic and cubic–quintic | `earlier-cases/beal-frontier-exact-replay.zip` |
| Quartic–quintic | The frontier archive for primes from 37 onward and `earlier-cases/beal-quartic-quintic-exact-replay-v2.zip` for primes 11 through 31 |
| Cubic–seventh | The frontier archive from 43 onward, the two seventh-power archives in `earlier-cases/` for primes 23 through 41, and `cubic-seventh/` for primes 11 through 19 |
