# Computational checks for *Infinitely many Williams numbers*

These Python scripts reproduce the numerical calculations in the manuscript dated 23 December 2026.
The proof of Theorem 1.1 in Sections 2–6 is independent of these calculations.

Run the following commands from this directory using Python 3.10 or later with assertions enabled.
All four use only the standard library.

```sh
python3 williams_examples.py
python3 neighbor_moments.py
python3 neighbor_coupling.py
python3 williams_sieve.py 131072
```

- **Sections 6 and 9.** [williams_examples.py](williams_examples.py) verifies Table 1,
  the two constant terms in Section 9, and every positive index through the first return at
  $\tau_{83,5}=689$. It also checks both polynomial residues at the index $83$.
- **Section 12.** [neighbor_moments.py](neighbor_moments.py) integrates the piecewise polynomials
  by exact rational quadrature. The rounded lower bound under the moment hypothesis is
  $51200980/220857278229>1/5000$.
- **Appendix C.** [neighbor_coupling.py](neighbor_coupling.py) checks the two polynomial
  inequalities by subdividing the Bernstein coefficients. The certified margins are at least
  $393/10^8$ at level $0.53353$ and $526/10^8$ at level $0.53355$.
- **Appendix D.** [williams_sieve.py](williams_sieve.py) generates 86 eligible primes for
  $x=131072$ and cutoff $361$. The exhaustive search visits the compatible subsets of size
  at least two. Its running time grows exponentially in the size of the pool.

| Number of factors | Compatible sets | Passed at smallest prime | Passed at all primes |
| --- | ---: | ---: | ---: |
| Odd | 63,330,902 | 0 | 0 |
| Even | 63,330,987 | 1 | 0 |

The odd case tests for a Williams number in the pool. The even case tests a necessary condition
for completion by one auxiliary prime in the specified residue class. Both statements concern
this one finite interval.
