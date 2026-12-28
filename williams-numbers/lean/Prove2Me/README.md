# Prove2Me provenance

The [Prove2Me mission](https://prove2.me/missions/Infinitely_many_Williams_numbers_%28Shunia%2C_2026%29)
is led by **vincentmele**. Both records below were marked **Proved** when checked on
23 December 2026. They use Lean 4.33.1 and
[Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

| Record | What it says | Source in the record |
| --- | --- | --- |
| [ShuniaWilliams.infinitely_many_williams_numbers](https://prove2.me/theorems/9dcc6cbb-6ffe-5c13-8b29-5c2729cd5a16) | Theorem 1.1 with an existential positive exponent and the consequences of (1.2). | [Hexagon v1](https://hexagonmath.org/2612.04961v1). The statement is unchanged in v2. |
| [ShuniaWilliams.bpsw_agrawal_count](https://prove2.me/theorems/a05e5a2b-517e-56d0-a4f9-6f25e27957be) | Version of Theorem 1.5 with a single exponent for all fixed finite sets, the class 83 modulo 240, both congruences, and the platform test. | [Revised manuscript dated 20 December](https://github.com/jshunia/autoresearch/blob/1df2287828ac9360ef471b33c01f85a610123c25/williams-numbers/Williams-Numbers-Baillie-PSW-Agrawal-2026-12-20%202.pdf), corresponding to [Hexagon v2](https://hexagonmath.org/2612.04961v2). |

The v2 source archive has SHA-256 `640e89a02e4c792cd40ba69113acd1e9cea17123d633303572125d977ff32253`.
The archived main.tex has SHA-256 `c95059637c4dce0b2dd2163adb549898f8b23bf861ae2d9845a92d32b9b05415`.

## What is included

[Goals.lean](Goals.lean) adapts the public statements under the
[Apache 2.0 license](LICENSE). The statements are propositions. The code uses
the local condition (1.2) and abstracts the platform predicate
`BailliePSW.Passes` as a parameter B. On the platform this predicate uses the
strong base-2 test and ordinary Lucas test with Method A.
[WilliamsResults.lean](../WilliamsResults.lean) derives both counts, with the
strong and enhanced Lucas conditions, from the second count for **any** B.
It uses the residue hypotheses instead of any property of B. This preserves
the common exponent and leaves the threshold free to depend on the fixed set.

The accepted solution bodies were unavailable without signing in. The
[public export at 919d330](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f)
is dated 19 December, before the records of 21 December. No accepted solution
or external proof dependency was imported, assumed as an axiom or replayed.
The local Lean 4.32.2 audit concerns the code in this package only.

## Retrieving a later public export

From this directory, with Python 3.10 or newer and Git, run

```sh
revision=$(git ls-remote https://github.com/prove2me/formalpedia.git HEAD | cut -f1)
python3 fetch.py "$revision" "../formalpedia-$revision"
```

The script checks the export environment and license, retrieves both first
solution files, follows conventional platform import lines and also requests
a solution for each imported theorem. It preserves the original headers,
manifest and license and writes the revision and file hashes to
`provenance.json`. An absent file stops the export. Existing destinations
are never replaced. The archive is separate from the build.

Before treating the files as a local proof, check the provenance and dependency
graph against the export index. The statement modules in Formalpedia contain
placeholders and the solutions prove separate declarations named `solution`.
A full replay requires linking each solution to its own statement, resolving
all transitive theorem imports, and checking the resulting declarations
and their axioms in the pinned 4.33.1 environment. A download alone supplies
no such certification.
