# Beal's conjecture: conditional computer-assisted proof
December 14, 2026, corrected companion version. Research draft and arithmetic replay.

Start with **beal-conditional-master.pdf** (LaTeX source included).
The theorem assumes the reduction and explicit IUT-based height and valuation
inequalities in Zhou I and II, the cited low-exponent classifications
(including the (2,5,7) classification's stated dependency), and the specified
modularity, local representation, and lifting results. This is not a proof
from effective abc alone and is not an independent check of those inputs.

## Which file proves which case?

- **(3,4,p), (3,5,p):** `earlier-cases/beal-frontier-exact-replay.zip`.
  The archive contains the proof and arithmetic replay for these two entire
  families, and the upper tails of (3,7,p) and (4,5,p). Its frontier table
  records an earlier status, now superseded by this table.
- **(4,5,p), p>=11:** that same archive for p>=37; then
  `earlier-cases/beal-quartic-quintic-exact-replay-v2.zip` for 11 through 31.
- **(3,7,p), p>=23:** the frontier archive for p>=43, the seventh 29–41
  archive for those four primes, and the seventh 23 archive for 23.
- **(3,7,p), p=11,13,17,19:** `cubic-seventh/cubic-seventh-full-proof.md`
  and both stages of `cubic-seventh/README.md`. This is the final corrected
  replay. In particular the q=p entry at p=13 is skipped, not tested.
- As in the master note, the reduction and cited low-exponent
  classifications handle composite exponents and the residual signatures
  involving only 3, 4, 5 and 7.

The code reproduces exact arithmetic exclusions under the bounds and
structural theorems in the proof. A successful run does not validate those
imported inputs. Do not disable assertions.
 
See ASSUMPTIONS.md for the dependency table and quartic-quintic-modularity-supplement.md for the replacement of weak Serre modularity. The cubic–seventh proof now states the correct local multiplication rule and the correctly typeset cube check. Neither correction changes the exact arithmetic replay.
