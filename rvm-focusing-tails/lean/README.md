# Lean proofs for finite-energy momentum tails

These modules formalize parts of *Finite-energy momentum tails obstructing classical Vlasov–Maxwell continuation* using both OpenAI’s normalization and the original Gaussian-unit ProofAtlas equations. [Manuscript (PDF)](../focusing-tails.pdf)

| Result | What Lean proves |
| --- | --- |
| [Time-one focusing obstruction](RVMFocusingObstruction.lean) | Given the paper’s initial packet lower bounds, any proposed classical evolution through time one has a nonintegrable momentum slice at the origin. The theorem uses the shell radii and widths of §5 and allows nonsymmetric fields. |
| [Charge bound on a backward light cone](RVMConeDensity.lean) | An initial radial envelope with finite momentum integral bounds the charge at the cone tip if the electric field on each cone slice has a time-integrable majorant, as in §6. |
| [Compact approximations](RVMCompactApproximations.lean) | OpenAI’s global theorem supplies a smooth solution for each admissible compact datum. A common initial envelope and a common electric majorant give a uniform tip-density bound for the family. |

The new modules construct smooth nonnegative particle data and compatible finite-energy fields and prove that this explicit datum has no global finite-energy classical solution in the frozen ProofAtlas equations. The compact truncations have smooth global solutions. Under a common short-time force bound their high-momentum tails are uniformly small, and pointwise convergence of their particle profiles gives convergence of charge and current. [Explicit datum and global obstruction](RVMFocusingDatum.lean) · [Momentum tails](RVMLocalMomentTails.lean) · [Moment convergence](RVMTruncationLimit.lean)

The missing step for the local-to-global refutation is short-time classical existence for the infinite datum in §4. The particle derivative and Sobolev estimates in §3 and the localization argument in §7 also remain written proofs. All eight new proof modules compiled against the pinned dependencies. A fresh replay of the expanded package was paused.

## Build

From this directory, with Git and Elan installed, run

```sh
./fetch-openai.sh
lake exe cache get Mathlib
lake build
```

The fetch script checks out the Vlasov–Maxwell subtree of OpenAI’s repository under `.lake/`. Lake builds those sources and the manuscript modules with Lean 4.34.1. The OpenAI and mathlib revisions are pinned. [OpenAI theorem and scope](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/362.md) · [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)

To inspect the assumptions of the three results after building, run

```sh
lake env lean --stdin <<'LEAN'
import RVMFocusingObstruction
import RVMCompactApproximations

#print axioms ProofGraph.RVMTails.manuscript_plateaus_force_nonintegrable
#print axioms ProofGraph.RVMTails.cone_charge_bound
#print axioms ProofGraph.RVMTails.compact_approximations_cone_bound
LEAN
```
