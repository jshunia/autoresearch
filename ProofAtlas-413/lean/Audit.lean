import DynamicalSpecialMultiplier
import DynamicalSpecialPowerFixed
import DynamicalSpecialPeriodicFiber
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let decls := [
    ``ProofGraph.DynamicalSpecial.multiplier_of_semiconjugate_germs,
    ``ProofGraph.DynamicalSpecial.multiplier_at_nonzero_fixed_point_of_power,
    ``ProofGraph.DynamicalSpecial.nonzero_periodic_preimage_of_zero
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
