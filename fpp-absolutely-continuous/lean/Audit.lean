import PlanarFPP
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``PlanarFPP.strictConvex_limitShape, ``PlanarFPP.strictConvex_limitShape_of_iid,
      ``PlanarFPP.no_flat_boundary_segment, ``PlanarFPP.map_tiltTransport,
      ``PlanarFPP.tiltedLaw_Iic, ``PlanarFPP.klDiv_tiltedLaw_le,
      ``PlanarFPP.uniform_tilt_displacement] do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
