import ChebyshevExteriorCycles
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let decls := [
    ``ProofGraph.Hilbert16.ChebyshevExterior.telescoping_sin_sq,
    ``ProofGraph.Hilbert16.ChebyshevExterior.center_R_vanishes,
    ``ProofGraph.Hilbert16.ChebyshevExterior.even_even_saddle_R,
    ``ProofGraph.Hilbert16.ChebyshevExterior.odd_odd_saddle_R,
    ``ProofGraph.Hilbert16.ChebyshevExterior.corner_weight_balance,
    ``ProofGraph.Hilbert16.ChebyshevExterior.psi_integrand_trig_identity,
    ``ProofGraph.Hilbert16.ChebyshevExterior.psi_integrand_strict_pos,
    ``ProofGraph.Hilbert16.ChebyshevExterior.psi_integrand_strict_pos_degree,
    ``ProofGraph.Hilbert16.ChebyshevExterior.psi_center_slope_eq,
    ``ProofGraph.Hilbert16.ChebyshevExterior.saddle_corner_nonneg_and_sum,
    ``ProofGraph.Hilbert16.ChebyshevExterior.log_strip_bound,
    ``ProofGraph.Hilbert16.ChebyshevExterior.equator_roots_simple_nodes,
    ``ProofGraph.Hilbert16.ChebyshevExterior.card_centerGrid,
    ``ProofGraph.Hilbert16.ChebyshevExterior.two_degree_window_bound,
    ``ProofGraph.Hilbert16.ChebyshevExterior.exact_least_degree_block,
    ``ProofGraph.Hilbert16.ChebyshevExterior.exact_block_width,
    ``ProofGraph.Hilbert16.ChebyshevExterior.density_half_cumulative,
    ``ProofGraph.Hilbert16.ChebyshevExterior.surpasses_harnack,
    ``ProofGraph.Hilbert16.ChebyshevExterior.concrete_exact_degrees
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
