import ChebyshevExteriorCycles
import ChebyshevOddCeiling
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let decls := [
    -- ChebyshevExteriorCycles.lean (19 declarations)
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
    ``ProofGraph.Hilbert16.ChebyshevExterior.concrete_exact_degrees,
    -- ChebyshevOddCeiling.lean (24 declarations)
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.odd_sin_sum_telescoping,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.even_sin_sum_telescoping,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.S_odd_closed_form,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.S_even_closed_form,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.odd_even_sq_identities,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.outer_ratio_le_one_third,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.vert_compound_c_cancellation,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.subblock_cancellation,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.qVal_bounds,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.universal_gamma_window,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.graphic_affine_at_most_one_root,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.edge_halfcell_trig_identity,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.chebU_strictAntiOn_first_arc,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.saddle_log_diff_deriv_neg,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.infinity_equator_repelling,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.card_evenSumGrid,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.exact_block_width_ceiling,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.strict_majority_exact_degrees,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.concrete_odd_ceiling_values,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.tung_triangle_obstruction,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.cubic_intersecting_lines_impossibility,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.cubic_parallel_lines_no_three_alternating,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.quadratic_no_four_alternating,
    ``ProofGraph.Hilbert16.ChebyshevOddCeiling.hyperbola_no_six_alternating
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
