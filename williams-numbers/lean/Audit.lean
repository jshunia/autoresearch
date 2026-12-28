import WilliamsRows
import WilliamsReserve
import WilliamsLocal
import WilliamsLength
import WilliamsMoments
import WilliamsPrefixes
import WilliamsConditioning
import WilliamsResults
import WilliamsFrobenius
import AstraWilliams
import AstraWilliamsCorrection
import AstraWilliamsSieve
import AstraWilliamsFourier
import AstraWilliamsSwitch
import AstraNeighborCoupling
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let decls := [
    ``AstraShunia.williams_quotient,
    ``AstraShunia.free_products_grow,
    ``AstraShunia.retain_identity_coset,
    ``AstraShunia.sieve_mass_nonneg,
    ``AstraShunia.sieve_expect_prod,
    ``AstraShunia.sieve_mass_total,
    ``AstraShunia.sieve_orthogonal,
    ``AstraShunia.sieve_second_moment,
    ``AstraShunia.sieve_mean_cost,
    ``AstraShunia.sieve_markov_cut,
    ``AstraShunia.sieve_normalizer_identity,
    ``AstraShunia.sieve_mask_mass,
    ``AstraShunia.sieve_masked_upper,
    ``AstraShunia.sieve_half_flags_miss,
    ``AstraShunia.sieve_few_hits,
    ``AstraShunia.sieve_term_error,
    ``AstraShunia.sieve_square_error,
    ``AstraShunia.sieve_mask_monomial,
    ``AstraShunia.masked_mixture_moment,
    ``AstraShunia.sieve_transfer_upper,
    ``AstraShunia.unit_chord_identity,
    ``AstraShunia.bernoulli_chord,
    ``AstraShunia.chord_product_bound,
    ``AstraShunia.character_of_product,
    ``AstraShunia.subset_fourier_vanishing,
    ``AstraShunia.subset_products_of_chord_energy,
    ``AstraShunia.robust_subset_products,
    ``AstraShunia.character_collision_sum,
    ``AstraShunia.unit_chord_pow,
    ``AstraShunia.character_power_energy,
    ``AstraShunia.chord_energy_to_mean,
    ``AstraShunia.high_order_collision,
    ``AstraShunia.root_chord_lower,
    ``AstraShunia.power_of_character_kernel,
    ``AstraShunia.coverage_of_collision_and_nonpowers,
    ``AstraShunia.disjoint_prime_switch,
    ``AstraShunia.triangular_subset_products,
    ``AstraShunia.switch_product,
    ``AstraShunia.distinct_prime_product_squarefree,
    ``AstraShunia.full_williams_of_split_moduli,
    ``AstraShunia.williams_switch_assembly,
    ``AstraShunia.neighborWeight_defect,
    ``AstraShunia.neighborWeight_preserved,
    ``AstraShunia.neighborWeight_dual,
    ``AstraShunia.condition12_iff_full,
    ``AstraShunia.squarefree_dvd_int,
    ``AstraShunia.strong_enhanced_of_83,
    ``AstraShunia.Residues.factor_root,
    ``AstraShunia.Residues.coprime_factor,
    ``AstraShunia.Residues.product_mod,
    ``AstraShunia.Residues.square,
    ``AstraShunia.Residues.lifted,
    ``AstraShunia.roots_criterion,
    ``AstraShunia.difference_period,
    ``AstraShunia.shift_nonzero,
    ``AstraShunia.quotient_period,
    ``AstraShunia.tau_upper,
    ``AstraShunia.Residues.agrawal,
    ``AstraShunia.Residues.tau_dvd,
    ``AstraShunia.Residues.extra_iff,
    ``AstraShunia.Residues.extra_of_modEq,
    ``AstraShunia.Residues.extra_of_quartic,
    ``AstraShunia.williams_consequences,
    ``AstraShunia.strengthen_count,
    ``AstraShunia.both_goals_of_second,
    ``AstraShunia.fibonacci_mr_of_83,
    ``AstraShunia.fibonacci_mr_count,
    ``AstraShunia.quadratic_conjugation,
    ``AstraShunia.both_frobenius_of_condition,
    ``AstraShunia.khashin_early_of_83,
    ``AstraShunia.frobenius_count,
    ``AstraShunia.growing_of_assembly,
    ``AstraShunia.sieve_conditioning,
    ``AstraShunia.select_modulus,
    ``AstraShunia.coverage_of_large_order_and_nonpowers,
    ``AstraShunia.character_even_moment,
    ``AstraShunia.large_order_moment,
    ``AstraShunia.coverage_of_tuple_collisions,
    ``AstraShunia.prefix_count,
    ``AstraShunia.bad_prefix_bound,
    ``Williams.Local.full_odd,
    ``Williams.Local.Ordinary.no_three,
    ``Williams.Local.Ordinary.mod_twelve,
    ``Williams.Local.Ordinary.even_conditions,
    ``Williams.Local.Ordinary.five_cofactor,
    ``Williams.Local.Ordinary.even_common,
    ``Williams.Reserve.weighted_fiber,
    ``Williams.Reserve.idx_interval,
    ``Williams.Reserve.label_bound,
    ``Williams.Reserve.sum_mass,
    ``Williams.Reserve.large_reserve,
    ``Williams.Reserve.common_multiple,
    ``Williams.Reserve.common_multiple_size,
    ``Williams.Length.pick_ratio,
    ``Williams.Length.pick_in_coset,
    ``Williams.Length.rows,
    ``Williams.Length.assemble,
    ``Williams.Length.multiplicity,
    ``AstraShunia.Growth.val_empty,
    ``AstraShunia.Growth.val_union,
    ``AstraShunia.Growth.dvd_val,
    ``AstraShunia.Growth.coprime_val,
    ``AstraShunia.Growth.unitAt_val,
    ``AstraShunia.Growth.ready_empty,
    ``AstraShunia.Growth.split_retained,
    ``AstraShunia.Growth.split_prod,
    ``AstraShunia.Growth.Ready.insert,
    ``AstraShunia.Growth.ready_singleton
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
