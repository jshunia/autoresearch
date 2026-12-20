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
    ``AstraShunia.neighborWeight_dual
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
