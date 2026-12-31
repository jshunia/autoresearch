import ElementaryRH.Telescope.Consequences
import ElementaryRH.Elementary.PNT
import ElementaryRH.GcdRoute.Halving

noncomputable section
open Real Filter Asymptotics Chebyshev
open scoped Topology

namespace ElementaryRH

theorem prime_number_theorem : PrimeNumberTheorem := Selberg.elementary_pnt

theorem log_central_gcd :
    (fun n : ℕ => log (G n) - (log 4 - 1)*n) =O[atTop]
      (fun n => √(n:ℝ) * (1 + log n)^810) :=
  central_of_bands (prime_bands prime_number_theorem)

theorem psi_estimate :
    (fun x : ℝ => ψ x - x) =O[atTop] (fun x => √x * (1 + log x)^810) :=
  psi_of_gcd log_central_gcd

theorem log_collective_gcd :
    (fun N : ℕ => log (Cprod N (Nat.sqrt N)) - log 2 * Nat.sqrt N * L N) =O[atTop]
      (fun N => (N:ℝ)^2 * (1 + log N)^810) :=
  log_C_estimate prime_number_theorem

theorem prime_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |ψ x-x| ≤ C * scale x :=
  prime_error_of_gcd log_central_gcd

end ElementaryRH
