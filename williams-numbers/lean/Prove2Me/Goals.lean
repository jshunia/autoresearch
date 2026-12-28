/-
Adapted from the public Lean statements by vincentmele on Prove2Me,
21 December 2026, licensed under Apache-2.0 (see LICENSE in this directory).
https://prove2.me/theorems/9dcc6cbb-6ffe-5c13-8b29-5c2729cd5a16
https://prove2.me/theorems/a05e5a2b-517e-56d0-a4f9-6f25e27957be

Changes: local predicates for (1.1) and (1.2), declarations of propositions
instead of proof templates, and a parameter for the platform test predicate.
No proof is imported or postulated. The accepted submissions use Lean 4.33.1.
-/
import WilliamsTests

namespace AstraShunia.Prove2Me
open Polynomial Classical

def WilliamsNumber (n : ℕ) : Prop :=
  Odd n ∧ Squarefree n ∧ 1 < n ∧ ¬n.Prime ∧
    ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 ∧ p + 1 ∣ n + 1

def Goal1 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter Condition12).card : ℝ)) ∧
  ∀ n : ℕ, Condition12 n → n % 24 = 11 ∧ WilliamsNumber n ∧ Odd n.primeFactors.card

/-- Instantiate B with BailliePSW.Passes for the second goal on Prove2Me.
The proof of the local strengthening does not use any property of B. -/
def Goal2 (B : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ r % 4 = 1) →
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ => Condition12 n ∧
        (∀ p ∈ n.primeFactors, p % 240 = 83) ∧ B n ∧
        ∀ r ∈ insert 5 R, ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) ∧
          (n ^ 2 + 1) % r = 0)).card : ℝ)

end AstraShunia.Prove2Me
