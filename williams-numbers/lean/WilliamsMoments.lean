import AstraWilliamsFourier

/-!
# Higher collision moments for short lists in Lemma 8.1

Use ordered tuples, so repetitions count with precisely their multiplicity.
The factor 2^(2b) in the threshold depends only on the fixed moment b.
The estimates on the number of exceptional primes are separate inputs.
-/
namespace AstraShunia
open Finset Additive
noncomputable section
variable {G ι : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

def tupleCollisions (s : Finset ι) (f : ι → G) (b : ℕ) : ℝ :=
  let T := Fintype.piFinset (fun _ : Fin b => s)
  ∑ u ∈ T, ∑ v ∈ T, if (∏ i, f (u i)) = ∏ i, f (v i) then (1:ℝ) else 0

theorem character_even_moment (s : Finset ι) (f : ι → G) (b : ℕ) :
    (∑ ψ : AddChar (Additive G) ℂ, ‖∑ i ∈ s, ψ (ofMul (f i))‖ ^ (2*b)) =
      (Fintype.card G : ℝ) * tupleCollisions s f b := by
  let T := Fintype.piFinset (fun _ : Fin b => s)
  let F := fun u : Fin b → ι => ∏ i, f (u i)
  change _ = (Fintype.card G : ℝ) *
    (∑ u ∈ T, ∑ v ∈ T, if F u = F v then (1:ℝ) else 0)
  rw [← character_collision_sum]
  apply sum_congr rfl
  intro ψ _
  have he : ∑ u ∈ T, ψ (ofMul (F u)) = (∑ i ∈ s, ψ (ofMul (f i)))^b := by
    unfold F T
    simp_rw [character_of_product]
    rw [← prod_univ_sum (fun _ : Fin b => s) (fun _ i => ψ (ofMul (f i)))]
    simp
  rw [he, norm_pow, ← pow_mul, mul_comm b]

theorem large_order_moment (s : Finset ι) (f : ι → G)
    (ψ : AddChar (Additive G) ℂ) (J b : ℕ) (hord : J ≤ orderOf ψ)
    (hen : (J : ℝ)^2 * (∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2) ≤ s.card) :
    (J : ℝ) * ((s.card : ℝ) / 2) ^ (2*b) ≤
      (Fintype.card G : ℝ) * tupleCollisions s f b := by
  classical
  let F := fun χ : AddChar (Additive G) ℂ => ‖∑ i ∈ s, χ (ofMul (f i))‖ ^ (2*b)
  have hinj : Set.InjOn (fun k => ψ ^ k) ↑(range J) :=
    pow_injOn_Iio_orderOf.mono fun _ hk => lt_of_lt_of_le (mem_range.mp hk) hord
  rw [← character_even_moment]
  apply le_trans _ (sum_le_univ_sum_of_nonneg
    (s := (range J).image (fun k => ψ ^ k)) (f := F) fun χ => by unfold F; positivity)
  rw [sum_image hinj]
  suffices (∑ _k ∈ range J, ((s.card : ℝ) / 2) ^ (2*b)) ≤ ∑ k ∈ range J, F (ψ ^ k) by
    simpa using this
  apply sum_le_sum
  intro k hk
  have he : (∑ i ∈ s, ‖1 - (ψ ^ k) (ofMul (f i))‖ ^ 2) ≤ s.card := by
    apply le_trans (character_power_energy s f ψ k)
    apply le_trans _ hen
    gcongr
    exact (mem_range.mp hk).le
  apply pow_le_pow_left₀ (by positivity)
  linarith [chord_energy_to_mean s f (ψ ^ k)]

/-- Coverage after deletion, given the two numerical tests at a single prime. -/
theorem coverage_of_tuple_collisions [IsCyclic G]
    (s : Finset ι) (f : ι → G) (J b deletions : ℕ) (E : ℝ)
    (hE : 8 * Real.log (Fintype.card G) + 4 * deletions ≤ E)
    (hsize : (J : ℝ)^2 * E ≤ s.card)
    (hc : (Fintype.card G : ℝ) * tupleCollisions s f b <
      J * ((s.card : ℝ) / 2) ^ (2*b))
    (hpower : ∀ d : ℕ, d.Prime → d ≤ J → d ∣ Fintype.card G →
      ∃ u ⊆ s, (J : ℝ) ^ 2 * E < u.card ∧ ∀ i ∈ u, ¬∃ y : G, y ^ d = f i)
    (t : Finset ι) (ht : t ⊆ s) (hb : s.card ≤ t.card + deletions) (g : G) :
    ∃ u ⊆ t, ∏ i ∈ u, f i = g :=
  coverage_of_large_order_and_nonpowers s f J deletions E hE hsize
    (fun ψ hj he => (not_le.mpr hc) (large_order_moment s f ψ J b hj he))
    hpower t ht hb g

end
end AstraShunia
