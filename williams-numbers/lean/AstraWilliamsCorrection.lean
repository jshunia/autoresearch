import Mathlib

namespace AstraShunia

open Finset

/-- If no nonempty subset has product one, every extra label adds at least one
new subset product. Labels may have equal images in the group. -/
theorem free_products_grow {ι G : Type*} [CommGroup G] [DecidableEq G]
    (f : ι → G) (s : Finset ι)
    (hf : ∀ u ⊆ s, ∏ i ∈ u, f i = 1 → u = ∅) :
    s.card + 1 ≤ (s.powerset.image fun u => ∏ i ∈ u, f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let P := s.powerset.image fun u => ∏ i ∈ u, f i
    let Q := P.image (fun z => f a * z)
    have hp : s.card + 1 ≤ P.card :=
      ih (fun u hu => hf u (hu.trans (subset_insert a s)))
    have aux : ∀ z ∈ Q, ∃ u ⊆ insert a s, a ∈ u ∧ ∏ i ∈ u, f i = z := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      have hvs := mem_powerset.mp hv
      refine ⟨insert a v, insert_subset_insert a hvs, mem_insert_self _ _, ?_⟩
      exact prod_insert (fun h => ha (hvs h))
    have hq : (1 : G) ∉ Q := by
      intro h
      obtain ⟨u, hu, hau, e⟩ := aux _ h
      rw [hf u hu e] at hau
      simp at hau
    have hsub : insert (1 : G) Q ⊆
        (insert a s).powerset.image (fun u => ∏ i ∈ u, f i) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), prod_empty⟩
      obtain ⟨u, hu, _, e⟩ := aux z h
      exact mem_image.mpr ⟨u, mem_powerset.mpr hu, e⟩
    have hc : Q.card = P.card := card_image_of_injective P (mul_right_injective (f a))
    apply le_trans _ (card_le_card hsub)
    rw [card_insert_of_notMem ha, card_insert_of_notMem hq, hc]
    omega

/-- In the quotient by the correction subgroup we can discard fewer labels
than the index and keep a product in the identity coset. -/
theorem retain_identity_coset {ι G : Type*} [CommGroup G] [Fintype G]
    (f : ι → G) (s : Finset ι) :
    ∃ t ⊆ s, (∏ i ∈ t, f i) = 1 ∧ s.card < t.card + Fintype.card G := by
  classical
  let B := s.powerset.filter (fun u => (∏ i ∈ u, f i) = 1)
  have hn : B.Nonempty := ⟨∅, by simp [B]⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image B Finset.card hn
  obtain ⟨hts, hprod⟩ := mem_filter.mp ht
  have hts' := mem_powerset.mp hts
  refine ⟨t, hts', hprod, ?_⟩
  have hfree : ∀ u ⊆ s \ t, (∏ i ∈ u, f i) = 1 → u = ∅ := by
    intro u hu he
    have hdis : Disjoint t u := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hu hi')).2 hi
    have hmem : t ∪ u ∈ B := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hts' (hu.trans sdiff_subset)), ?_⟩
      rw [prod_union hdis, hprod, he, mul_one]
    have h := hmax _ hmem
    rw [card_union_of_disjoint hdis] at h
    exact card_eq_zero.mp (by omega)
  have h := (free_products_grow f _ hfree).trans (card_le_univ _)
  rw [card_sdiff_of_subset hts'] at h
  omega

end AstraShunia
