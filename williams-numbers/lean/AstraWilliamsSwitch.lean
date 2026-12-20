import Mathlib

/-!
# Switching between disjoint prime products

This module proves the deterministic final construction. The analytic inputs
supply the labels, the initial congruence and the separate coverage hypotheses.
-/

namespace AstraShunia

open Finset

/-- A block of invertible primes gives two disjoint products with the same
residue but different integer values. Empty products are allowed. -/
theorem disjoint_prime_switch (M : ℕ) [NeZero M] (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ p.Coprime M)
    (hc : M < 2 ^ s.card) :
    ∃ U ⊆ s, ∃ V ⊆ s, Disjoint U V ∧
      (∏ p ∈ U, p) ≠ (∏ p ∈ V, p) ∧
      (∏ p ∈ U, p) ≡ (∏ p ∈ V, p) [MOD M] := by
  have hk : (univ : Finset (ZMod M)).card < s.powerset.card := by
    rw [card_univ, ZMod.card, card_powerset]
    exact hc
  obtain ⟨a, ha, b, hb, hne, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hk
    (f := fun x => (∏ p ∈ x, (p : ZMod M))) (fun _ _ => mem_univ _)
  replace ha := mem_powerset.mp ha
  replace hb := mem_powerset.mp hb
  have hca : a ∩ b ⊆ a := inter_subset_left
  have hcb : a ∩ b ⊆ b := inter_subset_right
  have hu : IsUnit (∏ p ∈ a ∩ b, (p : ZMod M)) := by
    rw [← Nat.cast_prod, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_prod_left_iff.mpr fun p h' => (hp p (ha (hca h'))).2
  refine ⟨a \ (a ∩ b), sdiff_subset.trans ha, b \ (a ∩ b),
    sdiff_subset.trans hb, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun p h₁ h₂ =>
      (mem_sdiff.mp h₁).2 (mem_inter.mpr ⟨(mem_sdiff.mp h₁).1, (mem_sdiff.mp h₂).1⟩)
  · intro he
    have e : (∏ p ∈ a, p) = ∏ p ∈ b, p := by
      rw [← prod_sdiff hca, ← prod_sdiff hcb, he]
    apply hne
    have hfa := Nat.primeFactors_prod (s := a) (fun p h' => (hp p (ha h')).1)
    have hfb := Nat.primeFactors_prod (s := b) (fun p h' => (hp p (hb h')).1)
    rw [e, hfb] at hfa
    exact hfa.symm
  · apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    rw [Nat.cast_prod, Nat.cast_prod]
    apply hu.mul_right_cancel
    rw [prod_sdiff hca, prod_sdiff hcb]
    exact h

/-- Solve successive product conditions using separate sets of labels. A label
in a later row is required to be neutral on every earlier row. -/
theorem triangular_subset_products {ι : Type*} (H : ℕ → Type*) [∀ j, CommGroup (H j)]
    (s : Finset ι) (stage : ι → ℕ) (w : (j : ℕ) → ι → H j)
    (goal : (j : ℕ) → H j) (n : ℕ)
    (neutral : ∀ j < n, ∀ i ∈ s, j < stage i → w j i = 1)
    (cover : ∀ j < n, ∀ t : H j, ∃ u ⊆ s, (∀ i ∈ u, stage i = j) ∧
      ∏ i ∈ u, w j i = t) :
    ∃ u ⊆ s, (∀ i ∈ u, stage i < n) ∧
      ∀ j < n, ∏ i ∈ u, w j i = goal j := by
  classical
  induction n with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, before, solved⟩ := ih
      (fun j hj => neutral j (Nat.lt_succ_of_lt hj))
      (fun j hj => cover j (Nat.lt_succ_of_lt hj))
    obtain ⟨v, hv, now, hit⟩ := cover n (Nat.lt_succ_self _) ((∏ i ∈ u, w n i)⁻¹ * goal n)
    have hd : Disjoint u v := disjoint_left.mpr fun i hi hi' =>
      (Nat.ne_of_lt (before i hi)) (now i hi')
    refine ⟨u ∪ v, union_subset hu hv, ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with h | h
      · exact Nat.lt_succ_of_lt (before i h)
      · rw [now i h]
        exact Nat.lt_succ_self _
    · intro j hj
      rw [prod_union hd]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · have he : (∏ i ∈ v, w j i) = 1 := by
          apply prod_eq_one
          intro i hi
          exact neutral j hj i (hv hi) (by rw [now i hi]; exact h)
        rw [solved j h, he, mul_one]
      · rw [hit, mul_inv_cancel_left]

/-- The chosen prime set switches the block indexed by i from V i to U i
exactly on labels in u. The fixed set t is never changed. -/
def switch_set {ι : Type*} [DecidableEq ι] (t : Finset ℕ) (s : Finset ι)
    (U V : ι → Finset ℕ) (u : Finset ι) : Finset ℕ :=
  t ∪ s.biUnion (fun i => if i ∈ u then U i else V i)

/-- For any homomorphic evaluation on primes, replacing blocks multiplies
the full evaluation by the product of the corresponding ratios. -/
theorem switch_product {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (t : Finset ℕ) (s : Finset ι) (U V : ι → Finset ℕ)
    (hd : ∀ i ∈ s, Disjoint t (U i ∪ V i))
    (hp : (↑s : Set ι).PairwiseDisjoint (fun i => U i ∪ V i))
    (f : ℕ → R) (w : ι → R)
    (he : ∀ i ∈ s, (∏ p ∈ U i, f p) = (∏ p ∈ V i, f p) * w i)
    (u : Finset ι) (hu : u ⊆ s) :
    (∏ p ∈ switch_set t s U V u, f p) =
      ((∏ p ∈ t, f p) * ∏ i ∈ s, ∏ p ∈ V i, f p) * ∏ i ∈ u, w i := by
  let pick := fun i => if i ∈ u then U i else V i
  have hsub : pick ≤ (fun i => U i ∪ V i) := by
    intro i
    dsimp [pick]
    split
    · exact subset_union_left
    · exact subset_union_right
  have hdis : Disjoint t (s.biUnion pick) :=
    (disjoint_biUnion_right t s pick).mpr (fun i hi => (hd i hi).mono_right (hsub i))
  have hsplit : ∀ i ∈ s, (∏ p ∈ pick i, f p) =
      (∏ p ∈ V i, f p) * if i ∈ u then w i else 1 := by
    intro i hi
    by_cases h : i ∈ u
    · simp only [pick, if_pos h, he i hi]
    · simp [pick, h]
  change (∏ p ∈ t ∪ s.biUnion pick, f p) = _
  rw [prod_union hdis, prod_biUnion (hp.mono hsub), prod_congr rfl hsplit,
    prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr hu, mul_assoc]

/-- The stronger Williams conclusion used here includes the original odd
number of prime factors and the full quadratic exponent at each factor. -/
def FullWilliams (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime ∧ Odd n ∧ Squarefree n ∧ Odd n.primeFactors.card ∧
    n ≡ 11 [MOD 24] ∧
    ∀ p : ℕ, p.Prime → p ∣ n →
      p ≡ 11 [MOD 24] ∧ p ^ 2 - 1 ∣ n - p ∧ p - 1 ∣ n - 1 ∧ p + 1 ∣ n + 1

/-- A product taken over a finset of primes is squarefree. -/
theorem distinct_prime_product_squarefree (t : Finset ℕ)
    (ht : ∀ p ∈ t, Nat.Prime p) : Squarefree (∏ p ∈ t, p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t h ih =>
    have hp := ht p (mem_insert_self p t)
    have hs : ∀ q ∈ t, Nat.Prime q := fun q hq => ht q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ t, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp (hs q hq)).mpr (by rintro rfl; exact h hq)
    rw [prod_insert h, Nat.squarefree_mul hc]
    exact ⟨hp.prime.squarefree, ih hs⟩

/-- Join each fixed part of a local modulus to its possible last factor,
then deduce compositeness, squarefreeness, parity and both Williams divisibilities. -/
theorem full_williams_of_split_moduli (t : Finset ℕ) (n p₀ M s : ℕ) (q : ℕ → ℕ)
    (hn : n = ∏ p ∈ t, p) (hsize : 2 ≤ t.card)
    (hp : ∀ p ∈ t, Nat.Prime p ∧ p ≡ 11 [MOD 24])
    (h24 : 24 ∣ M) (h₀ : p₀ ≡ 11 [MOD 24])
    (hM : n ≡ p₀ [MOD M]) (hq : ∀ j < s, q j ∣ n + 1)
    (hlocal : ∀ p ∈ t, ∃ d e : ℕ, p ^ 2 - 1 = d * e ∧ d.Coprime e ∧ d ∣ M ∧
      p ≡ p₀ [MOD d] ∧ (e = 1 ∨ ∃ j < s, e = q j ∧ e ∣ p + 1)) :
    FullWilliams n := by
  have hn24 := (hM.of_dvd h24).trans h₀
  have hh : n % 24 = 11 := hn24
  have hn1 : 1 < n := by omega
  have hpr : ∀ p ∈ t, Nat.Prime p := fun p h => (hp p h).1
  have hf : n.primeFactors = t := hn ▸ Nat.primeFactors_prod hpr
  have hnot : ¬n.Prime := by
    intro h
    rw [← hf, h.primeFactors, card_singleton] at hsize
    omega
  have hodd : Odd n.primeFactors.card := by
    rw [hf, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    rintro ⟨k, hk⟩
    have hpow : n ≡ 11 ^ t.card [MOD 24] := by
      rw [hn, ← prod_const]
      exact Nat.ModEq.prod (fun p h => (hp p h).2)
    rw [hk, pow_mul] at hpow
    have hsq : 11 ^ 2 ≡ 1 [MOD 24] := by decide
    have h1 := hpow.trans (hsq.pow k)
    rw [one_pow] at h1
    exact (by decide : ¬11 ≡ 1 [MOD 24]) (hn24.symm.trans h1)
  refine ⟨hn1, hnot, Nat.odd_iff.mpr (by omega), ?_, hodd, hn24, ?_⟩
  · rw [hn]
    exact distinct_prime_product_squarefree t hpr
  intro p hprime hdvd
  have hpt : p ∈ t := hf ▸ (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, by omega⟩)
  obtain ⟨d, e, he, hc, hd, hpe, ho⟩ := hlocal p hpt
  have hep : p ≡ n [MOD e] := by
    rcases ho with rfl | ⟨j, hj, rfl, he'⟩
    · exact Nat.modEq_one
    · exact (Nat.ModEq.refl 1).add_right_cancel
        ((Nat.modEq_zero_iff_dvd.mpr he').trans (Nat.modEq_zero_iff_dvd.mpr (hq j hj)).symm)
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hfull : p ^ 2 - 1 ∣ n - p := by
    rw [he, ← Nat.modEq_iff_dvd' hpn, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨hpe.trans (hM.of_dvd hd).symm, hep⟩
  refine ⟨(hp p hpt).2, hfull, ?_, ?_⟩
  · have hmin := hprime.two_le
    have hsub : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
    rw [hsub] at hfull
    rw [show n - 1 = (n - p) + (p - 1) by omega]
    exact dvd_add ((Nat.dvd_mul_left _ _).trans hfull) (dvd_refl _)
  · have hsub : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
    rw [hsub] at hfull
    rw [show n + 1 = (n - p) + (p + 1) by omega]
    exact dvd_add ((Nat.dvd_mul_right _ _).trans hfull) (dvd_refl _)

/-- The final assembly theorem. The initial product b includes all V blocks.
Coverage in a row is an assertion only about that one row. The hypotheses
on disjointness and local factors concern the prime labels before any
choices between U and V are made. -/
theorem williams_switch_assembly {ι : Type*} [DecidableEq ι]
    (P t : Finset ℕ) (s : Finset ι) (U V : ι → Finset ℕ)
    (stage : ι → ℕ) (r b M p₀ : ℕ) (q : ℕ → ℕ)
    (w : (j : ℕ) → ι → (ZMod (q j))ˣ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≡ 11 [MOD 24])
    (ht : t ⊆ P) (hsize : 2 ≤ t.card)
    (hpool : ∀ i ∈ s, U i ∪ V i ⊆ P)
    (hdis : ∀ i ∈ s, Disjoint t (U i ∪ V i))
    (hpairs : (↑s : Set ι).PairwiseDisjoint (fun i => U i ∪ V i))
    (hb : b = (∏ p ∈ t, p) * ∏ i ∈ s, ∏ p ∈ V i, p)
    (h24 : 24 ∣ M) (h₀ : p₀ ≡ 11 [MOD 24])
    (hbase : b ≡ p₀ [MOD M])
    (hfix : ∀ i ∈ s, (∏ p ∈ U i, p) ≡ (∏ p ∈ V i, p) [MOD M])
    (hunit : ∀ j < r, b.Coprime (q j))
    (hrow : ∀ j < r, ∀ i ∈ s,
      (∏ p ∈ U i, (p : ZMod (q j))) = (∏ p ∈ V i, (p : ZMod (q j))) * ↑(w j i))
    (hneutral : ∀ j < r, ∀ i ∈ s, j < stage i → w j i = 1)
    (hcover : ∀ j < r, ∀ target : (ZMod (q j))ˣ,
      ∃ u ⊆ s, (∀ i ∈ u, stage i = j) ∧ ∏ i ∈ u, w j i = target)
    (hlocal : ∀ p ∈ P, ∃ d e : ℕ, p ^ 2 - 1 = d * e ∧ d.Coprime e ∧ d ∣ M ∧
      p ≡ p₀ [MOD d] ∧ (e = 1 ∨ ∃ j < r, e = q j ∧ e ∣ p + 1)) :
    ∃ u ⊆ s, ∃ T, T = switch_set t s U V u ∧ t ⊆ T ∧ T ⊆ P ∧
      FullWilliams (∏ p ∈ T, p) := by
  let goal : (j : ℕ) → (ZMod (q j))ˣ := fun j =>
    if hj : j < r then (ZMod.unitOfCoprime b (hunit j hj))⁻¹ * (-1) else 1
  obtain ⟨u, hu, _, hit⟩ := triangular_subset_products
    (fun j => (ZMod (q j))ˣ) s stage w goal r hneutral hcover
  let T := switch_set t s U V u
  have htT : t ⊆ T := subset_union_left
  have hTP : T ⊆ P := by
    apply union_subset ht
    apply biUnion_subset_iff_forall_subset.mpr
    intro i hi
    apply Subset.trans _ (hpool i hi)
    split
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨u, hu, T, rfl, htT, hTP, ?_⟩
  apply full_williams_of_split_moduli T _ p₀ M r q rfl
    (hsize.trans (card_le_card htT)) (fun p h => hp p (hTP h)) h24 h₀ _ _
    (fun p h => hlocal p (hTP h))
  · apply Nat.ModEq.trans _ hbase
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    have he : ∀ i ∈ s, (∏ p ∈ U i, (p : ZMod M)) = (∏ p ∈ V i, (p : ZMod M)) * 1 := by
      intro i hi
      rw [mul_one, ← Nat.cast_prod, ← Nat.cast_prod]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr (hfix i hi)
    rw [hb]
    push_cast
    have hh := switch_product t s U V hdis hpairs (fun p => (p : ZMod M)) (fun _ => 1)
      he u hu
    simpa [T] using hh
  intro j hj
  have hjgoal : (b : ZMod (q j)) * ↑(∏ i ∈ u, w j i) = -1 := by
    rw [hit j hj]
    let b' := ZMod.unitOfCoprime b (hunit j hj)
    have e : b' * goal j = -1 := by
      simp only [goal, dif_pos hj, b', mul_inv_cancel_left]
    exact congrArg Units.val e
  have hh := switch_product t s U V hdis hpairs (fun p => (p : ZMod (q j)))
    (fun i => ↑(w j i)) (hrow j hj) u hu
  rw [hb] at hjgoal
  push_cast at hjgoal
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_prod]
  exact add_eq_zero_iff_eq_neg.mpr (hh.trans hjgoal)

end AstraShunia
