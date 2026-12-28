import AstraWilliamsSwitch

/-!
# Rows of interchangeable prime products for Proposition 8.2

A row is prepared before the common-modulus correction is chosen. Any small
set of its labels may subsequently be dropped. Composition is in the order
of the draws, including the separate prime factors of an individual draw.
-/

namespace AstraShunia.Growth
open Finset
noncomputable section

def val (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

@[simp] lemma val_empty : val ∅ = 1 := prod_empty

lemma val_union {s t : Finset ℕ} (h : Disjoint s t) : val (s ∪ t) = val s * val t :=
  prod_union h

lemma dvd_val {s : Finset ℕ} {q : ℕ} (h : q ∈ s) : q ∣ val s :=
  dvd_prod_of_mem _ h

lemma coprime_val {s : Finset ℕ} {q : ℕ} (h : ∀ p ∈ s, p.Coprime q) :
    (val s).Coprime q := Nat.coprime_prod_left_iff.mpr h

def unitAt (q a : ℕ) : (ZMod q)ˣ :=
  if h : Nat.Coprime a q then ZMod.unitOfCoprime a h else 1

lemma unitAt_val {q a : ℕ} (h : Nat.Coprime a q) :
    (unitAt q a : ZMod q) = a := by
  rw [unitAt, dif_pos h, ZMod.coe_unitOfCoprime]

def ratio (q : ℕ) (U V : Finset ℕ) := unitAt q (val U) / unitAt q (val V)

/-- The finite groups used in the small-modulus corrections. -/
def Covers {ι : Type} (q D : ℕ) (s : Finset ι) (U V : ι → Finset ℕ) : Prop :=
  ∀ t ⊆ s, s.card ≤ t.card + D → ∀ z : (ZMod q)ˣ,
    ∃ u ⊆ t, ∏ i ∈ u, ratio q (U i) (V i) = z

/-- A set F of reserved primes has enough labels to handle the set Q of
additional moduli, preserving its initial product modulo M. -/
def Ready (M D : ℕ) (Q F : Finset ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (V : ι → Finset ℕ), (∀ i ∈ s, V i ⊆ F) ∧
    ∀ t ⊆ s, s.card ≤ t.card + D → ∀ a : ℕ, (∀ q ∈ Q, a.Coprime q) →
      ∃ U ⊆ F, val U ≡ ∏ i ∈ t, val (V i) [MOD M] ∧ ∀ q ∈ Q, q ∣ a * val U + 1

lemma ready_empty (M D : ℕ) : Ready M D ∅ ∅ := by
  refine ⟨ℕ, ∅, fun _ => ∅, by simp, ?_⟩
  intro t ht _ a _
  obtain rfl := subset_empty.mp ht
  exact ⟨∅, Subset.rfl, by simp only [val_empty, prod_empty]; rfl, by simp⟩

lemma split_retained {ι κ : Type} {s : Finset ι} {t : Finset κ} {u : Finset (ι ⊕ κ)}
    {D : ℕ} (h : u ⊆ s.disjSum t) (hd : (s.disjSum t).card ≤ u.card + D) :
    u.toLeft ⊆ s ∧ u.toRight ⊆ t ∧ s.card ≤ u.toLeft.card + D ∧
      t.card ≤ u.toRight.card + D := by
  obtain ⟨h₁, h₂⟩ := subset_disjSum.mp h
  rw [card_disjSum, ← card_toLeft_add_card_toRight] at hd
  have := card_le_card h₁
  have := card_le_card h₂
  exact ⟨h₁, h₂, by omega, by omega⟩

lemma split_prod {ι κ : Type} {G : Type*} [CommMonoid G] (u : Finset (ι ⊕ κ))
    (f : ι ⊕ κ → G) :
    ∏ i ∈ u, f i = (∏ i ∈ u.toLeft, f (.inl i)) * (∏ i ∈ u.toRight, f (.inr i)) := by
  rw [← prod_disjSum, toLeft_disjSum_toRight]

theorem Ready.insert {M D q : ℕ} {Q F B : Finset ℕ}
    (h : Ready M D Q F) (hrow : Ready (M * val Q) D {q} B)
    (hdis : Disjoint F B) (hF : ∀ p ∈ F, p.Coprime q)
    (hB : ∀ p ∈ B, ∀ r ∈ Q, p.Coprime r) :
    Ready M D (insert q Q) (F ∪ B) := by
  obtain ⟨ι, s, V, hV, hs⟩ := h
  obtain ⟨κ, t, W, hW, ht⟩ := hrow
  refine ⟨ι ⊕ κ, s.disjSum t, Sum.elim V W, ?_, ?_⟩
  · rintro (i | i) hi
    · exact (hV _ (by simpa using hi)).trans subset_union_left
    · exact (hW _ (by simpa using hi)).trans subset_union_right
  intro u hu hd a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := split_retained hu hd
  let w := ∏ i ∈ u.toRight, val (W i)
  obtain ⟨U,hU,hm,hQ⟩ := hs u.toLeft h₁ h₃ (a*w) (by
    intro r hr
    exact (ha r (mem_insert_of_mem hr)).mul_left
      (Nat.coprime_prod_left_iff.mpr fun i hi =>
        coprime_val fun p hp => hB p (hW i (h₂ hi) hp) r hr))
  obtain ⟨Y,hY,hw,hq⟩ := ht u.toRight h₂ h₄ (a * val U) (by
    intro r hr
    obtain rfl := mem_singleton.mp hr
    exact (ha r (mem_insert_self _ _)).mul_left (coprime_val fun p hp => hF p (hU hp)))
  refine ⟨U ∪ Y, union_subset_union hU hY, ?_, ?_⟩
  · rw [val_union (hdis.mono hU hY), split_prod]
    exact hm.mul (hw.of_dvd (dvd_mul_right _ _))
  intro r hr
  rw [val_union (hdis.mono hU hY), ← mul_assoc]
  rcases mem_insert.mp hr with he|hr
  · exact hq _ (mem_singleton.mpr he)
  have hmod : val Y ≡ w [MOD r] := hw.of_dvd (dvd_mul_of_dvd_right (dvd_val hr) _)
  apply ((hmod.mul_left (a * val U)).add_right 1 |>.dvd_iff (dvd_refl r)).mpr
  rw [mul_right_comm]
  exact hQ r hr

theorem ready_singleton {ι : Type} [DecidableEq ι] {s : Finset ι}
    {M D q : ℕ} {B : Finset ℕ} {U V : ι → Finset ℕ}
    (hunits : ∀ p ∈ B, p.Coprime q)
    (hsub : ∀ i ∈ s, U i ∪ V i ⊆ B)
    (hdis : (↑s : Set ι).PairwiseDisjoint (fun i => U i ∪ V i))
    (hmod : ∀ i ∈ s, val (U i) ≡ val (V i) [MOD M])
    (hcov : Covers q D s U V) : Ready M D {q} B := by
  have hU (i) (hi : i ∈ s) : U i ⊆ B := subset_union_left.trans (hsub i hi)
  have hV (i) (hi : i ∈ s) : V i ⊆ B := subset_union_right.trans (hsub i hi)
  refine ⟨ι,s,V,hV,?_⟩
  intro t ht hd a ha
  let b := a * ∏ i ∈ t, val (V i)
  have hb : b.Coprime q := (ha q (mem_singleton_self _)).mul_left
    (Nat.coprime_prod_left_iff.mpr fun i hi => coprime_val fun p hp =>
      hunits p (hV i (ht hi) hp))
  let w := fun i => ratio q (U i) (V i)
  obtain ⟨u,hu,hit⟩ := hcov t ht hd ((unitAt q b)⁻¹ * (-1))
  have dh : (↑t : Set ι).PairwiseDisjoint (fun i => U i ∪ V i) :=
    hdis.subset (show (t : Set ι) ⊆ s from ht)
  refine ⟨switch_set ∅ t U V u, ?_, ?_, ?_⟩
  · rw [switch_set, empty_union]
    apply biUnion_subset_iff_forall_subset.mpr
    intro i hi
    split
    · exact hU i (ht hi)
    · exact hV i (ht hi)
  · apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    have he : ∀ i ∈ t, (∏ p ∈ U i, (p : ZMod M)) = (∏ p ∈ V i, (p : ZMod M)) * 1 := by
      intro i hi
      rw [mul_one, ← Nat.cast_prod, ← Nat.cast_prod]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr (hmod i (ht hi))
    have hh := switch_product ∅ t U V (by simp) dh (fun p => (p : ZMod M)) (fun _ => 1) he u hu
    simpa [val] using hh
  · intro r hr
    obtain rfl := (mem_singleton.mp hr).symm
    have he : ∀ i ∈ t, (∏ p ∈ U i, (p : ZMod q)) = (∏ p ∈ V i, (p : ZMod q)) * ↑(w i) := by
      intro i hi
      have hu' := coprime_val fun p hp => hunits p (hU i (ht hi) hp)
      have hv' := coprime_val fun p hp => hunits p (hV i (ht hi) hp)
      rw [← Nat.cast_prod, ← Nat.cast_prod]
      change (val (U i) : ZMod q) = val (V i) * ↑(unitAt q (val (U i)) / unitAt q (val (V i)))
      rw [← unitAt_val hu', ← unitAt_val hv', ← Units.val_mul, mul_div_cancel]
    have hh := switch_product ∅ t U V (by simp) dh (fun p => (p : ZMod q))
      (fun i => ↑(w i)) he u hu
    have hz : (b : ZMod q) * ↑(∏ i ∈ u, w i) = -1 := by
      change (b : ZMod q) * ↑(∏ i ∈ u, ratio q (U i) (V i)) = -1
      rw [hit, ← unitAt_val hb, ← Units.val_mul, mul_inv_cancel_left]
      rfl
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    apply add_eq_zero_iff_eq_neg.mpr
    simp only [b, val, Nat.cast_mul, Nat.cast_prod, Units.coe_prod, mul_assoc] at hz ⊢
    rw [hh, prod_empty, one_mul, ← mul_assoc]
    simpa [mul_assoc] using hz

end
end AstraShunia.Growth
