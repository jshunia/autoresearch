import AstraWilliamsCorrection

/-!
# Deterministic fixed-length product assembly

Here G can record a common residue, all further residues, and a length in
the multiplicative alias of the integers. Distinct positions need not
have distinct residue labels. Disjoint prime supports, the construction
of the labels, and probabilistic coverage estimates are inputs to the
application in the article.
-/

namespace Williams.Length

open Finset

variable {I J G M Q W : Type*} [CommGroup G] [CommGroup M] [CommGroup Q] [CommGroup W]

/-- A product using exactly one member of each ordered pair. -/
def pick [DecidableEq J] (pos flip : Finset J) (a b : J → G) : G :=
  ∏ i ∈ pos, if i ∈ flip then b i else a i

theorem pick_ratio [DecidableEq J] {pos flip : Finset J} (h : flip ⊆ pos)
    (a b : J → G) :
    pick pos flip a b = (∏ i ∈ pos, a i) * ∏ i ∈ flip, b i / a i := by
  rw [← inter_eq_right.mpr h, ← prod_ite_mem, ← prod_mul_distrib]
  unfold pick
  apply prod_congr rfl
  intro i hi
  by_cases hf : i ∈ flip <;> simp [hf, hi]

/-- Coverage by subset products of ratios gives coverage in the prescribed
coset, with one entry at each position. -/
theorem pick_in_coset [DecidableEq J] (pos : Finset J) (a b : J → G)
    (c : G →* M) (π : M →* Q) (target : M)
    (hcover : ∀ z : M, π z = 1 → ∃ t ⊆ pos, (∏ i ∈ t, c (b i / a i)) = z)
    (hcoset : π target = π (c (∏ i ∈ pos, a i))) :
    ∃ t ⊆ pos, c (pick pos t a b) = target := by
  have hz : π (target / c (∏ i ∈ pos, a i)) = 1 := by
    rw [map_div, hcoset, div_self']
  obtain ⟨t, ht, hz'⟩ := hcover _ hz
  refine ⟨t, ht, ?_⟩
  rw [pick_ratio ht, map_mul, map_prod c (fun i => b i / a i), hz', mul_div_cancel]

/-- Successive rows may touch later coordinates. Each row preserves all earlier
ones. The conclusion specifies a single subset, so a position is never used
twice. -/
theorem rows {R : ℕ → Type*} [∀ i, CommGroup (R i)] [DecidableEq I]
    (n : ℕ) (t : Finset I) (row : I → ℕ) (ratio : I → G) (initial : G)
    (eval : ∀ i, G →* R i) (z : ∀ i, R i)
    (hold : ∀ i ∈ t, ∀ j < row i, eval j (ratio i) = 1)
    (cover : ∀ j < n, ∀ v : R j,
        ∃ b ⊆ t.filter (fun i => row i = j), (∏ i ∈ b, eval j (ratio i)) = v) :
    ∃ u ⊆ t, (∀ i ∈ u, row i < n) ∧
      ∀ j < n, eval j (initial * ∏ i ∈ u, ratio i) = z j := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hi, hj⟩ := ih (fun j h => cover j (by omega))
    obtain ⟨b, hb, he⟩ :=
      cover n n.lt_succ_self (z n / eval n (initial * ∏ i ∈ u, ratio i))
    have hb' (i : I) (h : i ∈ b) := mem_filter.mp (hb h)
    have hdis : Disjoint u b := disjoint_left.mpr fun i hiu hib =>
      (ne_of_lt (hi i hiu)) (hb' i hib).2
    refine ⟨u ∪ b, union_subset hu (hb.trans (filter_subset _ _)), ?_, ?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact (hi i h).trans n.lt_succ_self
      · rw [(hb' i h).2]
        exact n.lt_succ_self
    intro j hj'
    rw [prod_union hdis, ← mul_assoc, map_mul, map_prod (eval j) ratio b]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with h|rfl
    · rw [hj j h, prod_eq_one (fun i hib => hold i (hb' i hib).1 j
        (by rw [(hb' i hib).2]; exact h)), mul_one]
    · rw [he, mul_div_cancel]

/-- The successive corrections replace old factors by new ones only on
retained labels. The other old factors stay in the product. -/
def output [DecidableEq J] (initial : G) (old left right : I → G)
    (pos : Finset J) (a b : J → G) (t : Finset I) (flip : Finset J) (swaps : Finset I) :=
  initial * (∏ i ∈ t, left i / old i) * pick pos flip a b *
    ∏ i ∈ swaps, right i / left i

/-- The deterministic core of the fixed-length assembly. The common modulus is
projected to a finite quotient Q. In the intended application W records length.
The product equality in W is independent of the deletion and switch choices. -/
theorem assemble {R : ℕ → Type*} [∀ i, CommGroup (R i)]
    [Fintype Q] [DecidableEq J] [DecidableEq I]
    (n : ℕ) (s : Finset I) (row : I → ℕ) (old left right : I → G)
    (pos : Finset J) (a b : J → G) (initial : G) (c : G →* M)
    (π : M →* Q) (target : M) (eval : ∀ i, G →* R i) (z : ∀ i, R i)
    (length : G →* W)
    (hpair : ∀ i ∈ pos, length (b i) = length (a i))
    (hblock : ∀ i ∈ s, length (left i) = length (old i) ∧
                          length (right i) = length (left i))
    (hmain : ∀ i ∈ s, c (right i) = c (left i))
    (hold : ∀ i ∈ s, ∀ j < row i, eval j (right i) = eval j (left i))
    (hcover : ∀ v : M, π v = 1 → ∃ u ⊆ pos, (∏ i ∈ u, c (b i / a i)) = v)
    (hcoset : π target = π (c initial) * π (c (∏ i ∈ pos, a i)))
    (hrows : ∀ t ⊆ s, s.card < t.card + Fintype.card Q →
      ∀ j < n, ∀ v : R j, ∃ u ⊆ t.filter (fun i => row i = j),
        (∏ i ∈ u, eval j (right i / left i)) = v) :
    ∃ t ⊆ s, s.card < t.card + Fintype.card Q ∧
      ∃ flip ⊆ pos, ∃ swaps ⊆ t,
        let out := output initial old left right pos a b t flip swaps
        c out = target ∧ (∀ j < n, eval j out = z j) ∧
        length out = length initial * ∏ i ∈ pos, length (a i) := by
  obtain ⟨t, ht, hp, hsize⟩ := AstraShunia.retain_identity_coset
    (fun i => π (c (left i / old i))) s
  let base := initial * ∏ i ∈ t, left i / old i
  have hπ : π (c base) = π (c initial) := by
    unfold base
    rw [map_mul, map_mul, map_prod, map_prod, hp, mul_one]
  have hcos : π (target / c base) = π (c (∏ i ∈ pos, a i)) := by
    rw [map_div, hπ, hcoset, mul_div_cancel_left]
  obtain ⟨flip, hf, hchoice⟩ :=
    pick_in_coset pos a b c π (target / c base) hcover hcos
  obtain ⟨u, hu, _, hdone⟩ := rows n t row (fun i => right i / left i)
    (base * pick pos flip a b) eval z (by
      intro i hi j hj
      rw [map_div, hold i (ht hi) j hj, div_self']) (hrows t ht hsize)
  refine ⟨t, ht, hsize, flip, hf, u, hu, ?_, hdone, ?_⟩
  · change c ((base * pick pos flip a b) * ∏ i ∈ u, right i / left i) = _
    have hc : (∏ i ∈ u, c (right i / left i)) = 1 := by
      apply prod_eq_one
      intro i hi
      rw [map_div, hmain i (ht (hu hi)), div_self']
    rw [map_mul, map_prod, hc, mul_one, map_mul, hchoice, mul_div_cancel]
  · have htlen : (∏ i ∈ t, length (left i / old i)) = 1 := by
      apply prod_eq_one
      intro i hi
      rw [map_div, (hblock i (ht hi)).1, div_self']
    have hulen : (∏ i ∈ u, length (right i / left i)) = 1 := by
      apply prod_eq_one
      intro i hi
      rw [map_div, (hblock i (ht (hu hi))).2, div_self']
    have hflen : (∏ i ∈ flip, length (b i / a i)) = 1 := by
      apply prod_eq_one
      intro i hi
      rw [map_div, hpair i (hf hi), div_self']
    unfold output
    simp only [pick_ratio hf, map_mul, map_prod, htlen, hulen, hflen, mul_one]


/-- Distinct outputs from surviving reference factors. An initial h-set is
recoverable from its output and at most m missing entries of the fixed pool. -/
theorem multiplicity {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pool : Finset A) (h m : ℕ) (out : Finset A → B) (surv : B → Finset A)
    (hsub : ∀ t ∈ pool.powersetCard h, surv (out t) ⊆ t)
    (hcost : ∀ t ∈ pool.powersetCard h, (t \ surv (out t)).card ≤ m) :
    pool.card.choose h ≤ ((pool.powersetCard h).image out).card *
      ∑ i ∈ range (m+1), pool.card.choose i := by
  classical
  let S := pool.powersetCard h
  let lost (t : Finset A) := t \ surv (out t)
  let extras := (range (m+1)).biUnion (fun i => pool.powersetCard i)
  have hmem (t : Finset A) (ht : t ∈ S) : lost t ∈ extras := by
    exact mem_biUnion.mpr ⟨(lost t).card, mem_range.mpr (Nat.lt_succ_of_le (hcost t ht)),
      mem_powersetCard.mpr ⟨sdiff_subset.trans (mem_powersetCard.mp ht).1, rfl⟩⟩
  have bound : S.card ≤ ((S.image out) ×ˢ extras).card := by
    refine card_le_card_of_injOn (fun t => (out t, lost t)) ?_ ?_
    · intro t ht
      exact mem_product.mpr ⟨mem_image_of_mem _ ht, hmem t ht⟩
    intro t ht u hu he
    have h₁ : out t = out u := congrArg Prod.fst he
    have h₂ : lost t = lost u := congrArg Prod.snd he
    calc
      t = surv (out t) ∪ lost t := (union_sdiff_of_subset (hsub t ht)).symm
      _ = surv (out u) ∪ lost u := by rw [h₁, h₂]
      _ = u := union_sdiff_of_subset (hsub u hu)
  rw [card_product] at bound
  rw [← card_powersetCard]
  refine bound.trans (Nat.mul_le_mul_left _ ?_)
  have hle := card_biUnion_le (s := range (m+1)) (t := fun i => pool.powersetCard i)
  simpa only [card_powersetCard] using hle

end Williams.Length
