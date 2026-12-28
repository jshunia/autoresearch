/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import Mathlib
import WilliamsPrefixes
import WilliamsLength
import WilliamsWindows
import WilliamsProductGroup
import WilliamsNewPrime

/-!
# Section 7: Imposing the remaining congruences (Proposition 7.1 and eq. (7.3))

This module formalizes Section 7 of the manuscript:

1. **Pigeonhole equal-length block pairs (`exists_block_pair_mod`, `blockPair`)**:
   Given any `L₁`-element set `B` of primes coprime to `M' > 0` with `(L₁ + 1) M' < 2^L₁`,
   extracts disjoint nonempty equal-cardinality subsets `U, V ⊆ B` with `∏ U ≡ ∏ V [MOD M']`
   and rational ratio `w = ∏ U / ∏ V` having squarefree numerator/denominator and support
   `U ∪ V ⊆ B`.

2. **Dyadic reciprocal sum of exceptional primes (`dyadic_bad_reciprocal_sum`)**:
   Combines `Williams.NewPrime.cor_short_exceptions` over `O(log x)` dyadic intervals
   covering `(x^(H₀ γ), x^(1 - γ)]` to obtain a global bad prime set `E_all` with
   `∑_{q ∈ E_all} 1/q ≤ C_dyad x^(-4 γ) log x`, outside which subset products cover
   `(ZMod q)ˣ` after any `≤ ⌊x^(γ/2)⌋₊` deletions.

3. **Probabilistic existence of a good pair draw (`exists_good_pair_draws`)**:
   Union-bounds the three bad events on `Ω = (S × S)^s` (coset failure via Lemma 5.3,
   prime/omitted-divisor repeats via `AstraShunia.prefix_count`, and row coverage failure
   via `AstraShunia.bad_prefix_bound` + `dyadic_bad_reciprocal_sum`) to exhibit a good
   draw `ω ∈ Ω`.

4. **Deterministic assembly (`prop_assembly`, Proposition 7.1)**:
   Combines Lemma 5.4 (`lem_delete_sublist`), coset choice from `ω`, and sequential
   triangular row replacements to produce disjoint `v_set ⊆ F` (`card = h`,
   `≤ O_γ(x^(21 γ))` replacements outside `B_pool`) and `u_set ⊆ S` (`card = s`)
   satisfying eq. (7.2).

5. **Counting reference choices (`count_reference_choices`, eq. (7.3))**:
   Combines `Williams.Length.multiplicity` with elementary binomial bounds to prove
   `h₀ log (B₀ / h₀) - m log (B₀ + 1) ≤ log |outputs|`.
-/

namespace Williams.Assembly

open Finset BigOperators AstraShunia Williams.Analytic Williams.Windows
open Williams.ProductGroup Williams.Kummer Williams.NewPrime
open Classical

noncomputable section

/-! ### Part 1: Squarefree prime-set products and pigeonhole block pairs -/

/-- A product of a finite set of primes is squarefree. -/
lemma squarefree_prod_primes (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    Squarefree (∏ p ∈ U, p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp : p.Prime := hU p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hU q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpp (hs q hq)).mpr fun hEq => hp (hEq ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hpp.prime.squarefree, ih hs⟩

/-- Prime factors of a product of distinct primes equal the set itself. -/
lemma primeFactors_prod_primes (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    (∏ p ∈ U, p).primeFactors = U := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp : p.Prime := hU p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hU q (Finset.mem_insert_of_mem hq)
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
    rw [Nat.primeFactors_mul hpp.ne_zero hs_pos.ne', hpp.primeFactors, ih hs]
    ext q; simp

/-- Rational ratio `∏ U / ∏ V` of two disjoint nonempty sets of primes has exact reduced
numerator `∏ U`, exact reduced denominator `∏ V`, squarefree num/den, and support `U ∪ V`. -/
lemma rat_ratio_props {U V : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime) (hV : ∀ p ∈ V, p.Prime)
    (hdisj : Disjoint U V) (hUne : U.Nonempty) :
    let u := ∏ p ∈ U, p
    let v := ∏ p ∈ V, p
    let w : ℚ := (u : ℚ) / (v : ℚ)
    0 < w ∧ w ≠ 1 ∧ w.num.natAbs = u ∧ w.den = v ∧
    Squarefree w.num.natAbs ∧ Squarefree w.den ∧ ratSupp w = U ∪ V := by
  intro u v w
  have hu_pos : 0 < u := Finset.prod_pos fun p hp => (hU p hp).pos
  have hv_pos : 0 < v := Finset.prod_pos fun p hp => (hV p hp).pos
  have hcop : Nat.Coprime u v :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hU p hp) (hV q hq)).mpr fun hEq =>
        Finset.disjoint_left.mp hdisj hp (hEq ▸ hq)
  have hw_pos : 0 < w := div_pos (Nat.cast_pos.mpr hu_pos) (Nat.cast_pos.mpr hv_pos)
  have hu_ne_v : u ≠ v := by
    intro hEq
    obtain ⟨p, hp⟩ := hUne
    have hp_dvd_v : p ∣ v := hEq ▸ Finset.dvd_prod_of_mem id hp
    have hp_mem_v : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hU p hp, hp_dvd_v, hv_pos.ne'⟩
    rw [primeFactors_prod_primes V hV] at hp_mem_v
    exact Finset.disjoint_left.mp hdisj hp hp_mem_v
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have h2 : (u : ℚ) = (v : ℚ) := (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hv_pos.ne')).mp h1
    exact hu_ne_v (by exact_mod_cast h2)
  have hnum_pos : (0 : ℤ) < w.num := Rat.num_pos.mpr hw_pos
  have hcross : w.num.natAbs * v = u * w.den := by
    have h1 : (w.num : ℚ) / (w.den : ℚ) = (u : ℚ) / (v : ℚ) := Rat.num_div_den w
    have h2 : (w.num : ℚ) * (v : ℚ) = (u : ℚ) * (w.den : ℚ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr w.den_pos.ne') (Nat.cast_ne_zero.mpr hv_pos.ne')).mp h1
    have hnum_cast : (w.num : ℚ) = ((w.num.natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    rw [hnum_cast] at h2
    exact_mod_cast h2
  have hnum_eq : w.num.natAbs = u := by
    have hd1 : w.num.natAbs ∣ u := w.reduced.dvd_of_dvd_mul_right ⟨v, hcross.symm⟩
    have hd2 : u ∣ w.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨w.den, hcross⟩
    exact Nat.dvd_antisymm hd1 hd2
  have hden_eq : w.den = v := by
    have hd1 : w.den ∣ v := w.reduced.symm.dvd_of_dvd_mul_left ⟨u, by rw [hcross, mul_comm]⟩
    have hd2 : v ∣ w.den := hcop.symm.dvd_of_dvd_mul_left ⟨w.num.natAbs, by rw [← hcross, mul_comm]⟩
    exact Nat.dvd_antisymm hd1 hd2
  refine ⟨hw_pos, hw_ne1, hnum_eq, hden_eq, ?_, ?_, ?_⟩
  · rw [hnum_eq]; exact squarefree_prod_primes U hU
  · rw [hden_eq]; exact squarefree_prod_primes V hV
  · unfold ratSupp
    rw [hnum_eq, hden_eq, primeFactors_prod_primes U hU, primeFactors_prod_primes V hV]

/-- **Pigeonhole equal-length block pair construction (Section 7)**:
Given an `L₁`-element set `B` of primes coprime to `M' > 0` with `(L₁ + 1) M' < 2^L₁`,
there exist disjoint nonempty equal-cardinality subsets `U, V ⊆ B` with `∏ U ≡ ∏ V [MOD M']`. -/
lemma exists_block_pair_mod {B : Finset ℕ} {L₁ M' : ℕ}
    (_hB_pr : ∀ p ∈ B, p.Prime) (hB_card : B.card = L₁)
    (hM' : 0 < M') (hB_cop : ∀ p ∈ B, Nat.Coprime p M')
    (hpig : (L₁ + 1) * M' < 2 ^ L₁) :
    ∃ U V : Finset ℕ, U ⊆ B ∧ V ⊆ B ∧ Disjoint U V ∧ U.Nonempty ∧ U.card = V.card ∧
      (∏ p ∈ U, p) ≡ (∏ p ∈ V, p) [MOD M'] := by
  have hmid : M' < L₁.choose (L₁ / 2) := by
    have hsum : ∑ r ∈ Finset.range (L₁ + 1), L₁.choose r = 2 ^ L₁ := Nat.sum_range_choose L₁
    have hle : 2 ^ L₁ ≤ (L₁ + 1) * L₁.choose (L₁ / 2) := by
      calc 2 ^ L₁ = ∑ r ∈ Finset.range (L₁ + 1), L₁.choose r := hsum.symm
        _ ≤ ∑ _r ∈ Finset.range (L₁ + 1), L₁.choose (L₁ / 2) :=
            Finset.sum_le_sum fun r _ => Nat.choose_le_middle r L₁
        _ = (L₁ + 1) * L₁.choose (L₁ / 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hpig hle)
  set P := B.powersetCard (L₁ / 2)
  have hcard_lt : (Finset.range M').card < P.card := by
    rw [Finset.card_range, Finset.card_powersetCard, hB_card]; exact hmid
  obtain ⟨A₁, hA₁, A₂, hA₂, hne, hmod_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (fun A _ => Finset.mem_range.mpr (Nat.mod_lt _ hM'))
  set U := A₁ \ A₂
  set V := A₂ \ A₁
  have hA₁_sub : A₁ ⊆ B := (Finset.mem_powersetCard.mp hA₁).1
  have hA₂_sub : A₂ ⊆ B := (Finset.mem_powersetCard.mp hA₂).1
  have hA₁_card : A₁.card = L₁ / 2 := (Finset.mem_powersetCard.mp hA₁).2
  have hA₂_card : A₂.card = L₁ / 2 := (Finset.mem_powersetCard.mp hA₂).2
  have hU_sub : U ⊆ B := Finset.sdiff_subset.trans hA₁_sub
  have hV_sub : V ⊆ B := Finset.sdiff_subset.trans hA₂_sub
  have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard_eq : U.card = V.card := by
    have h1 : (A₁ \ A₂).card + (A₁ ∩ A₂).card = A₁.card := Finset.card_sdiff_add_card_inter A₁ A₂
    have h2 : (A₂ \ A₁).card + (A₂ ∩ A₁).card = A₂.card := Finset.card_sdiff_add_card_inter A₂ A₁
    rw [Finset.inter_comm] at h2
    dsimp only [U, V]; omega
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp) (by omega))
  have hdisj1 : Disjoint (A₁ ∩ A₂) U := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (A₁ ∩ A₂) V := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hsplit1 : (∏ p ∈ A₁, p) = (∏ p ∈ A₁ ∩ A₂, p) * (∏ p ∈ U, p) := by
    rw [← Finset.prod_union hdisj1, show A₁ ∩ A₂ ∪ U = A₁ by ext p; simp [U]; tauto]
  have hsplit2 : (∏ p ∈ A₂, p) = (∏ p ∈ A₁ ∩ A₂, p) * (∏ p ∈ V, p) := by
    rw [← Finset.prod_union hdisj2, show A₁ ∩ A₂ ∪ V = A₂ by ext p; simp [V]; tauto]
  have hmodA : (∏ p ∈ A₁, p) ≡ (∏ p ∈ A₂, p) [MOD M'] := hmod_eq
  rw [hsplit1, hsplit2] at hmodA
  have hcop_inter : Nat.Coprime (∏ p ∈ A₁ ∩ A₂, p) M' :=
    Nat.Coprime.prod_left fun p hp => hB_cop p (hA₁_sub (Finset.mem_inter.mp hp).1)
  exact ⟨U, V, hU_sub, hV_sub, hdisj, hU_ne, hcard_eq,
    Nat.ModEq.cancel_left_of_coprime hcop_inter.symm hmodA⟩

/-- Deterministic choice of equal-length pair `(U, V)` for a block `B` and modulus `M'`.
Depends ONLY on `(B, M')`. -/
def chooseBlockPair (B : Finset ℕ) (M' : ℕ) : Finset ℕ × Finset ℕ :=
  if h : ∃ U V : Finset ℕ, U ⊆ B ∧ V ⊆ B ∧ Disjoint U V ∧ U.Nonempty ∧ U.card = V.card ∧
      (∏ p ∈ U, p) ≡ (∏ p ∈ V, p) [MOD M'] then
    (h.choose, h.choose_spec.choose)
  else (∅, ∅)

lemma chooseBlockPair_spec {B : Finset ℕ} {L₁ M' : ℕ}
    (hB_pr : ∀ p ∈ B, p.Prime) (hB_card : B.card = L₁)
    (hM' : 0 < M') (hB_cop : ∀ p ∈ B, Nat.Coprime p M')
    (hpig : (L₁ + 1) * M' < 2 ^ L₁) :
    let UV := chooseBlockPair B M'
    UV.1 ⊆ B ∧ UV.2 ⊆ B ∧ Disjoint UV.1 UV.2 ∧ UV.1.Nonempty ∧ UV.1.card = UV.2.card ∧
    (∏ p ∈ UV.1, p) ≡ (∏ p ∈ UV.2, p) [MOD M'] := by
  have hex := exists_block_pair_mod hB_pr hB_card hM' hB_cop hpig
  dsimp only [chooseBlockPair]
  rw [dif_pos hex]
  exact hex.choose_spec.choose_spec

/-- Rational ratio `∏ U / ∏ V` associated to `chooseBlockPair B M'`. -/
def blockRatio (B : Finset ℕ) (M' : ℕ) : ℚ :=
  let UV := chooseBlockPair B M'
  ((∏ p ∈ UV.1, p : ℕ) : ℚ) / ((∏ p ∈ UV.2, p : ℕ) : ℚ)

/-- Partitioning a finite pool of size `≥ K_rows * R * L₁` into pairwise disjoint
`L₁`-element blocks indexed by `Fin K_rows × Fin R`. -/
lemma split_into_disjoint_blocks {F_free : Finset ℕ} {K_rows R L₁ : ℕ}
    (hcard : K_rows * R * L₁ ≤ F_free.card) :
    ∃ block : Fin K_rows → Fin R → Finset ℕ,
      (∀ r i, block r i ⊆ F_free) ∧
      (∀ r i, (block r i).card = L₁) ∧
      (∀ r₁ i₁ r₂ i₂, (r₁, i₁) ≠ (r₂, i₂) → Disjoint (block r₁ i₁) (block r₂ i₂)) := by
  obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hcard_prod : Fintype.card (Fin K_rows × Fin R × Fin L₁) = Fintype.card T := by
    simp [hTcard, mul_assoc]
  let e : Fin K_rows × Fin R × Fin L₁ ≃ T := Fintype.equivOfCardEq hcard_prod
  let block : Fin K_rows → Fin R → Finset ℕ := fun r i =>
    (Finset.univ : Finset (Fin L₁)).image (fun j => (e (r, i, j)).1)
  refine ⟨block, ?_, ?_, ?_⟩
  · intro r i p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact hTF (e (r, i, j)).2
  · intro r i
    rw [Finset.card_image_of_injective _ fun j₁ j₂ hEq => by
      have h := e.injective (Subtype.ext hEq)
      exact (Prod.mk.inj (Prod.mk.inj h).2).2]
    simp
  · intro r₁ i₁ r₂ i₂ hne
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp h2
    have h := e.injective (Subtype.ext hEq.symm)
    exact hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)

/-! ### Part 2: Dyadic reciprocal sum of `cor_short_exceptions` -/

/-- Prime pool `Q_all(x, H₀, γ)` of all primes `q` with `x^(H₀ γ) < q ≤ x^(1 - γ)`. -/
def dyadicPrimes (x H₀ γ : ℝ) : Finset ℕ :=
  ((Finset.range (⌊x ^ (1 - γ)⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => x ^ (H₀ * γ) < (q : ℝ))

/-- **Dyadic reciprocal sum bound (Section 7)**:
Combining `cor_short_exceptions` across `O(log x)` dyadic intervals covering
`(x^(H₀ γ), x^(1 - γ)]` produces an exceptional set `E_all ⊆ dyadicPrimes x H₀ γ`
with reciprocal sum `∑_{q ∈ E_all} 1/q ≤ C_dyad * x^(-4 γ) * log x`, outside which
subset products of `{w_i}` cover `(ZMod q)ˣ` after deleting any `≤ ⌊x^(γ/2)⌋₊` indices. -/
theorem dyadic_bad_reciprocal_sum
    (hPI : HasPrimeIdealBound)
    {γ H₀ : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hH₀ : 40 ≤ H₀) :
    ∃ C_dyad x₀ : ℝ, 0 < C_dyad ∧ 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let R := ⌈x ^ (16 * γ)⌉₊
        let L₁ := ⌈x ^ (3 * γ)⌉₊
        ∀ w : Fin R → ℚ,
          (∀ i, 0 < w i ∧ w i ≠ 1) →
          (∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den) →
          (∀ i, ∀ ℓ ∈ ratSupp (w i), x / 2 < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x) →
          (∀ i, (ratSupp (w i)).card ≤ L₁) →
          (∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j))) →
          ∃ E_all ⊆ dyadicPrimes x H₀ γ,
            (∑ q ∈ E_all, ((q : ℝ))⁻¹) ≤ C_dyad * x ^ (-(4 * γ)) * Real.log x ∧
            ∀ q ∈ dyadicPrimes x H₀ γ \ E_all,
              ∀ t : Finset (Fin R), R ≤ t.card + ⌊x ^ (γ / 2)⌋₊ →
                ∀ g : (ZMod q)ˣ, ∃ u ⊆ t, ∏ i ∈ u, modLabelUnit q (w i) = g := by
  obtain ⟨C_short, x₁, hCs, hx₁, hcor⟩ := cor_short_exceptions hPI hγ0 hγ_small hH₀
  refine ⟨3 * C_short, max x₁ 100, by positivity, le_max_right _ _, ?_⟩
  intro x hx
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx100 : 100 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  dsimp only
  set R := ⌈x ^ (16 * γ)⌉₊
  set L₁ := ⌈x ^ (3 * γ)⌉₊
  intro w hwpos hsq hsupp hcard hdisj
  set Qall := dyadicPrimes x H₀ γ
  let K : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  let Qj : ℕ → ℝ := fun j => (2 : ℝ) ^ j * x ^ (H₀ * γ)
  let Jset : Finset ℕ := (Finset.range K).filter (fun j => Qj j ≤ x ^ (1 - γ))
  have hex_j : ∀ j ∈ Jset, ∃ Ej : Finset ℕ,
      Ej ⊆ ((Finset.range (⌊2 * Qj j⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Qj j < (q : ℝ)) ∧
      (Ej.card : ℝ) ≤ C_short * Qj j * x ^ (-(4 * γ)) ∧
      ∀ q ∈ ((Finset.range (⌊2 * Qj j⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Qj j < (q : ℝ)) \ Ej,
        ∀ t : Finset (Fin R), R ≤ t.card + ⌊x ^ (γ / 2)⌋₊ →
          ∀ g : (ZMod q)ˣ, ∃ u ⊆ t, ∏ i ∈ u, modLabelUnit q (w i) = g := by
    intro j hj
    have hQlo : x ^ (H₀ * γ) ≤ Qj j := by
      dsimp only [Qj]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hxpos.le (H₀ * γ))
      rwa [one_mul] at h2
    exact hcor x hx1 (Qj j) hQlo (Finset.mem_filter.mp hj).2 w hwpos hsq hsupp hcard hdisj
  let E_of : ℕ → Finset ℕ := fun j => if hj : j ∈ Jset then (hex_j j hj).choose else ∅
  set E_all : Finset ℕ := (Jset.biUnion E_of) ∩ Qall
  refine ⟨E_all, Finset.inter_subset_right, ?_, ?_⟩
  · have hE_sub : E_all ⊆ Jset.biUnion E_of := Finset.inter_subset_left
    have hsum_j : ∀ j ∈ Jset, (∑ q ∈ E_of j, ((q : ℝ))⁻¹) ≤ C_short * x ^ (-(4 * γ)) := by
      intro j hj
      have hspec := (hex_j j hj).choose_spec
      have hEj_eq : E_of j = (hex_j j hj).choose := dif_pos hj
      rw [hEj_eq]
      have hQj_pos : 0 < Qj j := by dsimp only [Qj]; positivity
      calc ∑ q ∈ (hex_j j hj).choose, ((q : ℝ))⁻¹
          ≤ ∑ _q ∈ (hex_j j hj).choose, (Qj j)⁻¹ := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqgt : Qj j < (q : ℝ) := (Finset.mem_filter.mp (hspec.1 hq)).2
            exact inv_anti₀ hQj_pos hqgt.le
        _ = ((hex_j j hj).choose.card : ℝ) * (Qj j)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_short * Qj j * x ^ (-(4 * γ))) * (Qj j)⁻¹ :=
            mul_le_mul_of_nonneg_right hspec.2.1 (by positivity)
        _ = C_short * x ^ (-(4 * γ)) := by field_simp [hQj_pos.ne']
    have hJ_card : (Jset.card : ℝ) ≤ 3 * Real.log x := by
      have hc1 : Jset.card ≤ K := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have h2pow : (2 : ℕ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
        Nat.pow_log_le_self 2 (by have : 100 ≤ ⌊x⌋₊ := Nat.le_floor hx100; omega)
      have h2R : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x :=
        (by exact_mod_cast h2pow : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxpos.le)
      have hlog := Real.log_le_log (by positivity) h2R
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hlogx : 1 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
        rwa [Real.log_exp] at this
      have hK_le : (K : ℝ) ≤ 3 * Real.log x := by
        dsimp only [K]; push_cast
        nlinarith only [hlog, hlog2, hlogx, Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊x⌋₊)]
      exact (by exact_mod_cast hc1 : (Jset.card : ℝ) ≤ (K : ℝ)).trans hK_le
    have hbi_sum : (∑ q ∈ Jset.biUnion E_of, ((q : ℝ))⁻¹) ≤ ∑ j ∈ Jset, ∑ q ∈ E_of j, ((q : ℝ))⁻¹ := by
      induction Jset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := E_of a) (s₂ := s.biUnion E_of) (f := fun q => ((q : ℝ))⁻¹)
        have hnn : 0 ≤ ∑ q ∈ E_of a ∩ s.biUnion E_of, ((q : ℝ))⁻¹ :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith only [hu, hnn, ih]
    calc ∑ q ∈ E_all, ((q : ℝ))⁻¹
        ≤ ∑ q ∈ Jset.biUnion E_of, ((q : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Jset, ∑ q ∈ E_of j, ((q : ℝ))⁻¹ := hbi_sum
      _ ≤ ∑ _j ∈ Jset, (C_short * x ^ (-(4 * γ))) := Finset.sum_le_sum hsum_j
      _ = (Jset.card : ℝ) * (C_short * x ^ (-(4 * γ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * Real.log x) * (C_short * x ^ (-(4 * γ))) :=
          mul_le_mul_of_nonneg_right hJ_card (by positivity)
      _ = 3 * C_short * x ^ (-(4 * γ)) * Real.log x := by ring
  · intro q hq t ht g
    obtain ⟨hqQ, hqnot⟩ := Finset.mem_sdiff.mp hq
    have hq_pr : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hqQ).1).2
    have hq_gt : x ^ (H₀ * γ) < (q : ℝ) := (Finset.mem_filter.mp hqQ).2
    have hq_le : (q : ℝ) ≤ x ^ (1 - γ) := by
      have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqQ).1).1
      exact (Nat.cast_le.mpr (by omega : q ≤ ⌊x ^ (1 - γ)⌋₊)).trans (Nat.floor_le (by positivity))
    set ratio : ℝ := (q : ℝ) / x ^ (H₀ * γ)
    have hratio_gt1 : 1 < ratio := (one_lt_div (Real.rpow_pos_of_pos hxpos _)).mpr hq_gt
    have hfl_ge1 : 1 ≤ ⌊ratio⌋₊ := Nat.le_floor (by simpa using hratio_gt1.le)
    set j : ℕ := Nat.log 2 ⌊ratio⌋₊
    have h2j_le : (2 : ℝ) ^ j ≤ ratio := by
      have h1 : 2 ^ j ≤ ⌊ratio⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (by exact_mod_cast h1 : (2 : ℝ) ^ j ≤ (⌊ratio⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hratio_lt : ratio < (2 : ℝ) ^ (j + 1) := by
      have h1 : ⌊ratio⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊ratio⌋₊
      have h2 : (⌊ratio⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h1
      linarith only [Nat.lt_floor_add_one ratio, h2]
    have hQj_le_q : Qj j ≤ (q : ℝ) := by
      dsimp only [Qj]
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)] at h2j_le
    have hq_lt_2Qj : (q : ℝ) < 2 * Qj j := by
      dsimp only [Qj]
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hxpos _)] at hratio_lt
      calc (q : ℝ) < (2 : ℝ) ^ (j + 1) * x ^ (H₀ * γ) := hratio_lt
        _ = 2 * ((2 : ℝ) ^ j * x ^ (H₀ * γ)) := by rw [pow_succ]; ring
    have hex_j_cov : ∃ j₀ ∈ Jset, Qj j₀ < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Qj j₀ := by
      have hfl_le_x : ⌊ratio⌋₊ ≤ ⌊x⌋₊ := by
        refine Nat.floor_mono ?_
        have hq_le_x : (q : ℝ) ≤ x := hq_le.trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ0] : 1 - γ ≤ 1)).trans
            (by rw [Real.rpow_one]))
        have hden_ge1 : (1 : ℝ) ≤ x ^ (H₀ * γ) := Real.one_le_rpow (by linarith only [hx100]) (by positivity)
        exact (div_le_self (Nat.cast_nonneg q) hden_ge1).trans hq_le_x
      have hj_lt_K : j < K := by dsimp only [K, j]; exact Nat.lt_succ_of_le (Nat.log_mono_right hfl_le_x)
      by_cases hlt : Qj j < (q : ℝ)
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_K, hQj_le_q.trans hq_le⟩,
          hlt, hq_lt_2Qj.le⟩
      · have heq : Qj j = (q : ℝ) := le_antisymm hQj_le_q (not_lt.mp hlt)
        have hj_pos : 1 ≤ j := by
          by_contra hj0
          have hj_eq0 : j = 0 := by omega
          rw [hj_eq0] at heq; dsimp only [Qj] at heq; rw [pow_zero, one_mul] at heq
          linarith only [hq_gt, heq]
        have hj1_lt : j - 1 < K := by omega
        have hQj1_eq : 2 * Qj (j - 1) = Qj j := by
          dsimp only [Qj]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj_pos]
        have hQj1_lt : Qj (j - 1) < (q : ℝ) := by
          have hpos : 0 < Qj (j - 1) := by dsimp only [Qj]; positivity
          linarith only [hQj1_eq, heq, hpos]
        exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hQj1_lt.le.trans hq_le⟩,
          hQj1_lt, by linarith only [hQj1_eq, heq]⟩
    obtain ⟨j₀, hj₀, hgt, hle⟩ := hex_j_cov
    have hq_Wj : q ∈ ((Finset.range (⌊2 * Qj j₀⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Qj j₀ < (q : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hle)), hq_pr⟩, hgt⟩
    have hq_not_Ej : q ∉ (hex_j j₀ hj₀).choose := by
      intro hmem
      apply hqnot
      refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j₀, hj₀, ?_⟩, hqQ⟩
      dsimp only [E_of]; rw [dif_pos hj₀]; exact hmem
    exact (hex_j j₀ hj₀).choose_spec.2.2 q (Finset.mem_sdiff.mpr ⟨hq_Wj, hq_not_Ej⟩) t ht g

/-! ### Part 3: Probabilistic existence of a good pair draw -/

/-- Sorted list of prime divisors of `bigPart x H₀ γ p` (increasing order). -/
def bigPrimeList (x H₀ γ : ℝ) (p : ℕ) : List ℕ :=
  (bigPart x H₀ γ p).primeFactors.sort (· ≤ ·)

lemma bigPrimeList_nodup (x H₀ γ : ℝ) (p : ℕ) : (bigPrimeList x H₀ γ p).Nodup :=
  Finset.sort_nodup _ _

lemma mem_bigPrimeList_iff (x H₀ γ : ℝ) (p q : ℕ) :
    q ∈ bigPrimeList x H₀ γ p ↔ q ∈ (bigPart x H₀ γ p).primeFactors :=
  Finset.mem_sort _

lemma bigPrimeList_length (x H₀ γ : ℝ) (p : ℕ) :
    (bigPrimeList x H₀ γ p).length = (bigPart x H₀ γ p).primeFactors.card :=
  Finset.length_sort _

/-- Number of prime factors of `bigPart x H₀ γ p` is at most `⌈2 / (H₀ * γ)⌉₊`. -/
lemma bigPrimeList_length_le {x H₀ γ : ℝ} {L p : ℕ}
    (hx100 : 100 ≤ x) (hH₀γ : 0 < H₀ * γ) (hL : 0 < L)
    (hLQ : (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x)
    (hsq : Squarefree (bigPart x H₀ γ p))
    (hgt : ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ)) :
    (bigPrimeList x H₀ γ p).length ≤ ⌈2 / (H₀ * γ)⌉₊ := by
  rw [bigPrimeList_length]
  set Q := bigPart x H₀ γ p
  have hxpos : 0 < x := by linarith only [hx100]
  have hQ_le : (Q : ℝ) ≤ 2 * x := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith only [hLQ, hL1, Nat.cast_nonneg (α := ℝ) Q]
  have hpow_le : (x ^ (H₀ * γ)) ^ Q.primeFactors.card ≤ 2 * x := by
    have hprod_eq : (∏ q ∈ Q.primeFactors, q) = Q := Nat.prod_primeFactors_of_squarefree hsq
    calc (x ^ (H₀ * γ)) ^ Q.primeFactors.card
        = ∏ _q ∈ Q.primeFactors, x ^ (H₀ * γ) := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ Q.primeFactors, (q : ℝ) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => (hgt q hq).le
      _ = (Q : ℝ) := by rw [← Nat.cast_prod, hprod_eq]
      _ ≤ 2 * x := hQ_le
  have h2x_lt : 2 * x < x ^ (2 : ℕ) := by nlinarith only [hx100]
  have hlog := Real.log_lt_log (by positivity) (hpow_le.trans_lt h2x_lt)
  rw [Real.log_pow, Real.log_rpow hxpos, Real.log_pow] at hlog
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have h1 : (Q.primeFactors.card : ℝ) * (H₀ * γ) < 2 := by
    have h2 : ((Q.primeFactors.card : ℝ) * (H₀ * γ)) * Real.log x < 2 * Real.log x := by
      push_cast at hlog; linarith only [hlog]
    exact lt_of_mul_lt_mul_right h2 hlogx.le
  have h2 : (Q.primeFactors.card : ℝ) ≤ (⌈2 / (H₀ * γ)⌉₊ : ℝ) :=
    ((le_div_iff₀ hH₀γ).mpr h1.le).trans (Nat.le_ceil _)
  exact_mod_cast h2

/-- Flattening a tuple `ω : Fin s → ℕ × ℕ` into `2 * s` draws `Fin (2 * s) → ℕ`. -/
def flatDraw {s : ℕ} (ω : Fin s → ℕ × ℕ) (idx : Fin (2 * s)) : ℕ :=
  if idx.1 % 2 = 0 then (ω ⟨idx.1 / 2, by omega⟩).1 else (ω ⟨idx.1 / 2, by omega⟩).2

/-- Prime at lexicographic position `(idx, j)` of `ω`, or `0` if `j ≥ (bigPrimeList ...).length`. -/
def posPrime {s b_star : ℕ} (x H₀ γ : ℝ) (ω : Fin s → ℕ × ℕ) (idx : Fin (2 * s)) (j : Fin b_star) : ℕ :=
  (bigPrimeList x H₀ γ (flatDraw ω idx)).getD j.1 0

/-- Linear index `idx * b_star + j` in `Fin (2 * s * b_star)`. -/
def lexIdx {s b_star : ℕ} (idx : Fin (2 * s)) (j : Fin b_star) : Fin (2 * s * b_star) :=
  ⟨idx.1 * b_star + j.1, by
    have h1 : idx.1 + 1 ≤ 2 * s := idx.2
    have h2 : (idx.1 + 1) * b_star ≤ 2 * s * b_star := Nat.mul_le_mul_right b_star h1
    nlinarith [j.2]⟩

lemma lexIdx_inj {s b_star : ℕ} {i₁ i₂ : Fin (2 * s)} {j₁ j₂ : Fin b_star}
    (h : lexIdx i₁ j₁ = lexIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.1 * b_star + j₁.1 = i₂.1 * b_star + j₂.1 := congrArg Fin.val h
  have hb : 0 < b_star := Nat.pos_of_ne_zero (by have := j₁.2; omega)
  have hq : i₁.1 = i₂.1 := by
    have h1 := congrArg (· / b_star) hv
    rw [mul_comm i₁.1 b_star, mul_comm i₂.1 b_star, Nat.mul_add_div hb, Nat.mul_add_div hb,
      Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2] at h1
    omega
  have hr : j₁.1 = j₂.1 := by rw [hq] at hv; omega
  exact ⟨Fin.ext hq, Fin.ext hr⟩

/-- Preceding modulus `M'(ω, idx, j) = M * (∏_{u < idx} bigPart(draw u)) * (∏_{r < j} q_r)`. -/
def prefixMod {s b_star : ℕ} (x H₀ γ : ℝ) (M : ℕ) (ω : Fin s → ℕ × ℕ)
    (idx : Fin (2 * s)) (j : Fin b_star) : ℕ :=
  M * (∏ u ∈ (Finset.univ : Finset (Fin (2 * s))).filter (fun u => u.1 < idx.1),
        bigPart x H₀ γ (flatDraw ω u)) *
      (∏ r ∈ (Finset.univ : Finset (Fin b_star)).filter (fun r => r.1 < j.1),
        (bigPrimeList x H₀ γ (flatDraw ω idx)).getD r.1 1)

private lemma harmonic_inv_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hlog_step : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [Real.log_div hk_pos.ne' (by positivity)]; ring
      rw [hdiv]
      have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
      have hsub_eq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      linarith only [hle, hsub_eq]
    linarith only [ih, hlog_step]

/-- Helper: harmonic sum over `dyadicPrimes` is at most `2 * log x`. -/
lemma dyadicPrimes_recip_sum_le {x H₀ γ : ℝ} (hx100 : 100 ≤ x) (hγ0 : 0 < γ) :
    (∑ q ∈ dyadicPrimes x H₀ γ, ((q : ℝ))⁻¹) ≤ 2 * Real.log x := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hsub : dyadicPrimes x H₀ γ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro q hq
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    have hq_pr := h1.2
    have hr := Finset.mem_range.mp h1.1
    have hle_x : ⌊x ^ (1 - γ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ0] : 1 - γ ≤ 1)).trans
        (by rw [Real.rpow_one]))
    exact Finset.mem_Icc.mpr ⟨hq_pr.one_lt.le, by omega⟩
  have hharm : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ))⁻¹) ≤ Real.log (⌊x⌋₊ : ℝ) + 1 :=
    harmonic_inv_le ⌊x⌋₊ (Nat.le_floor (by norm_num; linarith only [hx100]))
  have hlog_fl : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.le_floor (by norm_num; linarith only [hx100])))
      (Nat.floor_le hxpos.le)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at this
  calc ∑ q ∈ dyadicPrimes x H₀ γ, ((q : ℝ))⁻¹
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ Real.log (⌊x⌋₊ : ℝ) + 1 := hharm
    _ ≤ 2 * Real.log x := by linarith only [hlog_fl, hlogx_ge1]

/-- Helper: counting bad tuples in `Ω = (S × S)^s` via fiberwise sum over the other `2 s - 1`
coordinates of `Fin (2 * s) → ℕ`. Every fiber `ω₀` satisfies `flatDraw ω₀ u ∈ S` for `u ≠ idx`. -/
lemma card_pi_bad_draw {s : ℕ} (S : Finset ℕ) (idx : Fin (2 * s))
    (P : (Fin s → ℕ × ℕ) → Prop) (M_bd : ℝ)
    [DecidablePred P]
    [∀ ω₀ : Fin s → ℕ × ℕ, DecidablePred (fun p =>
      P (fun i =>
        if i.1 = idx.1 / 2 then
          if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p)
        else ω₀ i))]
    (hfib : ∀ (ω₀ : Fin s → ℕ × ℕ),
      (∀ u : Fin (2 * s), u ≠ idx → flatDraw ω₀ u ∈ S) →
      ((S.filter (fun p =>
        P (fun i =>
          if i.1 = idx.1 / 2 then
            if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p)
          else ω₀ i))).card : ℝ) ≤ M_bd) :
    (((Fintype.piFinset (fun _ : Fin s => S ×ˢ S)).filter P).card : ℝ) ≤
      M_bd * (S.card : ℝ) ^ (2 * s - 1) := by
  set Ω := Fintype.piFinset (fun _ : Fin s => S ×ˢ S)
  let toFlat : (Fin s → ℕ × ℕ) → (Fin (2 * s) → ℕ) := flatDraw
  let fromFlat : (Fin (2 * s) → ℕ) → (Fin s → ℕ × ℕ) := fun f i =>
    (f ⟨2 * i.1, by omega⟩, f ⟨2 * i.1 + 1, by omega⟩)
  have hleft : ∀ ω, fromFlat (toFlat ω) = ω := fun ω => by
    ext i
    · dsimp only [fromFlat, toFlat, flatDraw]
      have hm : (2 * i.1) % 2 = 0 := by omega
      have hd : (2 * i.1) / 2 = i.1 := by omega
      simp only [hm, ↓reduceIte]
      exact congrArg (fun j : Fin s => (ω j).1) (Fin.ext hd)
    · dsimp only [fromFlat, toFlat, flatDraw]
      have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hd : (2 * i.1 + 1) / 2 = i.1 := by omega
      simp only [hm, ↓reduceIte]
      exact congrArg (fun j : Fin s => (ω j).2) (Fin.ext hd)
  have hright : ∀ f, toFlat (fromFlat f) = f := fun f => by
    ext k
    have hk := k.2
    dsimp only [toFlat, fromFlat, flatDraw]
    split_ifs with h0
    · exact congrArg f (Fin.ext (by dsimp only; omega))
    · exact congrArg f (Fin.ext (by dsimp only; omega))
  let restIdx := (Finset.univ : Finset (Fin (2 * s))).erase idx
  let Ωrest := Fintype.piFinset (fun _ : restIdx => S)
  let merge : (restIdx → ℕ) → ℕ → (Fin (2 * s) → ℕ) := fun g p k =>
    if hk : k = idx then p else g ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  let split : (Fin s → ℕ × ℕ) → (restIdx → ℕ) × ℕ := fun ω =>
    (fun r => flatDraw ω r.1, flatDraw ω idx)
  have hsplit_inj : Function.Injective split := by
    intro ω₁ ω₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hflat : toFlat ω₁ = toFlat ω₂ := by
      ext k
      by_cases hk : k = idx
      · subst hk; exact h2
      · exact congrFun h1 ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    rw [← hleft ω₁, ← hleft ω₂, hflat]
  let target : Finset ((restIdx → ℕ) × ℕ) :=
    Ωrest.sigma (fun g => S.filter (fun p => P (fromFlat (merge g p)))) |>.map
      ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; simp_all⟩
  have hmaps : ∀ ω ∈ Ω.filter P, split ω ∈ target := by
    intro ω hω
    obtain ⟨hωΩ, hP⟩ := Finset.mem_filter.mp hω
    have hω_mem : ∀ k : Fin (2 * s), flatDraw ω k ∈ S := fun k => by
      have hm := Finset.mem_product.mp (Fintype.mem_piFinset.mp hωΩ ⟨k.1 / 2, by omega⟩)
      dsimp only [flatDraw]; split_ifs; exact hm.1; exact hm.2
    have hmerge_eq : fromFlat (merge (split ω).1 (split ω).2) = ω := by
      have hm : merge (split ω).1 (split ω).2 = toFlat ω := by
        ext k; dsimp only [merge, split, toFlat]
        split_ifs with hk; subst hk; rfl; rfl
      rw [hm, hleft]
    refine Finset.mem_map.mpr ⟨⟨(split ω).1, (split ω).2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Fintype.mem_piFinset.mpr fun r => hω_mem r.1
    · exact Finset.mem_filter.mpr ⟨hω_mem idx, hmerge_eq.symm ▸ hP⟩
  have hcard_le : (Ω.filter P).card ≤ target.card :=
    Finset.card_le_card_of_injOn split hmaps fun a _ b _ h => hsplit_inj h
  have htarget_card : (target.card : ℝ) =
      ∑ g ∈ Ωrest, ((S.filter (fun p => P (fromFlat (merge g p)))).card : ℝ) := by
    dsimp only [target]
    rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  have hrest_card : (Ωrest.card : ℝ) = (S.card : ℝ) ^ (2 * s - 1) := by
    dsimp only [Ωrest, restIdx]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hfib_g : ∀ g ∈ Ωrest, ((S.filter (fun p => P (fromFlat (merge g p)))).card : ℝ) ≤ M_bd := by
    intro g hg
    let ω₀ : Fin s → ℕ × ℕ := fromFlat (merge g 0)
    have hω₀_mem : ∀ u : Fin (2 * s), u ≠ idx → flatDraw ω₀ u ∈ S := fun u hu => by
      have heq : flatDraw ω₀ u = g ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩ := by
        change (toFlat (fromFlat (merge g 0))) u = _
        rw [hright]; dsimp only [merge]; rw [dif_neg hu]
      rw [heq]; exact Fintype.mem_piFinset.mp hg ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩
    have heq_f : ∀ p : ℕ, fromFlat (merge g p) =
        (fun i : Fin s =>
          if i.1 = idx.1 / 2 then
            if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p)
          else ω₀ i) := by
      intro p
      ext i
      · have hi2 := i.2; have hidx2 := idx.2
        dsimp only [fromFlat, merge, ω₀]
        by_cases hi : i.1 = idx.1 / 2
        · simp only [hi, ↓reduceIte]
          by_cases hev : idx.1 % 2 = 0
          · simp only [hev, ↓reduceIte]
            have h1 : (⟨2 * (idx.1 / 2), by omega⟩ : Fin (2 * s)) = idx := Fin.ext (by dsimp only; omega)
            rw [dif_pos h1]
          · simp only [hev, ↓reduceIte]
            have h1 : (⟨2 * (idx.1 / 2), by omega⟩ : Fin (2 * s)) ≠ idx := fun h => hev (by
              have := congrArg Fin.val h; dsimp only at this; omega)
            rw [dif_neg h1, dif_neg h1]
        · simp only [hi, ↓reduceIte]
          have h1 : (⟨2 * i.1, by omega⟩ : Fin (2 * s)) ≠ idx := fun h => hi (by
            have := congrArg Fin.val h; dsimp only at this; omega)
          rw [dif_neg h1, dif_neg h1]
      · have hi2 := i.2; have hidx2 := idx.2
        dsimp only [fromFlat, merge, ω₀]
        by_cases hi : i.1 = idx.1 / 2
        · simp only [hi, ↓reduceIte]
          by_cases hev : idx.1 % 2 = 0
          · simp only [hev, ↓reduceIte]
            have h1 : (⟨2 * (idx.1 / 2) + 1, by omega⟩ : Fin (2 * s)) ≠ idx := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            rw [dif_neg h1, dif_neg h1]
          · simp only [hev, ↓reduceIte]
            have h1 : (⟨2 * (idx.1 / 2) + 1, by omega⟩ : Fin (2 * s)) = idx := Fin.ext (by dsimp only; omega)
            rw [dif_pos h1]
        · simp only [hi, ↓reduceIte]
          have h1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * s)) ≠ idx := fun h => hi (by
            have := congrArg Fin.val h; dsimp only at this; omega)
          rw [dif_neg h1, dif_neg h1]
    have hfilt_eq : S.filter (fun p => P (fromFlat (merge g p))) =
        S.filter (fun p => P (fun i =>
          if i.1 = idx.1 / 2 then
            if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p)
          else ω₀ i)) := by
      ext p; simp only [Finset.mem_filter, heq_f p]
    rw [hfilt_eq]
    exact hfib ω₀ hω₀_mem
  calc ((Ω.filter P).card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ g ∈ Ωrest, ((S.filter (fun p => P (fromFlat (merge g p)))).card : ℝ) := htarget_card
    _ ≤ ∑ _g ∈ Ωrest, M_bd := Finset.sum_le_sum hfib_g
    _ = (Ωrest.card : ℝ) * M_bd := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = M_bd * (S.card : ℝ) ^ (2 * s - 1) := by rw [hrest_card, mul_comm]

/-- Helper: updating coordinate `idx` of `ω₀` to `p` leaves all other draws unchanged. -/
lemma flatDraw_update {s : ℕ} (ω₀ : Fin s → ℕ × ℕ) (idx : Fin (2 * s)) (p : ℕ) :
    let ω' : Fin s → ℕ × ℕ := fun i =>
      if i.1 = idx.1 / 2 then
        if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p)
      else ω₀ i
    flatDraw ω' idx = p ∧ ∀ u : Fin (2 * s), u ≠ idx → flatDraw ω' u = flatDraw ω₀ u := by
  intro ω'
  refine ⟨?_, ?_⟩
  · dsimp only [flatDraw, ω']
    by_cases h0 : idx.1 % 2 = 0 <;> simp [h0]
  · intro u hu
    dsimp only [flatDraw, ω']
    by_cases hpair : u.1 / 2 = idx.1 / 2
    · simp only [hpair, ↓reduceIte]
      by_cases hu0 : u.1 % 2 = 0
      · have hi0 : idx.1 % 2 ≠ 0 := fun h => hu (Fin.ext (by omega))
        simp [hu0, hi0]
      · have hi0 : idx.1 % 2 = 0 := by omega
        simp [hu0, hi0]
    · simp only [hpair, ↓reduceIte]

/-- Standalone row-fiber bad-draw bound for `exists_good_pair_draws`, keeping Lean's heartbeat
budget small by isolating `AstraShunia.bad_prefix_bound` + `dyadic_bad_reciprocal_sum`. -/
private lemma row_fiber_bad_bound
    {x γ H₀ C_dyad : ℝ} {L M t s : ℕ}
    (hx100 : 100 ≤ x) (hγ0 : 0 < γ) (hCdyad : 0 < C_dyad)
    (hxγ_ge2000 : 2000 ≤ x ^ γ)
    (hL : 0 < L) (hM : 0 < M)
    (S : Finset ℕ)
    (hS_mem : ∀ p ∈ S,
      p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L] ∧
      Squarefree (bigPart x H₀ γ p) ∧
      Nat.Coprime L (bigPart x H₀ γ p) ∧
      (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
      ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ))
    (block : Fin (2 * s * ⌈2 / (H₀ * γ)⌉₊) → Fin ⌈x ^ (16 * γ)⌉₊ → Finset ℕ)
    (hblk_mem : ∀ pos i, ∀ ℓ ∈ block pos i, ℓ.Prime ∧ x / 2 < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x ∧ Nat.Coprime ℓ M)
    (hblk_card : ∀ pos i, (block pos i).card = ⌈x ^ (3 * γ)⌉₊)
    (hblk_disj : ∀ pos i₁ i₂, i₁ ≠ i₂ → Disjoint (block pos i₁) (block pos i₂))
    (hdyad :
      ∀ w : Fin ⌈x ^ (16 * γ)⌉₊ → ℚ,
        (∀ i, 0 < w i ∧ w i ≠ 1) →
        (∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den) →
        (∀ i, ∀ ℓ ∈ ratSupp (w i), x / 2 < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x) →
        (∀ i, (ratSupp (w i)).card ≤ ⌈x ^ (3 * γ)⌉₊) →
        (∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j))) →
        ∃ E_all ⊆ dyadicPrimes x H₀ γ,
          (∑ q ∈ E_all, ((q : ℝ))⁻¹) ≤ C_dyad * x ^ (-(4 * γ)) * Real.log x ∧
          ∀ q ∈ dyadicPrimes x H₀ γ \ E_all,
            ∀ t_ret : Finset (Fin ⌈x ^ (16 * γ)⌉₊), ⌈x ^ (16 * γ)⌉₊ ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
              ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret, ∏ i ∈ u, modLabelUnit q (w i) = g)
    (hpig_all : ∀ ω ∈ Fintype.piFinset (fun _ : Fin s => S ×ˢ S),
      ∀ (idx : Fin (2 * s)) (j : Fin ⌈2 / (H₀ * γ)⌉₊),
        (⌈x ^ (3 * γ)⌉₊ + 1) * prefixMod x H₀ γ M ω idx j < 2 ^ ⌈x ^ (3 * γ)⌉₊)
    (idx : Fin (2 * s)) (j : Fin ⌈2 / (H₀ * γ)⌉₊)
    (ω₀ : Fin s → ℕ × ℕ)
    (hω₀ : ∀ u : Fin (2 * s), u ≠ idx → flatDraw ω₀ u ∈ S) :
    let R := ⌈x ^ (16 * γ)⌉₊
    let b_star := ⌈2 / (H₀ * γ)⌉₊
    ((S.filter (fun p =>
      let ω := fun i : Fin s =>
        if i.1 = idx.1 / 2 then if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i
      j.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length ∧
      let q := posPrime x H₀ γ ω idx j
      let M' := prefixMod x H₀ γ M ω idx j
      ¬ ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
          ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
            ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) M') = g)).card : ℝ) ≤
      (6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x) := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  let R := ⌈x ^ (16 * γ)⌉₊
  let L₁ := ⌈x ^ (3 * γ)⌉₊
  let b_star := ⌈2 / (H₀ * γ)⌉₊
  let Ω := Fintype.piFinset (fun _ : Fin s => S ×ˢ S)
  let Qall := dyadicPrimes x H₀ γ
  by_cases hQne : Qall.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hQne
    let Qtype := {q : ℕ // q ∈ Qall}
    let q0 : Qtype := ⟨q₀, hq₀⟩
    let M_prev : ℕ := M * ∏ u ∈ (Finset.univ : Finset (Fin (2 * s))).filter (fun u => u.1 < idx.1),
      bigPart x H₀ γ (flatDraw ω₀ u)
    let M'of : (Fin j.1 → Qtype) → ℕ := fun a => M_prev * ∏ r : Fin j.1, (a r).1
    have hx1γ_lt : x ^ (1 - γ) < x / 2 := by
      have h2 : (2 : ℝ) < x ^ γ := by linarith only [hxγ_ge2000]
      have h1 : 2 * x ^ (1 - γ) < x ^ γ * x ^ (1 - γ) :=
        mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hxpos _)
      rw [← Real.rpow_add hxpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one] at h1
      linarith only [h1]
    have hM'_cop : ∀ (a : Fin j.1 → Qtype) (i : Fin R),
        ∀ ℓ ∈ block (lexIdx idx j) i, Nat.Coprime ℓ (M'of a) := by
      intro a i ℓ hℓ
      have hℓm := hblk_mem (lexIdx idx j) i ℓ hℓ
      have hcop_prev : Nat.Coprime ℓ M_prev := by
        refine hℓm.2.2.2.mul_right (Nat.Coprime.prod_right fun u hu => ?_)
        have hu_ne : u ≠ idx := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hu).2
        have huS : flatDraw ω₀ u ∈ S := hω₀ u hu_ne
        refine hℓm.1.coprime_iff_not_dvd.mpr fun hd => ?_
        have hℓ_mem : ℓ ∈ (bigPart x H₀ γ (flatDraw ω₀ u)).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hℓm.1, hd, (hS_mem _ huS).2.2.2.2.1.ne_zero⟩
        have hle := ((hS_mem _ huS).2.2.2.2.2.2.2 ℓ hℓ_mem).2
        linarith only [hℓm.2.1, hx1γ_lt, hle]
      refine hcop_prev.mul_right (Nat.Coprime.prod_right fun r _ => ?_)
      have hq_mem := (a r).2
      have hq_pr : (a r).1.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq_mem).1).2
      have hq_le : ((a r).1 : ℝ) ≤ x ^ (1 - γ) := by
        have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq_mem).1).1
        exact (Nat.cast_le.mpr (by omega : (a r).1 ≤ ⌊x ^ (1 - γ)⌋₊)).trans (Nat.floor_le (by positivity))
      refine (Nat.coprime_primes hℓm.1 hq_pr).mpr fun hEq => ?_
      rw [hEq] at hℓm; linarith only [hℓm.2.1, hx1γ_lt, hq_le]
    have hM'_pos : ∀ a : Fin j.1 → Qtype, 0 < M'of a := fun a => by
      refine Nat.mul_pos (Nat.mul_pos hM (Finset.prod_pos fun u hu => ?_)) (Finset.prod_pos fun r _ => ?_)
      · have hu_ne : u ≠ idx := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hu).2
        exact Nat.pos_of_ne_zero (hS_mem _ (hω₀ u hu_ne)).2.2.2.2.1.ne_zero
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (a r).2).1).2.pos
    have hex_Ea : ∀ a : Fin j.1 → Qtype, (L₁ + 1) * M'of a < 2 ^ L₁ →
        ∃ E_a ⊆ Qall,
          (∑ q ∈ E_a, ((q : ℝ))⁻¹) ≤ C_dyad * x ^ (-(4 * γ)) * Real.log x ∧
          ∀ q ∈ Qall \ E_a, ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
            ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
              ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) (M'of a)) = g := by
      intro a hpig
      have hrat : ∀ i : Fin R,
          let w := blockRatio (block (lexIdx idx j) i) (M'of a)
          0 < w ∧ w ≠ 1 ∧ Squarefree w.num.natAbs ∧ Squarefree w.den ∧
          ratSupp w ⊆ block (lexIdx idx j) i := by
        intro i
        have hspec := chooseBlockPair_spec
          (fun ℓ hℓ => (hblk_mem (lexIdx idx j) i ℓ hℓ).1) (hblk_card (lexIdx idx j) i)
          (hM'_pos a) (hM'_cop a i) hpig
        have hpr := rat_ratio_props
          (fun ℓ hℓ => (hblk_mem (lexIdx idx j) i ℓ (hspec.1 hℓ)).1)
          (fun ℓ hℓ => (hblk_mem (lexIdx idx j) i ℓ (hspec.2.1 hℓ)).1)
          hspec.2.2.1 hspec.2.2.2.1
        exact ⟨hpr.1, hpr.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1,
          hpr.2.2.2.2.2.2.symm ▸ Finset.union_subset hspec.1 hspec.2.1⟩
      exact hdyad (fun i => blockRatio (block (lexIdx idx j) i) (M'of a))
        (fun i => ⟨(hrat i).1, (hrat i).2.1⟩)
        (fun i => ⟨(hrat i).2.2.1, (hrat i).2.2.2.1⟩)
        (fun i ℓ hℓ => ⟨(hblk_mem (lexIdx idx j) i ℓ ((hrat i).2.2.2.2 hℓ)).2.1,
          (hblk_mem (lexIdx idx j) i ℓ ((hrat i).2.2.2.2 hℓ)).2.2.1⟩)
        (fun i => (Finset.card_le_card (hrat i).2.2.2.2).trans (hblk_card (lexIdx idx j) i).le)
        (fun i₁ i₂ hne => (hblk_disj (lexIdx idx j) i₁ i₂ hne).mono (hrat i₁).2.2.2.2 (hrat i₂).2.2.2.2)
    let bad : (Fin j.1 → Qtype) → Finset Qtype := fun a =>
      if h : (L₁ + 1) * M'of a < 2 ^ L₁ then
        Finset.univ.filter (fun q : Qtype => q.1 ∈ (hex_Ea a h).choose)
      else ∅
    have hbad_sum : ∀ a : Fin j.1 → Qtype, ∑ q ∈ bad a, ((q.1 : ℝ))⁻¹ ≤ C_dyad * x ^ (-(4 * γ)) * Real.log x := by
      intro a
      dsimp only [bad]
      split_ifs with h
      · have hsub : (Finset.univ.filter (fun q : Qtype => q.1 ∈ (hex_Ea a h).choose)).image Subtype.val ⊆
            (hex_Ea a h).choose := fun q hq => by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
          exact (Finset.mem_filter.mp hr).2
        calc ∑ q ∈ Finset.univ.filter (fun q : Qtype => q.1 ∈ (hex_Ea a h).choose), ((q.1 : ℝ))⁻¹
            = ∑ q ∈ (Finset.univ.filter (fun q : Qtype => q.1 ∈ (hex_Ea a h).choose)).image Subtype.val, ((q : ℝ))⁻¹ :=
              (Finset.sum_image (f := fun q : ℕ => ((q : ℝ))⁻¹) fun _ _ _ _ hEq => Subtype.ext hEq).symm
          _ ≤ ∑ q ∈ (hex_Ea a h).choose, ((q : ℝ))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ C_dyad * x ^ (-(4 * γ)) * Real.log x := (hex_Ea a h).choose_spec.2.1
      · simp; have := Real.log_nonneg hx_ge1; positivity
    let initial : ℕ → Fin j.1 → Qtype := fun p r =>
      if h : (bigPrimeList x H₀ γ p).getD r.1 0 ∈ Qall then ⟨_, h⟩ else q0
    let last : ℕ → Qtype := fun p =>
      if h : (bigPrimeList x H₀ γ p).getD j.1 0 ∈ Qall then ⟨_, h⟩ else q0
    set S_bad := S.filter (fun p =>
      let ω := fun i : Fin s =>
        if i.1 = idx.1 / 2 then if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i
      j.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length ∧
      let q := posPrime x H₀ γ ω idx j
      let M' := prefixMod x H₀ γ M ω idx j
      ¬ ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
          ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
            ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) M') = g)
    have hbp := AstraShunia.bad_prefix_bound (Q := Qtype) (fun q => q.1)
      (fun q => (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2.pos) S_bad
      (X := ⌈2 * x⌉₊) (r := L) (t := t) (k := j.1) hL initial last bad hbad_sum fun p hp => by
        obtain ⟨hpS, hbad_p⟩ := Finset.mem_filter.mp hp
        let ω_p : Fin s → ℕ × ℕ := fun i =>
          if i.1 = idx.1 / 2 then if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i
        have hupd := flatDraw_update ω₀ idx p
        have hω_p_Ω : ω_p ∈ Ω := Fintype.mem_piFinset.mpr fun i => by
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · have h1 : (ω_p i).1 = flatDraw ω_p ⟨2 * i.1, by omega⟩ := by
              dsimp only [flatDraw]
              have hm : (2 * i.1) % 2 = 0 := by omega
              simp only [hm, ↓reduceIte]; exact congrArg (fun k : Fin s => (ω_p k).1) (Fin.ext (by dsimp only; omega))
            rw [h1]
            by_cases he : (⟨2 * i.1, by omega⟩ : Fin (2 * s)) = idx
            · rw [he, hupd.1]; exact hpS
            · rw [hupd.2 _ he]; exact hω₀ _ he
          · have h2 : (ω_p i).2 = flatDraw ω_p ⟨2 * i.1 + 1, by omega⟩ := by
              dsimp only [flatDraw]
              have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
              simp only [hm, ↓reduceIte]; exact congrArg (fun k : Fin s => (ω_p k).2) (Fin.ext (by dsimp only; omega))
            rw [h2]
            by_cases he : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * s)) = idx
            · rw [he, hupd.1]; exact hpS
            · rw [hupd.2 _ he]; exact hω₀ _ he
        have hm := hS_mem p hpS
        have hj_lt : j.1 < (bigPrimeList x H₀ γ p).length := by
          have := hbad_p.1; rwa [hupd.1] at this
        have hentry_mem : ∀ k : ℕ, (hk : k < (bigPrimeList x H₀ γ p).length) →
            (bigPrimeList x H₀ γ p).getD k 0 ∈ Qall ∧
            (bigPrimeList x H₀ γ p).getD k 0 ∈ (bigPart x H₀ γ p).primeFactors := fun k hk => by
          rw [List.getD_eq_getElem _ _ hk]
          have hpf := (mem_bigPrimeList_iff x H₀ γ p _).mp (List.getElem_mem hk)
          have hpr := Nat.prime_of_mem_primeFactors hpf
          have hbd := hm.2.2.2.2.2.2.2 _ hpf
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hbd.2)), hpr⟩, hbd.1⟩, hpf⟩
        have hinit_val : ∀ r : Fin j.1, (initial p r).1 = (bigPrimeList x H₀ γ p).getD r.1 0 := fun r => by
          dsimp only [initial]; rw [dif_pos (hentry_mem r.1 (lt_trans r.2 hj_lt)).1]
        have hlast_val : (last p).1 = posPrime x H₀ γ ω_p idx j := by
          dsimp only [last, posPrime]
          rw [hupd.1, dif_pos (hentry_mem j.1 hj_lt).1]
        have hD_dvd_Q : (∏ r : Fin j.1, (initial p r).1) * (last p).1 ∣ bigPart x H₀ γ p := by
          let f : Fin (j.1 + 1) → ℕ := fun k => (bigPrimeList x H₀ γ p)[k.1]'(by omega)
          have hfinj : Function.Injective f := fun k₁ k₂ hEq => by
            have hnd := bigPrimeList_nodup x H₀ γ p
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
          have hprod_eq : (∏ r : Fin j.1, (initial p r).1) * (last p).1 = ∏ k : Fin (j.1 + 1), f k := by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun r _ => ?_
              rw [hinit_val r, List.getD_eq_getElem _ _ (lt_trans r.2 hj_lt)]; rfl
            · rw [hlast_val]; unfold posPrime; rw [hupd.1, List.getD_eq_getElem _ _ hj_lt]; rfl
          rw [hprod_eq]
          have hsub_pf : (Finset.univ.image f) ⊆ (bigPart x H₀ γ p).primeFactors := fun q hq => by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
            exact (mem_bigPrimeList_iff x H₀ γ p _).mp (List.getElem_mem _)
          have hprod_img : ∏ k : Fin (j.1 + 1), f k = ∏ q ∈ Finset.univ.image f, q :=
            (Finset.prod_image (f := id) (fun _ _ _ _ h => hfinj h)).symm
          rw [hprod_img]
          exact (Finset.prod_dvd_prod_of_subset _ _ id hsub_pf).trans (Nat.prod_primeFactors_dvd _)
        have hM'_eq : M'of (initial p) = prefixMod x H₀ γ M ω_p idx j := by
          dsimp only [M'of, M_prev, prefixMod]
          congr 1
          · congr 1
            refine Finset.prod_congr rfl fun u hu => ?_
            have hu_ne : u ≠ idx := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hu).2
            rw [hupd.2 u hu_ne]
          · rw [hupd.1]
            let emb : Fin j.1 → Fin b_star := fun r => ⟨r.1, lt_trans r.2 j.2⟩
            have hemb_inj : Function.Injective emb := fun a b h =>
              Fin.ext (congrArg (Fin.val : Fin b_star → ℕ) h)
            have himg : (Finset.univ : Finset (Fin j.1)).image emb =
                (Finset.univ : Finset (Fin b_star)).filter (fun r => r.1 < j.1) := by
              ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
              exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hr => ⟨⟨r.1, hr⟩, rfl⟩⟩
            rw [← himg, Finset.prod_image (fun _ _ _ _ h => hemb_inj h)]
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [hinit_val r, List.getD_eq_getElem _ _ (lt_trans r.2 hj_lt),
              List.getD_eq_getElem _ _ (lt_trans r.2 hj_lt)]
        have hpig_p : (L₁ + 1) * M'of (initial p) < 2 ^ L₁ := by
          rw [hM'_eq]; exact hpig_all ω_p hω_p_Ω idx j
        refine ⟨by exact_mod_cast hm.2.2.1.trans ((by linarith only [hx100] : x ≤ 2 * x).trans (Nat.le_ceil _)),
          hm.2.2.2.1, hD_dvd_Q.trans (bigPart_dvd x H₀ γ p),
          hm.2.2.2.2.2.1.coprime_dvd_right hD_dvd_Q, ?_, ?_⟩
        · have hD_le_Q : (((∏ r : Fin j.1, (initial p r).1) * (last p).1 : ℕ) : ℝ) ≤ (bigPart x H₀ γ p : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm.2.2.2.2.1.ne_zero) hD_dvd_Q
          have hleQ : (L : ℝ) * (((∏ r : Fin j.1, (initial p r).1) * (last p).1 : ℕ) : ℝ) ≤ 2 * x :=
            (mul_le_mul_of_nonneg_left hD_le_Q (Nat.cast_nonneg L)).trans hm.2.2.2.2.2.2.1
          have hleN : ((L * ((∏ r : Fin j.1, (initial p r).1) * (last p).1) : ℕ) : ℝ) ≤ (⌈2 * x⌉₊ : ℝ) := by
            rw [Nat.cast_mul]; exact hleQ.trans (Nat.le_ceil _)
          exact_mod_cast hleN
        · dsimp only [bad]; rw [dif_pos hpig_p]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot_E
          have hcov_ok := (hex_Ea (initial p) hpig_p).choose_spec.2.2 (last p).1
            (Finset.mem_sdiff.mpr ⟨(last p).2, hnot_E⟩)
          rw [hlast_val, hM'_eq] at hcov_ok
          exact hbad_p.2 hcov_ok
    have hsum_Q : (∑ q : Qtype, ((q.1 : ℝ))⁻¹) ≤ 2 * Real.log x := by
      have heq : (∑ q : Qtype, ((q.1 : ℝ))⁻¹) = ∑ q ∈ Qall, ((q : ℝ))⁻¹ :=
        Finset.sum_coe_sort Qall fun q => ((q : ℝ))⁻¹
      rw [heq]; exact dyadicPrimes_recip_sum_le hx100 hγ0
    have hceil_le : (⌈2 * x⌉₊ : ℝ) ≤ 3 * x := by
      have := Nat.ceil_lt_add_one (by linarith only [hx100] : (0 : ℝ) ≤ 2 * x)
      linarith only [this, hx100]
    have hlog2_ge1 : (1 : ℝ) ≤ 2 * Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
      rw [Real.log_exp] at this; linarith only [this]
    have hpow_le : (∑ q : Qtype, ((q.1 : ℝ))⁻¹) ^ j.1 ≤ (2 * Real.log x) ^ b_star :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_Q j.1).trans
        (pow_le_pow_right₀ hlog2_ge1 j.2.le)
    calc (S_bad.card : ℝ)
        ≤ (2 * (⌈2 * x⌉₊ : ℝ) / (L : ℝ)) * (∑ q : Qtype, ((q.1 : ℝ))⁻¹) ^ j.1 *
            (C_dyad * x ^ (-(4 * γ)) * Real.log x) := hbp
      _ ≤ (6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star *
            (C_dyad * x ^ (-(4 * γ)) * Real.log x) := by
          have hlog_nn := Real.log_nonneg hx_ge1
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hpow_le (by positivity) (by positivity)) (by positivity)
          exact div_le_div_of_nonneg_right (by linarith only [hceil_le]) (Nat.cast_nonneg (α := ℝ) L)
  · rw [Finset.not_nonempty_iff_eq_empty] at hQne
    have hemp : S.filter (fun p =>
        let ω := fun i : Fin s =>
          if i.1 = idx.1 / 2 then if idx.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i
        j.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length ∧
        let q := posPrime x H₀ γ ω idx j
        let M' := prefixMod x H₀ γ M ω idx j
        ¬ ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
            ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
              ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) M') = g) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨hpS, hbad_p⟩ := Finset.mem_filter.mp hp
      have hupd := flatDraw_update ω₀ idx p
      have hj_lt : j.1 < (bigPrimeList x H₀ γ p).length := by
        have := hbad_p.1; rwa [hupd.1] at this
      have hpf := (mem_bigPrimeList_iff x H₀ γ p _).mp (List.getElem_mem hj_lt)
      have hbd := (hS_mem p hpS).2.2.2.2.2.2.2 _ hpf
      have hmemQ : (bigPrimeList x H₀ γ p)[j.1]'hj_lt ∈ Qall :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hbd.2)),
            Nat.prime_of_mem_primeFactors hpf⟩, hbd.1⟩
      rw [hQne] at hmemQ; exact Finset.notMem_empty _ hmemQ
    dsimp only
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
    positivity

/-- Standalone pigeonhole bound `(L₁ + 1) * M' < 2 ^ L₁` for `exists_good_pair_draws`. -/
private lemma good_draw_pig_bound
    {x γ H₀ C_M C_dyad η_a C_all : ℝ} {L M t s : ℕ}
    (hx100 : 100 ≤ x) (hγ0 : 0 < γ) (hCM : 0 < C_M) (hCdyad : 0 < C_dyad)
    (hηa_pos : 0 < η_a) (hη_def : η_a = γ / (4 * (⌈2 / (H₀ * γ)⌉₊ + 2 : ℕ)))
    (hCall_def : C_all = max (2000 * (C_M + 1) * (⌈2 / (H₀ * γ)⌉₊ : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (⌈2 / (H₀ * γ)⌉₊ + 2) + 2000)
      ((2 / (γ / 2)) ^ (⌈2 / (H₀ * γ)⌉₊ + 2) + 2000))
    (hCall_le : C_all ≤ x ^ η_a)
    (hlogx_le_η : 2 * Real.log x ≤ (2 / η_a) * x ^ η_a)
    (h2η_ge1 : (1 : ℝ) ≤ 2 / η_a)
    (hη_le_γ : η_a ≤ γ) (hxγ_ge2000 : (2000 : ℝ) ≤ x ^ γ)
    (hb_pos : 0 < ⌈2 / (H₀ * γ)⌉₊)
    (hL : 0 < L) (hM : 0 < M) (hM_log : Real.log (M : ℝ) ≤ C_M * x ^ γ)
    (hs_hi : (s : ℝ) ≤ 2 * x ^ (2 * γ))
    (S : Finset ℕ)
    (hS_mem : ∀ p ∈ S,
      p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L] ∧
      Squarefree (bigPart x H₀ γ p) ∧
      Nat.Coprime L (bigPart x H₀ γ p) ∧
      (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
      ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ))
    (ω : Fin s → ℕ × ℕ) (hω : ω ∈ Fintype.piFinset (fun _ : Fin s => S ×ˢ S))
    (idx : Fin (2 * s)) (j : Fin ⌈2 / (H₀ * γ)⌉₊) :
    (⌈x ^ (3 * γ)⌉₊ + 1) * prefixMod x H₀ γ M ω idx j < 2 ^ ⌈x ^ (3 * γ)⌉₊ := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  let b_star := ⌈2 / (H₀ * γ)⌉₊
  let L₁ := ⌈x ^ (3 * γ)⌉₊
  have hω_S : ∀ u : Fin (2 * s), flatDraw ω u ∈ S := fun u => by
    have hm := Finset.mem_product.mp (Fintype.mem_piFinset.mp hω ⟨u.1 / 2, by omega⟩)
    dsimp only [flatDraw]; split_ifs; exact hm.1; exact hm.2
  have hM'_pos : 0 < prefixMod x H₀ γ M ω idx j := by
    unfold prefixMod
    refine Nat.mul_pos (Nat.mul_pos hM ?_) ?_
    · exact Finset.prod_pos fun u _ => Nat.pos_of_ne_zero (hS_mem _ (hω_S u)).2.2.2.2.1.ne_zero
    · refine Finset.prod_pos fun r _ => ?_
      by_cases hr : r.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length
      · rw [List.getD_eq_getElem _ _ hr]
        exact (Nat.prime_of_mem_primeFactors ((mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hr))).pos
      · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; norm_num
  have hlogM'_le : Real.log ((prefixMod x H₀ γ M ω idx j : ℕ) : ℝ) ≤
      C_M * x ^ γ + (2 * (s : ℝ) + (b_star : ℝ)) * Real.log (2 * x) := by
    unfold prefixMod
    push_cast
    have hpos1 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hpos2 : ∀ u : Fin (2 * s), (0 : ℝ) < (bigPart x H₀ γ (flatDraw ω u) : ℝ) := fun u =>
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hS_mem _ (hω_S u)).2.2.2.2.1.ne_zero)
    have hpos3 : ∀ r : Fin b_star, (0 : ℝ) < (((bigPrimeList x H₀ γ (flatDraw ω idx)).getD r.1 1 : ℕ) : ℝ) := by
      intro r
      by_cases hr : r.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length
      · rw [List.getD_eq_getElem _ _ hr]
        exact Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors ((mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hr))).pos
      · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; norm_num
    rw [Real.log_mul (mul_pos hpos1 (Finset.prod_pos fun u _ => hpos2 u)).ne'
          (Finset.prod_pos fun r _ => hpos3 r).ne',
        Real.log_mul hpos1.ne' (Finset.prod_pos fun u _ => hpos2 u).ne',
        Real.log_prod fun u _ => (hpos2 u).ne',
        Real.log_prod fun r _ => (hpos3 r).ne']
    have hsum1 : (∑ u ∈ Finset.univ.filter (fun u : Fin (2 * s) => u.1 < idx.1),
          Real.log (bigPart x H₀ γ (flatDraw ω u) : ℝ)) ≤ 2 * (s : ℝ) * Real.log (2 * x) := by
      calc _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (2 * s) => u.1 < idx.1), Real.log (2 * x) := by
            refine Finset.sum_le_sum fun u _ => Real.log_le_log (hpos2 u) ?_
            have hLQ := (hS_mem _ (hω_S u)).2.2.2.2.2.2.1
            have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
            nlinarith only [hLQ, hL1, hpos2 u]
        _ = ((Finset.univ.filter (fun u : Fin (2 * s) => u.1 < idx.1)).card : ℝ) * Real.log (2 * x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (s : ℝ)) * Real.log (2 * x) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith only [hx100]))
            exact_mod_cast (Finset.card_le_univ _).trans (by simp : (Finset.univ : Finset (Fin (2 * s))).card ≤ 2 * s)
    have hsum2 : (∑ r ∈ Finset.univ.filter (fun r : Fin b_star => r.1 < j.1),
          Real.log (((bigPrimeList x H₀ γ (flatDraw ω idx)).getD r.1 1 : ℕ) : ℝ)) ≤
        (b_star : ℝ) * Real.log (2 * x) := by
      calc _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin b_star => r.1 < j.1), Real.log (2 * x) := by
            refine Finset.sum_le_sum fun r _ => Real.log_le_log (hpos3 r) ?_
            by_cases hr : r.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length
            · rw [List.getD_eq_getElem _ _ hr]
              have hmem := (mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hr)
              have hle := ((hS_mem _ (hω_S idx)).2.2.2.2.2.2.2 _ hmem).2
              have h1 : x ^ (1 - γ) ≤ x :=
                (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : 1 - γ ≤ 1)).trans (by rw [Real.rpow_one])
              linarith only [hle, h1, hx100]
            · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; norm_num; linarith only [hx100]
        _ = ((Finset.univ.filter (fun r : Fin b_star => r.1 < j.1)).card : ℝ) * Real.log (2 * x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (b_star : ℝ) * Real.log (2 * x) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith only [hx100]))
            exact_mod_cast (Finset.card_le_univ _).trans (by simp : (Finset.univ : Finset (Fin b_star)).card ≤ b_star)
    linarith only [hM_log, hsum1, hsum2]
  have hL₁_lo : x ^ (3 * γ) ≤ (L₁ : ℝ) := Nat.le_ceil _
  have hlog_L₁ : Real.log ((L₁ + 1 : ℕ) : ℝ) ≤ (L₁ : ℝ) / 4 := by
    have h1 : Real.log ((L₁ + 1 : ℕ) : ℝ) ≤ Real.log (4 * x ^ (3 * γ)) := by
      refine Real.log_le_log (by positivity) ?_
      have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le (3 * γ))
      have hge1 : (1 : ℝ) ≤ x ^ (3 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
      push_cast; linarith only [hlt, hge1]
    have h2 : Real.log (4 * x ^ (3 * γ)) ≤ (1 / 4 : ℝ) * x ^ (3 * γ) := by
      have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (4 * x ^ (3 * γ)) ^ (1 / 2 : ℝ))
      rw [Real.log_rpow (by positivity)] at h3
      have h4 : Real.log (4 * x ^ (3 * γ)) ≤ 2 * (4 * x ^ (3 * γ)) ^ (1 / 2 : ℝ) := by linarith only [h3]
      have h5 : (4 * x ^ (3 * γ)) ^ (1 / 2 : ℝ) = 2 * x ^ (3 * γ / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hxpos.le]
        have hsq4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq4]; congr 2; ring
      rw [h5] at h4
      have h16 : (16 : ℝ) ≤ x ^ (3 * γ / 2) := by
        have : x ^ γ ≤ x ^ (3 * γ / 2) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
        linarith only [hxγ_ge2000, this]
      have hmul : 16 * x ^ (3 * γ / 2) ≤ x ^ (3 * γ / 2) * x ^ (3 * γ / 2) :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
      rw [← Real.rpow_add hxpos, show 3 * γ / 2 + 3 * γ / 2 = 3 * γ by ring] at hmul
      linarith only [h4, hmul]
    linarith only [h1, h2, hL₁_lo]
  have hCM1 : (1 : ℝ) ≤ C_M + 1 := by linarith only [hCM]
  have hCd1 : (1 : ℝ) ≤ C_dyad + 1 := by linarith only [hCdyad]
  have hb1 : (1 : ℝ) ≤ (b_star : ℝ) := by exact_mod_cast hb_pos
  have hpow_ge1 : (1 : ℝ) ≤ (2 / η_a) ^ (b_star + 2) := one_le_pow₀ h2η_ge1
  have hlogM'_small : C_M * x ^ γ + (2 * (s : ℝ) + (b_star : ℝ)) * Real.log (2 * x) < (L₁ : ℝ) / 4 := by
    have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hxpos.ne']
      have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith only [hx100])
      linarith only [this]
    have hC_M_le : C_M ≤ x ^ η_a := by
      have h1 : C_M + 1 ≤ (C_M + 1) * (b_star : ℝ) := by nlinarith only [hCM, hb1]
      have h2 : (C_M + 1) * (b_star : ℝ) ≤ (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) := by nlinarith only [h1, hCM, hCd1]
      have h2_nn : (0 : ℝ) ≤ (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) := by positivity
      have h3 : (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) ≤
          (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (b_star + 2) := by
        nlinarith only [h2_nn, hpow_ge1]
      have h4 : C_M ≤ C_all := by
        rw [hCall_def]
        have : C_M ≤ 2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (b_star + 2) + 2000 := by
          linarith only [h1, h2, h3, hCM]
        exact this.trans (le_max_left _ _)
      linarith only [h4, hCall_le]
    have hterm1 : C_M * x ^ γ ≤ (1 / 8 : ℝ) * x ^ (3 * γ) := by
      have h8 : (8 : ℝ) ≤ x ^ γ := by linarith only [hxγ_ge2000]
      calc C_M * x ^ γ ≤ x ^ η_a * x ^ γ := mul_le_mul_of_nonneg_right hC_M_le (by positivity)
        _ ≤ x ^ γ * x ^ γ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx_ge1 hη_le_γ) (by positivity)
        _ ≤ (1 / 8 : ℝ) * (x ^ γ * x ^ γ * x ^ γ) := by nlinarith only [h8, Real.rpow_pos_of_pos hxpos γ]
        _ = (1 / 8 : ℝ) * x ^ (3 * γ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
    have hterm2 : (2 * (s : ℝ) + (b_star : ℝ)) * Real.log (2 * x) < (1 / 8 : ℝ) * x ^ (3 * γ) := by
      have hcoef : (4 + (b_star : ℝ)) * (2 / η_a) < (1 / 8 : ℝ) * x ^ (γ / 2) := by
        have h1 : 8 * (4 + (b_star : ℝ)) * (2 / η_a) ≤ C_all := by
          rw [hCall_def]
          have hA : 8 * (4 + (b_star : ℝ)) ≤ 2000 * (b_star : ℝ) := by linarith only [hb1]
          have hB : 2000 * (b_star : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) := by
            have h1' : 2000 * (b_star : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) := by nlinarith only [hCM1, hb1]
            nlinarith only [h1', hCd1, hb1, hCM1]
          have hpow : 2 / η_a ≤ (2 / η_a) ^ (b_star + 2) := le_self_pow₀ h2η_ge1 (by omega)
          have hprod := mul_le_mul (hA.trans hB) hpow (by positivity) (by positivity)
          exact (hprod.trans (by linarith)).trans (le_max_left _ _)
        have hη_lt : x ^ η_a < x ^ (γ / 2) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx100]) (by
          rw [hη_def]
          have : (2 : ℝ) < (4 * (b_star + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < 4 * (b_star + 2))
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hγ0, this])
        linarith only [h1, hCall_le, hη_lt]
      have hsb_le : 2 * (s : ℝ) + (b_star : ℝ) ≤ (4 + (b_star : ℝ)) * x ^ (2 * γ) := by
        have hge1 : (1 : ℝ) ≤ x ^ (2 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
        nlinarith only [hs_hi, hge1, Nat.cast_nonneg (α := ℝ) b_star]
      have hη_le_half : η_a ≤ γ / 2 := by
        rw [hη_def, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ (4 * (b_star + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * (b_star + 2))
        nlinarith only [hγ0, this]
      calc (2 * (s : ℝ) + (b_star : ℝ)) * Real.log (2 * x)
          ≤ ((4 + (b_star : ℝ)) * x ^ (2 * γ)) * ((2 / η_a) * x ^ η_a) :=
            mul_le_mul hsb_le (hlog2x.trans hlogx_le_η) (Real.log_nonneg (by linarith only [hx100])) (by positivity)
        _ = ((4 + (b_star : ℝ)) * (2 / η_a)) * (x ^ (2 * γ) * x ^ η_a) := by ring
        _ < ((1 / 8 : ℝ) * x ^ (γ / 2)) * (x ^ (2 * γ) * x ^ η_a) :=
            mul_lt_mul_of_pos_right hcoef (by positivity)
        _ ≤ ((1 / 8 : ℝ) * x ^ (γ / 2)) * (x ^ (2 * γ) * x ^ (γ / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx_ge1 hη_le_half) (by positivity)) (by positivity)
        _ = (1 / 8 : ℝ) * x ^ (3 * γ) := by
            rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
    linarith only [hterm1, hterm2, hL₁_lo]
  have hlog_tot : Real.log (((L₁ + 1) * prefixMod x H₀ γ M ω idx j : ℕ) : ℝ) < Real.log ((2 ^ L₁ : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr hM'_pos.ne'),
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [hlog_L₁, hlogM'_le, hlogM'_small, hlog2, hL₁_lo, Real.rpow_pos_of_pos hxpos (3 * γ)]
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_tot

/-- Standalone arithmetic bound for `hrow_small` in `exists_good_pair_draws`. -/
private lemma good_draw_row_arith
    {x γ δ C_M C_dyad η_a C_all Scard : ℝ} {L s b_star : ℕ}
    (hx100 : 100 ≤ x) (hγ0 : 0 < γ) (hδ_small : δ < γ / 40)
    (hCM : 0 < C_M) (hCdyad : 0 < C_dyad) (hb_pos : 0 < b_star)
    (hηa_pos : 0 < η_a) (hη_def : η_a = γ / (4 * (b_star + 2 : ℕ)))
    (hCall_def : C_all = max (2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (b_star + 2) + 2000)
      ((2 / (γ / 2)) ^ (b_star + 2) + 2000))
    (hCall_le : C_all ≤ x ^ η_a)
    (hlogx_le_η : 2 * Real.log x ≤ (2 / η_a) * x ^ η_a)
    (h2η_ge1 : (1 : ℝ) ≤ 2 / η_a)
    (hs_hi : (s : ℝ) ≤ 2 * x ^ (2 * γ))
    (hS_card : x ^ (1 - δ) / (2 * (L : ℝ)) ≤ Scard) :
    ((2 * s * b_star : ℕ) : ℝ) *
      ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x)) ≤
    (1 / 4 : ℝ) * Scard := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hCM1 : (1 : ℝ) ≤ C_M + 1 := by linarith only [hCM]
  have hb1 : (1 : ℝ) ≤ (b_star : ℝ) := by exact_mod_cast hb_pos
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have h2sb : ((2 * s * b_star : ℕ) : ℝ) ≤ 4 * (b_star : ℝ) * x ^ (2 * γ) := by
    push_cast; nlinarith only [hs_hi, hb1]
  have hlog_pow : (2 * Real.log x) ^ b_star * Real.log x ≤
      (2 / η_a) ^ (b_star + 1) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a) := by
    have h1 : (2 * Real.log x) ^ b_star * Real.log x ≤ (2 * Real.log x) ^ (b_star + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlog_nn]) (pow_nonneg (by linarith only [hlog_nn]) _)
    have h2 : (2 * Real.log x) ^ (b_star + 1) ≤ ((2 / η_a) * x ^ η_a) ^ (b_star + 1) :=
      pow_le_pow_left₀ (by linarith only [hlog_nn]) hlogx_le_η (b_star + 1)
    refine h1.trans (h2.trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (x ^ η_a), ← Real.rpow_mul hxpos.le]
    congr 2; ring
  have hcoef : 192 * (b_star : ℝ) * C_dyad * (2 / η_a) ^ (b_star + 1) ≤ x ^ η_a := by
    have h1 : 192 * (b_star : ℝ) * C_dyad ≤ 2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) := by
      have ha : 192 * (b_star : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) := by nlinarith only [hCM1, hb1]
      have hb : C_dyad ≤ C_dyad + 1 := by linarith
      exact mul_le_mul ha hb hCdyad.le (by positivity)
    have h2 : (2 / η_a) ^ (b_star + 1) ≤ (2 / η_a) ^ (b_star + 2) :=
      pow_le_pow_right₀ h2η_ge1 (by omega)
    have h3 : 192 * (b_star : ℝ) * C_dyad * (2 / η_a) ^ (b_star + 1) ≤ C_all := by
      rw [hCall_def]
      exact ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by linarith)).trans (le_max_left _ _)
    linarith only [h3, hCall_le]
  have hexp_le : (((b_star + 2 : ℕ) : ℝ) * η_a) - 2 * γ ≤ -δ := by
    have h1 : (((b_star + 2 : ℕ) : ℝ) * η_a) = γ / 4 := by
      rw [hη_def]
      have hne : ((b_star + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith only [h1, hδ_small, hγ0]
  have hS_lo : (1 / 8 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) ≤ (1 / 4 : ℝ) * Scard := by
    have : (1 / 8 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) = (1 / 4 : ℝ) * (x ^ (1 - δ) / (2 * (L : ℝ))) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hS_card (by norm_num)
  have hnonneg_fac : 0 ≤ (6 * x / (L : ℝ)) * C_dyad * x ^ (-(4 * γ)) := by positivity
  have hnonneg_2sb : 0 ≤ 4 * (b_star : ℝ) * x ^ (2 * γ) := by positivity
  have hpow_nn : 0 ≤ x * x ^ (2 * γ) * x ^ (-(4 * γ)) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a) := by positivity
  have hpow_comb : x ^ η_a * (x * x ^ (2 * γ) * x ^ (-(4 * γ)) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a)) =
      x ^ (1 + ((((b_star + 2 : ℕ) : ℝ) * η_a) - 2 * γ)) := by
    have h1 : x ^ η_a * (x * x ^ (2 * γ) * x ^ (-(4 * γ)) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a)) =
        (x ^ (1 : ℝ) * x ^ (2 * γ)) * x ^ (-(4 * γ)) * (x ^ (((b_star + 1 : ℕ) : ℝ) * η_a) * x ^ η_a) := by
      rw [Real.rpow_one]; ring
    rw [h1, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    congr 1; push_cast; ring
  calc ((2 * s * b_star : ℕ) : ℝ) *
          ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x))
      ≤ (4 * (b_star : ℝ) * x ^ (2 * γ)) *
          ((6 * x / (L : ℝ)) * C_dyad * x ^ (-(4 * γ)) * ((2 * Real.log x) ^ b_star * Real.log x)) := by
        have heq : (6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x) =
            (6 * x / (L : ℝ)) * C_dyad * x ^ (-(4 * γ)) * ((2 * Real.log x) ^ b_star * Real.log x) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right h2sb (mul_nonneg hnonneg_fac (mul_nonneg (pow_nonneg (by linarith only [hlog_nn]) _) hlog_nn))
    _ ≤ (4 * (b_star : ℝ) * x ^ (2 * γ)) *
          ((6 * x / (L : ℝ)) * C_dyad * x ^ (-(4 * γ)) *
            ((2 / η_a) ^ (b_star + 1) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_pow hnonneg_fac) hnonneg_2sb
    _ = ((1 / 8 : ℝ) * (192 * (b_star : ℝ) * C_dyad * (2 / η_a) ^ (b_star + 1)) *
          (x * x ^ (2 * γ) * x ^ (-(4 * γ)) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a))) / (L : ℝ) := by ring
    _ ≤ ((1 / 8 : ℝ) * x ^ η_a *
          (x * x ^ (2 * γ) * x ^ (-(4 * γ)) * x ^ (((b_star + 1 : ℕ) : ℝ) * η_a))) / (L : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hpow_nn) (Nat.cast_nonneg (α := ℝ) L)
    _ = (1 / 8 : ℝ) * (x ^ (1 + ((((b_star + 2 : ℕ) : ℝ) * η_a) - 2 * γ)) / (L : ℝ)) := by
        rw [mul_assoc (1 / 8 : ℝ), hpow_comb, mul_div_assoc]
    _ ≤ (1 / 8 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hexp_le]))
          (Nat.cast_nonneg (α := ℝ) L)) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * Scard := hS_lo

/-- Standalone repeat-and-coprime bad-draw bound `|B_rep| ≤ (1/4) |Ω|` for `exists_good_pair_draws`. -/
private lemma good_draw_rep_bound
    {x γ H₀ δ C_M C_dyad η_a C_all : ℝ} {L t s : ℕ}
    (hx100 : 100 ≤ x) (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hH₀_ge : 40 ≤ H₀)
    (hδ_small : δ < γ / 40) (hCM : 0 < C_M) (hCdyad : 0 < C_dyad)
    (hb_pos : 0 < ⌈2 / (H₀ * γ)⌉₊) (_hηa_pos : 0 < η_a)
    (hCall_def : C_all = max (2000 * (C_M + 1) * (⌈2 / (H₀ * γ)⌉₊ : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (⌈2 / (H₀ * γ)⌉₊ + 2) + 2000)
      ((2 / (γ / 2)) ^ (⌈2 / (H₀ * γ)⌉₊ + 2) + 2000))
    (hCall_le : C_all ≤ x ^ η_a) (h2η_ge1 : (1 : ℝ) ≤ 2 / η_a)
    (hη_le_γ : η_a ≤ γ) (hxγ_ge2000 : (2000 : ℝ) ≤ x ^ γ)
    (hL : 0 < L) (hL_le : (L : ℝ) ≤ x ^ (1 / 7 : ℝ))
    (hs_pos : 0 < s) (hs_hi : (s : ℝ) ≤ 2 * x ^ (2 * γ))
    (S : Finset ℕ)
    (hS_mem : ∀ p ∈ S,
      p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L] ∧
      Squarefree (bigPart x H₀ γ p) ∧
      Nat.Coprime L (bigPart x H₀ γ p) ∧
      (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
      ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ))
    (hS_card : x ^ (1 - δ) / (2 * (L : ℝ)) ≤ (S.card : ℝ)) :
    let Ω := Fintype.piFinset (fun _ : Fin s => S ×ˢ S)
    ((Ω.filter (fun ω =>
      (∃ u v : Fin (2 * s), u ≠ v ∧ flatDraw ω u = flatDraw ω v) ∨
      (∃ u v : Fin (2 * s), u ≠ v ∧
        ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω u)) (bigPart x H₀ γ (flatDraw ω v))))).card : ℝ) ≤
      (1 / 4 : ℝ) * (Ω.card : ℝ) := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  let b_star := ⌈2 / (H₀ * γ)⌉₊
  let Ω := Fintype.piFinset (fun _ : Fin s => S ×ˢ S)
  let B_rep := Ω.filter (fun ω =>
    (∃ u v : Fin (2 * s), u ≠ v ∧ flatDraw ω u = flatDraw ω v) ∨
    (∃ u v : Fin (2 * s), u ≠ v ∧ ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω u)) (bigPart x H₀ γ (flatDraw ω v))))
  have hCM1 : (1 : ℝ) ≤ C_M + 1 := by linarith only [hCM]
  have hCd1 : (1 : ℝ) ≤ C_dyad + 1 := by linarith only [hCdyad]
  have hb1 : (1 : ℝ) ≤ (b_star : ℝ) := by exact_mod_cast hb_pos
  have hpow_ge1 : (1 : ℝ) ≤ (2 / η_a) ^ (b_star + 2) := one_le_pow₀ h2η_ge1
  have hΩ_card : (Ω.card : ℝ) = (S.card : ℝ) ^ (2 * s) := by
    dsimp only [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_product, Nat.cast_pow, Nat.cast_mul, ← sq, ← pow_mul]
  have hΩ_factor : (Ω.card : ℝ) = (S.card : ℝ) * (S.card : ℝ) ^ (2 * s - 1) := by
    rw [hΩ_card, ← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega]
  let pairs := (Finset.univ : Finset (Fin (2 * s) × Fin (2 * s))).filter (fun uv => uv.1 ≠ uv.2)
  have hsub_rep : B_rep ⊆
      pairs.biUnion (fun uv => Ω.filter (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2)) ∪
      pairs.biUnion (fun uv => Ω.filter (fun ω =>
        ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))) := by
    intro ω hω
    obtain ⟨hωΩ, h1 | h2⟩ := Finset.mem_filter.mp hω
    · obtain ⟨u, v, huv, hEq⟩ := h1
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, Finset.mem_filter.mpr ⟨hωΩ, hEq⟩⟩)
    · obtain ⟨u, v, huv, hnc⟩ := h2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, Finset.mem_filter.mpr ⟨hωΩ, hnc⟩⟩)
  have heq_pair : ∀ uv ∈ pairs,
      ((Ω.filter (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2)).card : ℝ) ≤
        1 * (S.card : ℝ) ^ (2 * s - 1) := by
    intro uv huv
    have hne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
    change (((Fintype.piFinset (fun _ : Fin s => S ×ˢ S)).filter _).card : ℝ) ≤ _
    refine card_pi_bad_draw S uv.1 (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2) 1 fun ω₀ _ => ?_
    have hsub : (S.filter (fun p =>
        flatDraw (fun i => if i.1 = uv.1.1 / 2 then if uv.1.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i) uv.1 =
        flatDraw (fun i => if i.1 = uv.1.1 / 2 then if uv.1.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i) uv.2)) ⊆
        {flatDraw ω₀ uv.2} := by
      intro p hp
      have hEq := (Finset.mem_filter.mp hp).2
      have hupd := flatDraw_update ω₀ uv.1 p
      rw [hupd.1, hupd.2 uv.2 hne.symm] at hEq
      exact Finset.mem_singleton.mpr hEq
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hcop_pair : ∀ uv ∈ pairs,
      ((Ω.filter (fun ω =>
        ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))).card : ℝ) ≤
        ((b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) * (S.card : ℝ) ^ (2 * s - 1) := by
    intro uv huv
    have hne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
    change (((Fintype.piFinset (fun _ : Fin s => S ×ˢ S)).filter _).card : ℝ) ≤ _
    refine card_pi_bad_draw S uv.1
      (fun ω => ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))
      ((b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) fun ω₀ hω₀ => ?_
    have hv_mem : flatDraw ω₀ uv.2 ∈ S := hω₀ uv.2 hne.symm
    set Qv := bigPart x H₀ γ (flatDraw ω₀ uv.2)
    have hsub : (S.filter (fun p =>
        ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw (fun i => if i.1 = uv.1.1 / 2 then if uv.1.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i) uv.1))
          (bigPart x H₀ γ (flatDraw (fun i => if i.1 = uv.1.1 / 2 then if uv.1.1 % 2 = 0 then (p, (ω₀ i).2) else ((ω₀ i).1, p) else ω₀ i) uv.2)))) ⊆
        Qv.primeFactors.biUnion (fun q => S.filter (fun p => q ∣ bigPart x H₀ γ p)) := by
      intro p hp
      obtain ⟨hpS, hnc⟩ := Finset.mem_filter.mp hp
      have hupd := flatDraw_update ω₀ uv.1 p
      rw [hupd.1, hupd.2 uv.2 hne.symm] at hnc
      obtain ⟨q, hqp, hqgcd⟩ := Nat.exists_prime_and_dvd hnc
      exact Finset.mem_biUnion.mpr ⟨q,
        Nat.mem_primeFactors.mpr ⟨hqp, hqgcd.trans (Nat.gcd_dvd_right _ _),
          (hS_mem _ hv_mem).2.2.2.2.1.ne_zero⟩,
        Finset.mem_filter.mpr ⟨hpS, hqgcd.trans (Nat.gcd_dvd_left _ _)⟩⟩
    have hfib_q : ∀ q ∈ Qv.primeFactors,
        ((S.filter (fun p => q ∣ bigPart x H₀ γ p)).card : ℝ) ≤ 6 * x / ((L : ℝ) * x ^ (H₀ * γ)) := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_gt : x ^ (H₀ * γ) < (q : ℝ) := ((hS_mem _ hv_mem).2.2.2.2.2.2.2 q hq).1
      have hq_copL : Nat.Coprime L q :=
        (hS_mem _ hv_mem).2.2.2.2.2.1.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)
      have hLq_le : L * q ≤ ⌈2 * x⌉₊ := by
        have hq_le_Qv : (q : ℝ) ≤ (Qv : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hS_mem _ hv_mem).2.2.2.2.1.ne_zero)
            (Nat.dvd_of_mem_primeFactors hq)
        have h1 : (L : ℝ) * (q : ℝ) ≤ (L : ℝ) * (Qv : ℝ) :=
          mul_le_mul_of_nonneg_left hq_le_Qv (Nat.cast_nonneg L)
        have h2 : ((L * q : ℕ) : ℝ) ≤ 2 * x := by push_cast; exact h1.trans (hS_mem _ hv_mem).2.2.2.2.2.2.1
        exact_mod_cast h2.trans (Nat.le_ceil _)
      have hpc := AstraShunia.prefix_count (S.filter (fun p => q ∣ bigPart x H₀ γ p))
        (X := ⌈2 * x⌉₊) (r := L) (t := t) (D := q) hL hq_pr.pos hq_copL hLq_le fun p hp => by
          obtain ⟨hpS, hqp⟩ := Finset.mem_filter.mp hp
          have hm := hS_mem p hpS
          refine ⟨by exact_mod_cast hm.2.2.1.trans ((by linarith only [hx100] : x ≤ 2 * x).trans (Nat.le_ceil _)),
            hm.2.2.2.1, hqp.trans (bigPart_dvd x H₀ γ p)⟩
      have hceil_le : (⌈2 * x⌉₊ : ℝ) ≤ 3 * x := by
        have := Nat.ceil_lt_add_one (by linarith only [hx100] : (0 : ℝ) ≤ 2 * x)
        linarith only [this, hx100]
      calc ((S.filter (fun p => q ∣ bigPart x H₀ γ p)).card : ℝ)
          ≤ 2 * (⌈2 * x⌉₊ : ℝ) / ((L * q : ℕ) : ℝ) := hpc
        _ ≤ 2 * (3 * x) / ((L : ℝ) * x ^ (H₀ * γ)) := by
            push_cast
            exact div_le_div₀ (by positivity) (by linarith only [hceil_le])
              (by positivity) (mul_le_mul_of_nonneg_left hq_gt.le (Nat.cast_nonneg L))
        _ = 6 * x / ((L : ℝ) * x ^ (H₀ * γ)) := by ring
    have hQv_card : (Qv.primeFactors.card : ℝ) ≤ (b_star : ℝ) := by
      have hm := hS_mem _ hv_mem
      have h := bigPrimeList_length_le hx100 (by positivity) hL hm.2.2.2.2.2.2.1 hm.2.2.2.2.1
        (fun q hq => (hm.2.2.2.2.2.2.2 q hq).1)
      rw [bigPrimeList_length] at h
      exact_mod_cast h
    calc ((S.filter _).card : ℝ)
        ≤ ((Qv.primeFactors.biUnion (fun q => S.filter (fun p => q ∣ bigPart x H₀ γ p))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Qv.primeFactors, ((S.filter (fun p => q ∣ bigPart x H₀ γ p)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Qv.primeFactors, (6 * x / ((L : ℝ) * x ^ (H₀ * γ))) := Finset.sum_le_sum hfib_q
      _ = (Qv.primeFactors.card : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ))) :=
          mul_le_mul_of_nonneg_right hQv_card (by positivity)
  have hpairs_le : (pairs.card : ℝ) ≤ 16 * x ^ (4 * γ) := by
    have hc : pairs.card ≤ (2 * s) * (2 * s) :=
      (Finset.card_le_univ _).trans (by simp)
    calc (pairs.card : ℝ) ≤ (2 * (s : ℝ)) * (2 * (s : ℝ)) := by exact_mod_cast hc
      _ ≤ (2 * (2 * x ^ (2 * γ))) * (2 * (2 * x ^ (2 * γ))) :=
          mul_le_mul (by linarith only [hs_hi]) (by linarith only [hs_hi]) (by positivity) (by positivity)
      _ = 16 * (x ^ (2 * γ) * x ^ (2 * γ)) := by ring
      _ = 16 * x ^ (4 * γ) := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hcoeff_small : 16 * x ^ (4 * γ) * (1 + (b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) ≤
      (1 / 4 : ℝ) * (S.card : ℝ) := by
    have hterm1 : 16 * x ^ (4 * γ) ≤ (1 / 16 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr hL)]
      have h256 : (256 : ℝ) ≤ x ^ γ := by linarith only [hxγ_ge2000]
      calc 16 * x ^ (4 * γ) * (L : ℝ)
          ≤ (1 / 16 : ℝ) * (256 * x ^ (4 * γ)) * x ^ (1 / 7 : ℝ) := by
            have : 16 * x ^ (4 * γ) = (1 / 16 : ℝ) * (256 * x ^ (4 * γ)) := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ ≤ (1 / 16 : ℝ) * (x ^ γ * x ^ (4 * γ)) * x ^ (1 / 7 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h256 (by positivity)) (by norm_num)) (by positivity)
        _ = (1 / 16 : ℝ) * x ^ (5 * γ + 1 / 7) := by
            rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ (1 / 16 : ℝ) * x ^ (1 - δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1
              (by linarith only [hγ_small, hδ_small])) (by norm_num)
    have hterm2 : 16 * x ^ (4 * γ) * ((b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) ≤
        (1 / 16 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) := by
      have h1536 : 1536 * (b_star : ℝ) ≤ x ^ η_a := by
        have h1 : 1536 * (b_star : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (b_star + 2) := by
          have ha : 1536 * (b_star : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) := by nlinarith only [hCM1, hb1]
          have hb : 2000 * (C_M + 1) * (b_star : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) := by
            nlinarith only [ha, hb1, hCd1]
          have h2_nn : (0 : ℝ) ≤ 2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) := by positivity
          nlinarith only [ha, hb, h2_nn, hpow_ge1]
        have h2 : 1536 * (b_star : ℝ) ≤ C_all := by
          rw [hCall_def]; exact (h1.trans (by linarith)).trans (le_max_left _ _)
        linarith only [h2, hCall_le]
      have heq1 : 16 * x ^ (4 * γ) * ((b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) =
          ((1 / 16 : ℝ) * (1536 * (b_star : ℝ)) * (x ^ (4 * γ) * x / x ^ (H₀ * γ))) / (L : ℝ) := by ring
      rw [heq1, ← mul_div_assoc (1 / 16 : ℝ) (x ^ (1 - δ)) (L : ℝ)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) L)
      calc (1 / 16 : ℝ) * (1536 * (b_star : ℝ)) * (x ^ (4 * γ) * x / x ^ (H₀ * γ))
          ≤ (1 / 16 : ℝ) * x ^ η_a * (x ^ (4 * γ) * x / x ^ (H₀ * γ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1536 (by norm_num)) (by positivity)
        _ = (1 / 16 : ℝ) * x ^ (1 + η_a + 4 * γ - H₀ * γ) := by
            rw [mul_assoc, ← Real.rpow_add_one hxpos.ne', ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos]
            congr 2; ring
        _ ≤ (1 / 16 : ℝ) * x ^ (1 - δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1
              (by nlinarith only [hη_le_γ, hH₀_ge, hγ0, hδ_small])) (by norm_num)
    have hS_lo : (1 / 8 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) ≤ (1 / 4 : ℝ) * (S.card : ℝ) := by
      have : (1 / 8 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) = (1 / 4 : ℝ) * (x ^ (1 - δ) / (2 * (L : ℝ))) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hS_card (by norm_num)
    linarith only [hterm1, hterm2, hS_lo]
  have hcard_union : (B_rep.card : ℝ) ≤
      (∑ uv ∈ pairs, ((Ω.filter (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2)).card : ℝ)) +
      (∑ uv ∈ pairs, ((Ω.filter (fun ω =>
        ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))).card : ℝ)) := by
    have hnat : B_rep.card ≤
        (∑ uv ∈ pairs, (Ω.filter (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2)).card) +
        (∑ uv ∈ pairs, (Ω.filter (fun ω =>
          ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))).card) :=
      (Finset.card_le_card hsub_rep).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    exact_mod_cast hnat
  have hsum_le :
      (∑ uv ∈ pairs, ((Ω.filter (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2)).card : ℝ)) +
      (∑ uv ∈ pairs, ((Ω.filter (fun ω =>
        ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))).card : ℝ)) ≤
      (pairs.card : ℝ) * (1 + (b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) * (S.card : ℝ) ^ (2 * s - 1) := by
    have h1 : (∑ uv ∈ pairs, ((Ω.filter (fun ω => flatDraw ω uv.1 = flatDraw ω uv.2)).card : ℝ)) ≤
        (pairs.card : ℝ) * (1 * (S.card : ℝ) ^ (2 * s - 1)) :=
      (Finset.sum_le_sum heq_pair).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : (∑ uv ∈ pairs, ((Ω.filter (fun ω =>
          ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω uv.1)) (bigPart x H₀ γ (flatDraw ω uv.2)))).card : ℝ)) ≤
        (pairs.card : ℝ) * (((b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) * (S.card : ℝ) ^ (2 * s - 1)) :=
      (Finset.sum_le_sum hcop_pair).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith only [h1, h2]
  calc (B_rep.card : ℝ)
      ≤ (pairs.card : ℝ) * (1 + (b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ)))) * (S.card : ℝ) ^ (2 * s - 1) :=
        hcard_union.trans hsum_le
    _ ≤ (16 * x ^ (4 * γ) * (1 + (b_star : ℝ) * (6 * x / ((L : ℝ) * x ^ (H₀ * γ))))) * (S.card : ℝ) ^ (2 * s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpairs_le (by positivity)) (by positivity)
    _ ≤ ((1 / 4 : ℝ) * (S.card : ℝ)) * (S.card : ℝ) ^ (2 * s - 1) :=
        mul_le_mul_of_nonneg_right hcoeff_small (by positivity)
    _ = (1 / 4 : ℝ) * (Ω.card : ℝ) := by rw [hΩ_factor]; ring

/-- **Probabilistic existence of a good draw `ω ∈ (S × S)^s` (Section 7)**:
Union-bounds coset failure (Lemma 5.3), repeats (`prefix_count`), and row coverage failure
(`bad_prefix_bound` + `dyadic_bad_reciprocal_sum`) to exhibit a good `s`-tuple of pairs. -/
theorem exists_good_pair_draws
    (hPI : HasPrimeIdealBound)
    {γ H₀ δ C_M : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000)
    (hH₀_ge : 40 ≤ H₀) (_hδ0 : 0 < δ) (hδ_small : δ < γ / 40) (hCM : 0 < C_M) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let R := ⌈x ^ (16 * γ)⌉₊
        let L₁ := ⌈x ^ (3 * γ)⌉₊
        let b_star := ⌈2 / (H₀ * γ)⌉₊
        ∀ L M t : ℕ, 0 < L → (L : ℝ) ≤ x ^ (1 / 7 : ℝ) →
          ∀ (hLM : L ∣ M), 0 < M → Real.log (M : ℝ) ≤ C_M * x ^ γ →
          ∀ (htL : Nat.Coprime t L) (P_rem : Finset ℕ)
            (pp : PrunedPool x γ H₀ L M t hLM htL P_rem),
            (∀ p ∈ pp.S,
              p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L] ∧
              Squarefree (bigPart x H₀ γ p) ∧
              Nat.Coprime L (bigPart x H₀ γ p) ∧
              (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
              ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ)) →
            x ^ (1 - δ) / (2 * (L : ℝ)) ≤ (pp.S.card : ℝ) →
            ∀ p₀ ∈ pp.S, ∀ s : ℕ, x ^ (2 * γ) ≤ (s : ℝ) → (s : ℝ) ≤ 2 * x ^ (2 * γ) →
              ∀ block : Fin (2 * s * b_star) → Fin R → Finset ℕ,
                (∀ pos i, ∀ ℓ ∈ block pos i, ℓ.Prime ∧ x / 2 < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x ∧ Nat.Coprime ℓ M) →
                (∀ pos i, (block pos i).card = L₁) →
                (∀ pos i₁ i₂, i₁ ≠ i₂ → Disjoint (block pos i₁) (block pos i₂)) →
                ∃ ω : Fin s → ℕ × ℕ,
                  (∀ i : Fin s, (ω i).1 ∈ pp.S ∧ (ω i).2 ∈ pp.S) ∧
                  (∀ d ∈ ratioSubgroup M pp.S pp.hS_cop, ∃ choice : Fin s → Bool,
                    (∏ i : Fin s, ((if choice i then (ω i).2 else (ω i).1 : ℕ) : ZMod M)) =
                    ((p₀ : ZMod M) ^ s) * (d : ZMod M)) ∧
                  Function.Injective (flatDraw ω) ∧
                  (∀ u v : Fin (2 * s), u ≠ v →
                    Nat.Coprime (bigPart x H₀ γ (flatDraw ω u)) (bigPart x H₀ γ (flatDraw ω v))) ∧
                  (∀ (idx : Fin (2 * s)) (j : Fin b_star),
                    j.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length →
                    let q := posPrime x H₀ γ ω idx j
                    let M' := prefixMod x H₀ γ M ω idx j
                    (L₁ + 1) * M' < 2 ^ L₁ ∧
                    ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
                      ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
                        ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) M') = g) := by
  obtain ⟨x₁, hx₁, hcov_lem⟩ := lem_sample_pair_coverage hγ0 hCM (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C_dyad, x₂, hCdyad, hx₂, hdyad⟩ := dyadic_bad_reciprocal_sum hPI hγ0 hγ_small hH₀_ge
  set b_star : ℕ := ⌈2 / (H₀ * γ)⌉₊
  have hb_pos : 0 < b_star := Nat.one_le_ceil_iff.mpr (by positivity)
  set η_a : ℝ := γ / (4 * (b_star + 2 : ℕ))
  have hηa_pos : 0 < η_a := by dsimp only [η_a]; positivity
  let C_all : ℝ := max (2000 * (C_M + 1) * (b_star : ℝ) * (C_dyad + 1) * (2 / η_a) ^ (b_star + 2) + 2000)
    ((2 / (γ / 2)) ^ (b_star + 2) + 2000)
  let x₀ : ℝ := max (max x₁ x₂) (max 100 (C_all ^ (1 / η_a)))
  refine ⟨x₀, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro x hx
  have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : x₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hCall_le : C_all ≤ x ^ η_a := by
    have h1 : C_all ^ (1 / η_a) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hCp : 0 < C_all := by dsimp only [C_all]; positivity
    calc C_all = (C_all ^ (1 / η_a)) ^ η_a := by
          rw [← Real.rpow_mul hCp.le, one_div_mul_cancel hηa_pos.ne', Real.rpow_one]
      _ ≤ x ^ η_a := Real.rpow_le_rpow (by positivity) h1 hηa_pos.le
  have hlogx_le_η : 2 * Real.log x ≤ (2 / η_a) * x ^ η_a := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos η_a)
    rw [Real.log_rpow hxpos] at h
    calc 2 * Real.log x = (2 / η_a) * (η_a * Real.log x) := by field_simp [hηa_pos.ne']
      _ ≤ (2 / η_a) * x ^ η_a := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  have h2η_ge1 : (1 : ℝ) ≤ 2 / η_a := by
    rw [one_le_div hηa_pos]; dsimp only [η_a]
    exact (div_le_self hγ0.le (by exact_mod_cast (by omega : 1 ≤ 4 * (b_star + 2)))).trans (by linarith only [hγ_small])
  have hxη_ge2000 : (2000 : ℝ) ≤ x ^ η_a := by
    have h1 : (2000 : ℝ) ≤ C_all := le_trans (by
      have : (0 : ℝ) ≤ (2 / (γ / 2)) ^ (b_star + 2) := by positivity
      linarith only [this]) (le_max_right _ _)
    linarith only [h1, hCall_le]
  have hη_le_γ : η_a ≤ γ := by
    dsimp only [η_a]
    exact div_le_self hγ0.le (by exact_mod_cast (by omega : 1 ≤ 4 * (b_star + 2)))
  have hxγ_ge2000 : (2000 : ℝ) ≤ x ^ γ :=
    hxη_ge2000.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 hη_le_γ)
  dsimp only
  set R := ⌈x ^ (16 * γ)⌉₊
  set L₁ := ⌈x ^ (3 * γ)⌉₊
  intro L M t hL hL_le hLM hM hM_log htL P_rem pp hS_mem hS_card p₀ hp₀ s hs_lo hs_hi block hblk_mem hblk_card hblk_disj
  have hS_pos : (0 : ℝ) < (pp.S.card : ℝ) := Nat.cast_pos.mpr pp.hS_ne.card_pos
  have hs_pos : 0 < s := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) := (Real.one_le_rpow hx_ge1 (by positivity)).trans hs_lo
    exact_mod_cast h1
  set Ω := Fintype.piFinset (fun _ : Fin s => pp.S ×ˢ pp.S)
  have hΩ_card : (Ω.card : ℝ) = (pp.S.card : ℝ) ^ (2 * s) := by
    dsimp only [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_product, Nat.cast_pow, Nat.cast_mul, ← sq, ← pow_mul]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩ_card]; positivity
  -- Verify pigeonhole bound `(L₁ + 1) * M' < 2 ^ L₁` for every ω ∈ Ω and every (idx, j)
  have hpig_all : ∀ ω ∈ Ω, ∀ (idx : Fin (2 * s)) (j : Fin b_star),
      (L₁ + 1) * prefixMod x H₀ γ M ω idx j < 2 ^ L₁ := fun ω hω idx j =>
    good_draw_pig_bound hx100 hγ0 hCM hCdyad hηa_pos rfl rfl hCall_le hlogx_le_η h2η_ge1
      hη_le_γ hxγ_ge2000 hb_pos hL hM hM_log hs_hi pp.S hS_mem ω hω idx j
  -- Define the three bad sets on Ω: B_coset, B_rep, B_row
  set D := ratioSubgroup M pp.S pp.hS_cop
  set B_coset := Ω.filter (fun ω =>
    ¬ ∀ d ∈ D, ∃ choice : Fin s → Bool,
      (∏ i : Fin s, ((if choice i then (ω i).2 else (ω i).1 : ℕ) : ZMod M)) =
      ((p₀ : ZMod M) ^ s) * (d : ZMod M))
  set B_rep := Ω.filter (fun ω =>
    (∃ u v : Fin (2 * s), u ≠ v ∧ flatDraw ω u = flatDraw ω v) ∨
    (∃ u v : Fin (2 * s), u ≠ v ∧ ¬ Nat.Coprime (bigPart x H₀ γ (flatDraw ω u)) (bigPart x H₀ γ (flatDraw ω v))))
  set B_row := Ω.filter (fun ω =>
    ∃ (idx : Fin (2 * s)) (j : Fin b_star),
      j.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length ∧
      let q := posPrime x H₀ γ ω idx j
      let M' := prefixMod x H₀ γ M ω idx j
      ¬ ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
          ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
            ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) M') = g)
  -- Bound 1: |B_coset| ≤ (1/4) |Ω| via Lemma 5.3
  have hB_coset : (B_coset.card : ℝ) ≤ (1 / 4 : ℝ) * (Ω.card : ℝ) :=
    hcov_lem x hx1 L M t hM hM_log hLM htL H₀ P_rem pp p₀ hp₀ s hs_lo hs_hi
  have hΩ_factor : (Ω.card : ℝ) = (pp.S.card : ℝ) * (pp.S.card : ℝ) ^ (2 * s - 1) := by
    rw [hΩ_card, ← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega]
  -- Bound 2: |B_rep| ≤ (1/4) |Ω|
  have hB_rep : (B_rep.card : ℝ) ≤ (1 / 4 : ℝ) * (Ω.card : ℝ) :=
    good_draw_rep_bound hx100 hγ0 hγ_small hH₀_ge hδ_small hCM hCdyad hb_pos hηa_pos rfl
      hCall_le h2η_ge1 hη_le_γ hxγ_ge2000 hL hL_le hs_pos hs_hi pp.S hS_mem hS_card
  -- Bound 3: |B_row| ≤ (1/4) |Ω| via AstraShunia.bad_prefix_bound + dyadic_bad_reciprocal_sum!
  have hB_row : (B_row.card : ℝ) ≤ (1 / 4 : ℝ) * (Ω.card : ℝ) := by
    let badAt : (Fin s → ℕ × ℕ) → Fin (2 * s) → Fin b_star → Prop := fun ω idx j =>
      j.1 < (bigPrimeList x H₀ γ (flatDraw ω idx)).length ∧
      let q := posPrime x H₀ γ ω idx j
      let M' := prefixMod x H₀ γ M ω idx j
      ¬ ∀ t_ret : Finset (Fin R), R ≤ t_ret.card + ⌊x ^ (γ / 2)⌋₊ →
          ∀ g : (ZMod q)ˣ, ∃ u ⊆ t_ret,
            ∏ i ∈ u, modLabelUnit q (blockRatio (block (lexIdx idx j) i) M') = g
    have hsub_row : B_row ⊆ (Finset.univ : Finset (Fin (2 * s) × Fin b_star)).biUnion
        (fun ij => Ω.filter (fun ω => badAt ω ij.1 ij.2)) := by
      intro ω hω
      obtain ⟨hωΩ, idx, j, hj, hbad⟩ := Finset.mem_filter.mp hω
      exact Finset.mem_biUnion.mpr ⟨(idx, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hωΩ, hj, hbad⟩⟩
    have hrow_ij : ∀ ij : Fin (2 * s) × Fin b_star,
        ((Ω.filter (fun ω => badAt ω ij.1 ij.2)).card : ℝ) ≤
          ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x)) *
            (pp.S.card : ℝ) ^ (2 * s - 1) := by
      intro ⟨idx, j⟩
      change (((Fintype.piFinset (fun _ : Fin s => pp.S ×ˢ pp.S)).filter (fun ω => badAt ω idx j)).card : ℝ) ≤ _
      refine card_pi_bad_draw pp.S idx (fun ω => badAt ω idx j)
        ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x))
        fun ω₀ hω₀ =>
          row_fiber_bad_bound hx100 hγ0 hCdyad hxγ_ge2000 hL hM pp.S hS_mem block hblk_mem hblk_card
            hblk_disj (hdyad x hx2) hpig_all idx j ω₀ hω₀
    -- Sum hrow_ij over all 2 * s * b_star positions and compare to (1/4) |Ω|
    have hcard_row : (B_row.card : ℝ) ≤
        ((2 * s * b_star : ℕ) : ℝ) *
          ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x)) *
          (pp.S.card : ℝ) ^ (2 * s - 1) := by
      have h1 : (B_row.card : ℝ) ≤ ∑ ij : Fin (2 * s) × Fin b_star,
          ((Ω.filter (fun ω => badAt ω ij.1 ij.2)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_row).trans Finset.card_biUnion_le
      calc (B_row.card : ℝ)
          ≤ ∑ _ij : Fin (2 * s) × Fin b_star,
              ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x)) *
                (pp.S.card : ℝ) ^ (2 * s - 1) := h1.trans (Finset.sum_le_sum fun ij _ => hrow_ij ij)
        _ = ((2 * s * b_star : ℕ) : ℝ) *
              (((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x)) *
                (pp.S.card : ℝ) ^ (2 * s - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul]
        _ = _ := by ring
    have hrow_small :
        ((2 * s * b_star : ℕ) : ℝ) *
          ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x)) ≤
        (1 / 4 : ℝ) * (pp.S.card : ℝ) :=
      good_draw_row_arith hx100 hγ0 hδ_small hCM hCdyad hb_pos hηa_pos rfl rfl hCall_le
        hlogx_le_η h2η_ge1 hs_hi hS_card
    calc (B_row.card : ℝ)
        ≤ (((2 * s * b_star : ℕ) : ℝ) *
            ((6 * x / (L : ℝ)) * (2 * Real.log x) ^ b_star * (C_dyad * x ^ (-(4 * γ)) * Real.log x))) *
            (pp.S.card : ℝ) ^ (2 * s - 1) := hcard_row
      _ ≤ ((1 / 4 : ℝ) * (pp.S.card : ℝ)) * (pp.S.card : ℝ) ^ (2 * s - 1) :=
          mul_le_mul_of_nonneg_right hrow_small (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / 4 : ℝ) * (Ω.card : ℝ) := by rw [mul_assoc, hΩ_factor]
  -- Union of all three bad sets has card ≤ (3/4) |Ω| < |Ω|, so a good ω ∈ Ω exists!
  have hbad_lt : ((B_coset ∪ B_rep ∪ B_row).card : ℝ) < (Ω.card : ℝ) := by
    have h1n : (B_coset ∪ B_rep ∪ B_row).card ≤ B_coset.card + B_rep.card + B_row.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1 : ((B_coset ∪ B_rep ∪ B_row).card : ℝ) ≤ (B_coset.card : ℝ) + (B_rep.card : ℝ) + (B_row.card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h1n
      rwa [Nat.cast_add, Nat.cast_add] at this
    linarith only [h1, hB_coset, hB_rep, hB_row, hΩ_pos]
  have hgood_ne : (Ω \ (B_coset ∪ B_rep ∪ B_row)).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hltN : (B_coset ∪ B_rep ∪ B_row).card < Ω.card := (Nat.cast_lt (α := ℝ)).mp hbad_lt
    have hsub : B_coset ∪ B_rep ∪ B_row ⊆ Ω :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨ω, hω⟩ := hgood_ne
  obtain ⟨hωΩ, hnot⟩ := Finset.mem_sdiff.mp hω
  have hnot_cos : ω ∉ B_coset := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot_rep : ω ∉ B_rep := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot_row : ω ∉ B_row := fun h => hnot (Finset.mem_union_right _ h)
  refine ⟨ω, fun i => Finset.mem_product.mp (Fintype.mem_piFinset.mp hωΩ i), ?_, ?_, ?_, ?_⟩
  · by_contra hfail
    exact hnot_cos (Finset.mem_filter.mpr ⟨hωΩ, hfail⟩)
  · intro u v hEq
    by_contra huv
    exact hnot_rep (Finset.mem_filter.mpr ⟨hωΩ, Or.inl ⟨u, v, huv, hEq⟩⟩)
  · intro u v huv
    by_contra hnc
    exact hnot_rep (Finset.mem_filter.mpr ⟨hωΩ, Or.inr ⟨u, v, huv, hnc⟩⟩)
  · intro idx j hj
    refine ⟨hpig_all ω hωΩ idx j, ?_⟩
    by_contra hfail
    exact hnot_row (Finset.mem_filter.mpr ⟨hωΩ, idx, j, hj, hfail⟩)

/-! ### Part 4: Proposition 7.1 (Deterministic assembly of `v` and `u`) -/

/-- Deterministic triangular row-replacement loop for Proposition 7.1 (Step 8). -/
private lemma sequential_row_swaps
    {K_rows R : ℕ} (n_0 u_prod : ℕ) (v_keep : Finset ℕ)
    (t_ret : Finset (Fin K_rows × Fin R))
    (U V : Fin K_rows → Fin R → Finset ℕ)
    (active : Fin K_rows → Prop) (qOf : Fin K_rows → ℕ)
    (ratioUnit : ∀ pos : Fin K_rows, Fin R → (ZMod (qOf pos))ˣ)
    (hdisj : ∀ swaps : Fin K_rows → Finset (Fin R),
      Disjoint v_keep (t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2)))
    (hpw : ∀ swaps : Fin K_rows → Finset (Fin R),
      (t_ret : Set (Fin K_rows × Fin R)).PairwiseDisjoint
        (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2))
    (hhold : ∀ pos' pos : Fin K_rows, pos'.1 < pos.1 → active pos' →
      ∀ i : Fin R, (∏ p ∈ U pos i, p) ≡ (∏ p ∈ V pos i, p) [MOD qOf pos'])
    (hprime : ∀ pos : Fin K_rows, active pos → (qOf pos).Prime)
    (hcop : ∀ (swaps : Fin K_rows → Finset (Fin R)) (pos : Fin K_rows),
      active pos →
      Nat.Coprime (n_0 * (∏ p ∈ v_keep ∪ t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2), p) * u_prod) (qOf pos))
    (hratio : ∀ (pos : Fin K_rows), active pos → ∀ i : Fin R,
      (ratioUnit pos i : ZMod (qOf pos)) * ((∏ p ∈ V pos i, p : ℕ) : ZMod (qOf pos)) =
      ((∏ p ∈ U pos i, p : ℕ) : ZMod (qOf pos)))
    (hcov : ∀ (pos : Fin K_rows), active pos →
      ∀ g : (ZMod (qOf pos))ˣ,
        ∃ u ⊆ (Finset.univ : Finset (Fin R)).filter (fun i => (pos, i) ∈ t_ret),
          ∏ i ∈ u, ratioUnit pos i = g) :
    ∃ swaps : Fin K_rows → Finset (Fin R),
      ∀ pos : Fin K_rows, active pos →
        qOf pos ∣ n_0 * (∏ p ∈ v_keep ∪ t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2), p) * u_prod + 1 := by
  let vOf : (Fin K_rows → Finset (Fin R)) → Finset ℕ := fun swaps =>
    v_keep ∪ t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2)
  have hind : ∀ k : ℕ, k ≤ K_rows →
      ∃ swaps : Fin K_rows → Finset (Fin R),
        (∀ pos : Fin K_rows, k ≤ pos.1 → swaps pos = ∅) ∧
        (∀ pos : Fin K_rows, pos.1 < k → active pos →
          qOf pos ∣ n_0 * (∏ p ∈ vOf swaps, p) * u_prod + 1) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => ∅, fun _ _ => rfl, fun _ h => by omega⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨swaps, hsw_zero, hsw_ok⟩ := ih (by omega)
      let pos_k : Fin K_rows := ⟨k, by omega⟩
      by_cases hact_k : active pos_k
      · set q := qOf pos_k
        haveI : Fact q.Prime := ⟨hprime pos_k hact_k⟩
        set n_cur : ℕ := n_0 * (∏ p ∈ vOf swaps, p) * u_prod
        have hncop : Nat.Coprime n_cur q := hcop swaps pos_k hact_k
        let g : (ZMod q)ˣ := -(ZMod.unitOfCoprime n_cur hncop)⁻¹
        obtain ⟨u, hu_sub_row, hu_prod⟩ := hcov pos_k hact_k g
        let swaps' : Fin K_rows → Finset (Fin R) := Function.update swaps pos_k u
        refine ⟨swaps', fun pos hpos => ?_, fun pos hpos hact => ?_⟩
        · have hne : pos ≠ pos_k := fun h => by subst h; dsimp only [pos_k] at hpos; omega
          simp [swaps', hne, hsw_zero pos (by omega)]
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hpos) with hlt | heq
          · have hv_mod : (∏ p ∈ vOf swaps', p) ≡ (∏ p ∈ vOf swaps, p) [MOD qOf pos] := by
              dsimp only [vOf]
              rw [Finset.prod_union (hdisj swaps'), Finset.prod_union (hdisj swaps),
                Finset.prod_biUnion (hpw swaps'), Finset.prod_biUnion (hpw swaps)]
              refine Nat.ModEq.mul_left _ (Nat.ModEq.prod fun x _ => ?_)
              by_cases hx : x.1 = pos_k
              · rw [hx]
                have hsw0 : swaps pos_k = ∅ := hsw_zero pos_k le_rfl
                simp only [swaps', Function.update_self, hsw0, Finset.notMem_empty, ↓reduceIte]
                split_ifs
                · exact hhold pos pos_k hlt hact x.2
                · exact Nat.ModEq.refl _
              · simp only [swaps', Function.update_of_ne hx]
                exact Nat.ModEq.refl _
            have hfull_mod : n_0 * (∏ p ∈ vOf swaps', p) * u_prod + 1 ≡
                n_0 * (∏ p ∈ vOf swaps, p) * u_prod + 1 [MOD qOf pos] :=
              (((hv_mod.mul_left n_0).mul_right _).add_right 1)
            exact (hfull_mod.dvd_iff dvd_rfl).mpr (hsw_ok pos hlt hact)
          · have hpos_eq : pos = pos_k := Fin.ext heq
            subst hpos_eq
            change q ∣ n_0 * (∏ p ∈ vOf swaps', p) * u_prod + 1
            rw [← ZMod.natCast_eq_zero_iff]
            have hg_val : (g : ZMod q) = ∏ i ∈ u, (ratioUnit pos_k i : ZMod q) := by
              rw [← hu_prod]
              simpa only [Units.coeHom_apply] using map_prod (Units.coeHom (ZMod q)) (ratioUnit pos_k) u
            have hu_as_tret : (∏ i ∈ u, (ratioUnit pos_k i : ZMod q)) =
                ∏ x ∈ t_ret, if x.1 = pos_k ∧ x.2 ∈ u then (ratioUnit pos_k x.2 : ZMod q) else 1 := by
              rw [← Finset.prod_filter]
              let f : Fin R → Fin K_rows × Fin R := fun i => (pos_k, i)
              have hfinj : Function.Injective f := fun a b h => (Prod.mk.inj h).2
              have himg : u.image f = t_ret.filter (fun x => x.1 = pos_k ∧ x.2 ∈ u) := by
                ext ⟨p', i'⟩
                simp only [Finset.mem_image, Finset.mem_filter, f, Prod.mk.injEq]
                constructor
                · rintro ⟨i, hi, rfl, rfl⟩
                  exact ⟨(Finset.mem_filter.mp (hu_sub_row hi)).2, rfl, hi⟩
                · rintro ⟨_, rfl, hi⟩; exact ⟨i', hi, rfl, rfl⟩
              rw [← himg, Finset.prod_image (fun _ _ _ _ h => hfinj h)]
            have hv_ratio : ((∏ p ∈ vOf swaps', p : ℕ) : ZMod q) =
                ((∏ p ∈ vOf swaps, p : ℕ) : ZMod q) * (g : ZMod q) := by
              dsimp only [vOf]
              rw [Finset.prod_union (hdisj swaps'), Finset.prod_union (hdisj swaps),
                Finset.prod_biUnion (hpw swaps'), Finset.prod_biUnion (hpw swaps),
                Nat.cast_mul, Nat.cast_mul, hg_val, hu_as_tret, mul_assoc]
              congr 1
              rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun x _ => ?_
              rcases x with ⟨x1, x2⟩
              by_cases hx : x1 = pos_k
              · subst hx
                have hsw0 : swaps pos_k = ∅ := hsw_zero pos_k le_rfl
                simp only [swaps', Function.update_self, hsw0, Finset.notMem_empty, ↓reduceIte, true_and]
                by_cases hxu : x2 ∈ u
                · simp only [hxu, ↓reduceIte]
                  rw [mul_comm, hratio pos_k hact_k x2]
                · simp only [hxu, ↓reduceIte, mul_one]
              · simp only [swaps', Function.update_of_ne hx, hx, false_and, ↓reduceIte, mul_one]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one, hv_ratio]
            have hncur_val : (n_0 : ZMod q) * ((∏ p ∈ vOf swaps, p : ℕ) : ZMod q) * (u_prod : ZMod q) =
                (ZMod.unitOfCoprime n_cur hncop : ZMod q) := by
              rw [ZMod.coe_unitOfCoprime]; dsimp only [n_cur]; push_cast; rfl
            calc (n_0 : ZMod q) * (((∏ p ∈ vOf swaps, p : ℕ) : ZMod q) * (g : ZMod q)) * (u_prod : ZMod q) + 1
                = ((n_0 : ZMod q) * ((∏ p ∈ vOf swaps, p : ℕ) : ZMod q) * (u_prod : ZMod q)) * (g : ZMod q) + 1 := by ring
              _ = (ZMod.unitOfCoprime n_cur hncop : ZMod q) * (g : ZMod q) + 1 := by rw [hncur_val]
              _ = 0 := by
                  dsimp only [g]
                  rw [Units.val_neg, mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, neg_add_cancel]
      · refine ⟨swaps, fun pos hpos => hsw_zero pos (by omega), fun pos hpos hact => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hpos) with hlt | heq
        · exact hsw_ok pos hlt hact
        · exact absurd (show active pos_k by convert hact; exact Fin.ext heq.symm) hact_k
  obtain ⟨swaps, _, hok⟩ := hind K_rows le_rfl
  exact ⟨swaps, fun pos hact => hok pos pos.2 hact⟩

private lemma prod_dvd_of_pw_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hc : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)))
    (hd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hc (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (hc.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- **Proposition 7.1 (`prop_assembly`, eq. (7.2))**:
Given a reserve list `F`, a pool `B_pool ⊆ F`, a pruned correction pool `pp` (`pp.S ⊆ P_rem`,
disjoint from `F`), `h ≥ x^(22 γ)` reference factors `v_0 ⊆ B_pool` coprime to `M`,
`s ∈ [x^(2 γ), 2 x^(2 γ)]`, `p₀ ∈ pp.S`, coprime seed `n_0`, and target `y ∈ (ZMod M)ˣ`
satisfying the coset condition `y / v_0 ∈ p₀^s D`, there exist disjoint `v_set ⊆ F` (`card = h`,
`≤ C_rep x^(21 γ)` replacements outside `B_pool`) and `u_set ⊆ pp.S` (`card = s`) such that:
1. `(∏ v_set) * (∏ u_set) ≡ y [MOD M]`, and
2. `bigPart x H₀ γ p ∣ n_0 * (∏ v_set) * (∏ u_set) + 1` for every `p ∈ u_set`. -/
theorem prop_assembly
    (hPI : HasPrimeIdealBound)
    {γ H₀ δ C_M : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000)
    (hH₀_ge : 40 ≤ H₀) (hδ0 : 0 < δ) (hδ_small : δ < γ / 40) (hCM : 0 < C_M) :
    ∃ C_rep x₀ : ℝ, 0 < C_rep ∧ 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ L M t : ℕ, 0 < L → (L : ℝ) ≤ x ^ (1 / 7 : ℝ) →
          ∀ (hLM : L ∣ M), 0 < M → Real.log (M : ℝ) ≤ C_M * x ^ γ →
          ∀ (htL : Nat.Coprime t L) (F P_rem : Finset ℕ),
            Disjoint F P_rem →
            (∀ p ∈ F, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L]) →
            ∀ (pp : PrunedPool x γ H₀ L M t hLM htL P_rem),
              (pp.K₀ : ℝ) ≤ 33 * x ^ δ →
              (∀ p ∈ pp.S,
                p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L] ∧
                Squarefree (bigPart x H₀ γ p) ∧
                Nat.Coprime L (bigPart x H₀ γ p) ∧
                (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
                ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 - γ)) →
              x ^ (1 - δ) / (2 * (L : ℝ)) ≤ (pp.S.card : ℝ) →
              ∀ B_pool : Finset ℕ, B_pool ⊆ F →
                C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ ((F \ B_pool).card : ℝ) →
                ∀ v_0 : Finset ℕ, v_0 ⊆ B_pool →
                  (∀ p ∈ v_0, Nat.Coprime p M) →
                  x ^ (22 * γ) ≤ (v_0.card : ℝ) →
                  ∀ p₀ ∈ pp.S, ∀ s : ℕ, x ^ (2 * γ) ≤ (s : ℝ) → (s : ℝ) ≤ 2 * x ^ (2 * γ) →
                    ∀ n_0 : ℕ, 0 < n_0 →
                      (∀ p ∈ pp.S, Nat.Coprime n_0 (bigPart x H₀ γ p)) →
                      ∀ y : (ZMod M)ˣ,
                        (∃ d ∈ ratioSubgroup M pp.S pp.hS_cop,
                          (y : ZMod M) = (∏ p ∈ v_0, (p : ZMod M)) * ((p₀ : ZMod M) ^ s) * (d : ZMod M)) →
                        ∃ v_set u_set : Finset ℕ,
                          v_set ⊆ F ∧ u_set ⊆ pp.S ∧ Disjoint v_set u_set ∧
                          v_set.card = v_0.card ∧ u_set.card = s ∧
                          ((v_0 \ v_set).card : ℝ) ≤ C_rep * x ^ (21 * γ) ∧
                          v_set \ v_0 ⊆ F \ B_pool ∧
                          (∀ p ∈ v_set, Nat.Coprime p M) ∧
                          (∏ p ∈ v_set, (p : ZMod M)) * (∏ p ∈ u_set, (p : ZMod M)) = (y : ZMod M) ∧
                          (∀ p ∈ u_set, bigPart x H₀ γ p ∣ n_0 * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) + 1) := by
  obtain ⟨x₁, hx₁, hdraws⟩ := exists_good_pair_draws hPI hγ0 hγ_small hH₀_ge hδ0 hδ_small hCM
  set b_star : ℕ := ⌈2 / (H₀ * γ)⌉₊
  have hb_pos : 0 < b_star := Nat.one_le_ceil_iff.mpr (by positivity)
  let C_rep : ℝ := 16 * (b_star : ℝ) + 1
  have hCrep_pos : 0 < C_rep := by dsimp only [C_rep]; positivity
  -- Threshold x₀ ensuring C_rep ≤ x^γ and 132 x^δ + 1 ≤ x^(γ/2)
  let K_thr : ℝ := max C_rep 200
  let x₀ : ℝ := max (max x₁ 100) (K_thr ^ (4 / γ))
  refine ⟨C_rep, x₀, hCrep_pos, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro x hx L M t hL hL_le hLM hM hM_log htL F P_rem hdisj_FP hF_mem pp hK₀_le hS_mem hS_card
    B_pool hB_sub hF_free_card v_0 hv0_sub hv0_cop hv0_card p₀ hp₀ s hs_lo hs_hi n_0 _hn0_pos hn0_cop_Q y hcoset
  have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hK_le : K_thr ≤ x ^ (γ / 4) := by
    have h1 : K_thr ^ (4 / γ) ≤ x := (le_max_right _ _).trans hx
    have hKp : 0 < K_thr := by dsimp only [K_thr]; positivity
    calc K_thr = (K_thr ^ (4 / γ)) ^ (γ / 4) := by
          rw [← Real.rpow_mul hKp.le, show (4 / γ) * (γ / 4) = 1 by field_simp [hγ0.ne'], Real.rpow_one]
      _ ≤ x ^ (γ / 4) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hCrep_le_xγ : C_rep ≤ x ^ γ := by
    have h1 : C_rep ≤ K_thr := le_max_left _ _
    have h2 : x ^ (γ / 4) ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
    linarith only [h1, hK_le, h2]
  have h132_le_fl : 4 * pp.K₀ ≤ ⌊x ^ (γ / 2)⌋₊ := by
    have h1 : (4 * pp.K₀ : ℝ) + 1 ≤ x ^ (γ / 2) := by
      have h200 : (200 : ℝ) ≤ x ^ (γ / 4) := (le_max_right _ _).trans hK_le
      have hδ_le : x ^ δ ≤ x ^ (γ / 4) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hδ_small, hγ0])
      have hsq : x ^ (γ / 4) * x ^ (γ / 4) = x ^ (γ / 2) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      have hxδ_ge1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx_ge1 hδ0.le
      nlinarith only [hK₀_le, h200, hδ_le, hsq, hxδ_ge1]
    have h2 : ((4 * pp.K₀ : ℕ) : ℝ) ≤ x ^ (γ / 2) := by push_cast; linarith only [h1]
    exact Nat.le_floor h2
  set R := ⌈x ^ (16 * γ)⌉₊
  set L₁ := ⌈x ^ (3 * γ)⌉₊
  set K_rows := 2 * s * b_star
  have hKRL_le : ((K_rows * R * L₁ : ℕ) : ℝ) ≤ C_rep * x ^ (21 * γ) := by
    have hR_hi : (R : ℝ) ≤ 2 * x ^ (16 * γ) := by
      have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le (16 * γ))
      have h2 : (1 : ℝ) ≤ x ^ (16 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
      linarith only [h1, h2]
    have hL₁_hi : (L₁ : ℝ) ≤ 2 * x ^ (3 * γ) := by
      have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le (3 * γ))
      have h2 : (1 : ℝ) ≤ x ^ (3 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
      linarith only [h1, h2]
    have hK_hi : (K_rows : ℝ) ≤ 4 * (b_star : ℝ) * x ^ (2 * γ) := by
      dsimp only [K_rows]; push_cast; nlinarith only [hs_hi, Nat.cast_nonneg (α := ℝ) b_star]
    push_cast
    calc (K_rows : ℝ) * (R : ℝ) * (L₁ : ℝ)
        ≤ (4 * (b_star : ℝ) * x ^ (2 * γ)) * (2 * x ^ (16 * γ)) * (2 * x ^ (3 * γ)) :=
          mul_le_mul (mul_le_mul hK_hi hR_hi (by positivity) (by positivity)) hL₁_hi (by positivity) (by positivity)
      _ = 16 * (b_star : ℝ) * (x ^ (2 * γ) * x ^ (16 * γ) * x ^ (3 * γ)) := by ring
      _ = 16 * (b_star : ℝ) * x ^ (21 * γ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
      _ ≤ C_rep * x ^ (21 * γ) := mul_le_mul_of_nonneg_right (by dsimp only [C_rep]; linarith) (by positivity)
  -- Step 1: Reserve K_rows * R disjoint blocks of size L₁ in (F \ B_pool) coprime to M
  set F_free := (F \ B_pool).filter (fun p => Nat.Coprime p M)
  have hF_free_ge : K_rows * R * L₁ ≤ F_free.card := by
    set B_nc := (F \ B_pool).filter (fun p => ¬ Nat.Coprime p M)
    have hBnc_sub : B_nc ⊆ M.primeFactors := fun p hp => by
      obtain ⟨hpF, hnc⟩ := Finset.mem_filter.mp hp
      have hpr := (hF_mem p (Finset.mem_sdiff.mp hpF).1).1
      exact Nat.mem_primeFactors.mpr ⟨hpr, by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), hM.ne'⟩
    have hBnc_le : (B_nc.card : ℝ) ≤ 2 * C_M * x ^ γ :=
      (by exact_mod_cast Finset.card_le_card hBnc_sub : (B_nc.card : ℝ) ≤ (M.primeFactors.card : ℝ)).trans
        ((primeFactors_card_le_two_log hM).trans (by linarith only [hM_log]))
    have hsum := Finset.card_filter_add_card_filter_not (s := F \ B_pool) (p := fun p => Nat.Coprime p M)
    have hcast : (F_free.card : ℝ) + (B_nc.card : ℝ) = ((F \ B_pool).card : ℝ) := by exact_mod_cast hsum
    have hge : ((K_rows * R * L₁ : ℕ) : ℝ) ≤ (F_free.card : ℝ) := by
      linarith only [hKRL_le, hF_free_card, hBnc_le, hcast]
    exact_mod_cast hge
  obtain ⟨block, hblk_sub, hblk_card, hblk_disj⟩ := split_into_disjoint_blocks hF_free_ge
  -- Step 2: Obtain good draw ω ∈ (S × S)^s via exists_good_pair_draws
  obtain ⟨ω, hω_mem, hω_cov, hω_inj, hω_cop, hω_rows⟩ :=
    hdraws x hx1 L M t hL hL_le hLM hM hM_log htL P_rem pp hS_mem hS_card p₀ hp₀ s hs_lo hs_hi block
      (fun pos i ℓ hℓ => by
        have hm := Finset.mem_filter.mp (hblk_sub pos i hℓ)
        have hf := hF_mem ℓ (Finset.mem_sdiff.mp hm.1).1
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hm.2⟩)
      hblk_card (fun pos i₁ i₂ hne => hblk_disj pos i₁ pos i₂ fun h => hne (Prod.mk.inj h).2)
  -- Step 3: Index all K_rows positions linearly and define block pairs (U, V)
  let idxOf : Fin K_rows → Fin (2 * s) := fun pos => ⟨pos.1 / b_star, by
    have := pos.2; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)⟩
  let jOf : Fin K_rows → Fin b_star := fun pos => ⟨pos.1 % b_star, Nat.mod_lt _ hb_pos⟩
  have hlex_id : ∀ pos : Fin K_rows, lexIdx (idxOf pos) (jOf pos) = pos := fun pos =>
    Fin.ext (by dsimp only [lexIdx, idxOf, jOf]; rw [mul_comm, Nat.div_add_mod])
  let active : Fin K_rows → Prop := fun pos =>
    (jOf pos).1 < (bigPrimeList x H₀ γ (flatDraw ω (idxOf pos))).length
  let qOf : Fin K_rows → ℕ := fun pos => posPrime x H₀ γ ω (idxOf pos) (jOf pos)
  let MOf : Fin K_rows → ℕ := fun pos => prefixMod x H₀ γ M ω (idxOf pos) (jOf pos)
  let U : Fin K_rows → Fin R → Finset ℕ := fun pos i =>
    if active pos then (chooseBlockPair (block pos i) (MOf pos)).1 else ∅
  let V : Fin K_rows → Fin R → Finset ℕ := fun pos i =>
    if active pos then (chooseBlockPair (block pos i) (MOf pos)).2 else ∅
  have hω_S : ∀ u : Fin (2 * s), flatDraw ω u ∈ pp.S := fun u => by
    dsimp only [flatDraw]; split_ifs; exact (hω_mem _).1; exact (hω_mem _).2
  have hMOf_pos : ∀ pos : Fin K_rows, 0 < MOf pos := fun pos => by
    unfold MOf prefixMod
    refine Nat.mul_pos (Nat.mul_pos hM (Finset.prod_pos fun u _ =>
      Nat.pos_of_ne_zero (hS_mem _ (hω_S u)).2.2.2.2.1.ne_zero)) (Finset.prod_pos fun r _ => ?_)
    by_cases hr : r.1 < (bigPrimeList x H₀ γ (flatDraw ω (idxOf pos))).length
    · rw [List.getD_eq_getElem _ _ hr]
      exact (Nat.prime_of_mem_primeFactors ((mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hr))).pos
    · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; norm_num
  have hblk_cop_MOf : ∀ (pos : Fin K_rows) (i : Fin R), ∀ ℓ ∈ block pos i, Nat.Coprime ℓ (MOf pos) := by
    intro pos i ℓ hℓ
    have hm := Finset.mem_filter.mp (hblk_sub pos i hℓ)
    have hf := hF_mem ℓ (Finset.mem_sdiff.mp hm.1).1
    have hx1γ_lt : x ^ (1 - γ) < x / 2 := by
      have h2 : (2 : ℝ) < x ^ γ := by
        have h200 : (200 : ℝ) ≤ x ^ (γ / 4) := (le_max_right _ _).trans hK_le
        have hle : x ^ (γ / 4) ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
        linarith only [h200, hle]
      have h1 : 2 * x ^ (1 - γ) < x ^ γ * x ^ (1 - γ) :=
        mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hxpos _)
      rw [← Real.rpow_add hxpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one] at h1
      linarith only [h1]
    unfold MOf prefixMod
    refine (hm.2.mul_right (Nat.Coprime.prod_right fun u _ => ?_)).mul_right (Nat.Coprime.prod_right fun r _ => ?_)
    · refine hf.1.coprime_iff_not_dvd.mpr fun hd => ?_
      have hmem := Nat.mem_primeFactors.mpr ⟨hf.1, hd, (hS_mem _ (hω_S u)).2.2.2.2.1.ne_zero⟩
      linarith only [hf.2.1, hx1γ_lt, ((hS_mem _ (hω_S u)).2.2.2.2.2.2.2 ℓ hmem).2]
    · by_cases hr : r.1 < (bigPrimeList x H₀ γ (flatDraw ω (idxOf pos))).length
      · rw [List.getD_eq_getElem _ _ hr]
        have hpf := (mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hr)
        refine (Nat.coprime_primes hf.1 (Nat.prime_of_mem_primeFactors hpf)).mpr fun hEq => ?_
        have hle := ((hS_mem _ (hω_S (idxOf pos))).2.2.2.2.2.2.2 _ hpf).2
        rw [← hEq] at hle; linarith only [hf.2.1, hx1γ_lt, hle]
      · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; exact Nat.coprime_one_right _
  have hUV_spec : ∀ (pos : Fin K_rows) (i : Fin R),
      U pos i ⊆ block pos i ∧ V pos i ⊆ block pos i ∧ Disjoint (U pos i) (V pos i) ∧
      (U pos i).card = (V pos i).card ∧
      (∏ p ∈ U pos i, p) ≡ (∏ p ∈ V pos i, p) [MOD MOf pos] := by
    intro pos i
    dsimp only [U, V]
    split_ifs with hact
    · have hpig := (hω_rows (idxOf pos) (jOf pos) hact).1
      have hsp := chooseBlockPair_spec
        (fun ℓ hℓ => (hF_mem ℓ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i hℓ)).1).1).1)
        (hblk_card pos i) (hMOf_pos pos) (hblk_cop_MOf pos i) hpig
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    · exact ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _, rfl, Nat.ModEq.refl _⟩
  -- Step 4: Assign pairwise-disjoint subsets B' pos i ⊆ v_0 of card = (V pos i).card
  have hv0_ge : K_rows * R * L₁ ≤ v_0.card := by
    have h1 : ((K_rows * R * L₁ : ℕ) : ℝ) ≤ (v_0.card : ℝ) := by
      calc ((K_rows * R * L₁ : ℕ) : ℝ) ≤ C_rep * x ^ (21 * γ) := hKRL_le
        _ ≤ x ^ γ * x ^ (21 * γ) := mul_le_mul_of_nonneg_right hCrep_le_xγ (by positivity)
        _ = x ^ (22 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ (v_0.card : ℝ) := hv0_card
    exact_mod_cast h1
  obtain ⟨slot, hslot_sub, hslot_card, hslot_disj⟩ := split_into_disjoint_blocks hv0_ge
  have hex_B' : ∀ pos i, ∃ b ⊆ slot pos i, b.card = (V pos i).card := fun pos i =>
    Finset.exists_subset_card_eq ((Finset.card_le_card (hUV_spec pos i).2.1).trans
      ((hblk_card pos i).trans (hslot_card pos i).symm).le)
  let B' : Fin K_rows → Fin R → Finset ℕ := fun pos i => (hex_B' pos i).choose
  have hB'_sub : ∀ pos i, B' pos i ⊆ v_0 := fun pos i => (hex_B' pos i).choose_spec.1.trans (hslot_sub pos i)
  have hB'_card : ∀ pos i, (B' pos i).card = (V pos i).card := fun pos i => (hex_B' pos i).choose_spec.2
  have hB'_disj : ∀ p₁ i₁ p₂ i₂, (p₁, i₁) ≠ (p₂, i₂) → Disjoint (B' p₁ i₁) (B' p₂ i₂) := fun p₁ i₁ p₂ i₂ hne =>
    (hslot_disj p₁ i₁ p₂ i₂ hne).mono (hex_B' p₁ i₁).choose_spec.1 (hex_B' p₂ i₂).choose_spec.1
  -- Step 5: Apply Lemma 5.4 (`lem_delete_sublist`) to labels (∏ V)/(∏ B') in G_t modulo D
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : NeZero L := ⟨hL.ne'⟩
  set Gt := subgroupGt hLM t htL
  set D := ratioSubgroup M pp.S pp.hS_cop
  let prodUnit : Finset ℕ → (ZMod M)ˣ := fun T =>
    ∏ p ∈ T, if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
  have hprodUnit_val : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Coprime p M) →
      ((prodUnit T : (ZMod M)ˣ) : ZMod M) = ∏ p ∈ T, (p : ZMod M) := fun T hT => by
    dsimp only [prodUnit]
    have hmp := map_prod (Units.coeHom (ZMod M))
      (fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1) T
    simp only [Units.coeHom_apply] at hmp
    rw [hmp]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [dif_pos (hT p hp), ZMod.coe_unitOfCoprime]
  have hV_cop : ∀ pos i, ∀ p ∈ V pos i, Nat.Coprime p M := fun pos i p hp =>
    (Finset.mem_filter.mp (hblk_sub pos i ((hUV_spec pos i).2.1 hp))).2
  have hU_cop : ∀ pos i, ∀ p ∈ U pos i, Nat.Coprime p M := fun pos i p hp =>
    (Finset.mem_filter.mp (hblk_sub pos i ((hUV_spec pos i).1 hp))).2
  have hB'_cop : ∀ pos i, ∀ p ∈ B' pos i, Nat.Coprime p M := fun pos i p hp =>
    hv0_cop p (hB'_sub pos i hp)
  have hlab_Gt : ∀ x : Fin K_rows × Fin R,
      prodUnit (V x.1 x.2) * (prodUnit (B' x.1 x.2))⁻¹ ∈ Gt := by
    intro ⟨pos, i⟩
    have hmodL : ∀ T : Finset ℕ, (∀ p ∈ T, p ≡ t [MOD L]) → (∀ p ∈ T, Nat.Coprime p M) →
        ZMod.unitsMap hLM (prodUnit T) = (ZMod.unitOfCoprime t htL) ^ T.card := by
      intro T hTmod hTcop
      apply Units.ext
      have hcoe : ((ZMod.unitsMap hLM (prodUnit T) : (ZMod L)ˣ) : ZMod L) =
          ZMod.castHom hLM (ZMod L) ((prodUnit T : (ZMod M)ˣ) : ZMod M) := rfl
      rw [hcoe, hprodUnit_val T hTcop, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, map_prod]
      calc ∏ p ∈ T, ZMod.castHom hLM (ZMod L) (p : ZMod M)
          = ∏ p ∈ T, (p : ZMod L) := Finset.prod_congr rfl fun p _ => by simp
        _ = ∏ _p ∈ T, (t : ZMod L) := Finset.prod_congr rfl fun p hp =>
            (ZMod.natCast_eq_natCast_iff p t L).mpr (hTmod p hp)
        _ = (t : ZMod L) ^ T.card := Finset.prod_const _
    have hVmod : ∀ p ∈ V pos i, p ≡ t [MOD L] := fun p hp =>
      (hF_mem p (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i ((hUV_spec pos i).2.1 hp))).1).1).2.2.2
    have hBmod : ∀ p ∈ B' pos i, p ≡ t [MOD L] := fun p hp =>
      (hF_mem p (hB_sub (hv0_sub (hB'_sub pos i hp)))).2.2.2
    show prodUnit (V pos i) * (prodUnit (B' pos i))⁻¹ ∈ subgroupGt hLM t htL
    unfold subgroupGt
    rw [Subgroup.mem_comap, map_mul, map_inv, hmodL _ hVmod (hV_cop pos i), hmodL _ hBmod (hB'_cop pos i),
      hB'_card pos i, mul_inv_cancel]
    exact Subgroup.one_mem _
  let labGt : Fin K_rows × Fin R → Gt := fun x => ⟨prodUnit (V x.1 x.2) * (prodUnit (B' x.1 x.2))⁻¹, hlab_Gt x⟩
  obtain ⟨t_ret, _, hprod_D, hret_card⟩ :=
    lem_delete_sublist (D.subgroupOf Gt) labGt (Finset.univ : Finset (Fin K_rows × Fin R))
  let t_row : Fin K_rows → Finset (Fin R) := fun pos =>
    (Finset.univ : Finset (Fin R)).filter (fun i => (pos, i) ∈ t_ret)
  have ht_row_card : ∀ pos : Fin K_rows, R ≤ (t_row pos).card + ⌊x ^ (γ / 2)⌋₊ := by
    intro pos
    let lost_row := (Finset.univ : Finset (Fin R)).filter (fun i => (pos, i) ∉ t_ret)
    have hlost_le : lost_row.card ≤ (Finset.univ \ t_ret).card := by
      refine Finset.card_le_card_of_injOn (fun i => (pos, i)) ?_ (fun a _ b _ h => (Prod.mk.inj h).2)
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hcomp_lt : (Finset.univ \ t_ret).card < (D.subgroupOf Gt).index := by
      have hle : t_ret.card ≤ (Finset.univ : Finset (Fin K_rows × Fin R)).card := Finset.card_le_univ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    have hlost_le_fl : lost_row.card ≤ ⌊x ^ (γ / 2)⌋₊ :=
      hlost_le.trans ((Nat.le_of_lt_succ (Nat.lt_succ_of_lt hcomp_lt)).trans (pp.hI_le.trans h132_le_fl))
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R)))
      (p := fun i => (pos, i) ∈ t_ret)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    change (t_row pos).card + lost_row.card = R at hsum
    omega
  -- Step 6: Define vOf swaps and prove all uniform invariants (card, subset, mod-M product)!
  let vOf : (Fin K_rows → Finset (Fin R)) → Finset ℕ := fun swaps =>
    (v_0 \ t_ret.biUnion (fun x => B' x.1 x.2)) ∪
    t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2)
  have hUV_sub_free : ∀ (x : Fin K_rows × Fin R) (b : Bool),
      (if b then U x.1 x.2 else V x.1 x.2) ⊆ F \ B_pool := fun x b => by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact (hUV_spec x.1 x.2).2.1.trans ((hblk_sub x.1 x.2).trans (Finset.filter_subset _ _))
    · exact (hUV_spec x.1 x.2).1.trans ((hblk_sub x.1 x.2).trans (Finset.filter_subset _ _))
  have hdisj_parts : ∀ swaps : Fin K_rows → Finset (Fin R),
      Disjoint (v_0 \ t_ret.biUnion (fun x => B' x.1 x.2))
        (t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2)) := fun swaps => by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hpB : p ∈ B_pool := hv0_sub (Finset.mem_sdiff.mp h1).1
    obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp h2
    by_cases hs : x.2 ∈ swaps x.1
    · rw [if_pos hs] at hpx
      exact (Finset.mem_sdiff.mp (hUV_sub_free x true hpx)).2 hpB
    · rw [if_neg hs] at hpx
      exact (Finset.mem_sdiff.mp (hUV_sub_free x false hpx)).2 hpB
  have hpw_B' : (t_ret : Set (Fin K_rows × Fin R)).PairwiseDisjoint (fun x => B' x.1 x.2) :=
    fun x₁ _ x₂ _ hne => hB'_disj x₁.1 x₁.2 x₂.1 x₂.2 hne
  have hpw_UV : ∀ swaps : Fin K_rows → Finset (Fin R),
      (t_ret : Set (Fin K_rows × Fin R)).PairwiseDisjoint
        (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2) := fun swaps x₁ _ x₂ _ hne => by
    have h1 : (if x₁.2 ∈ swaps x₁.1 then U x₁.1 x₁.2 else V x₁.1 x₁.2) ⊆ block x₁.1 x₁.2 := by
      split_ifs; exact (hUV_spec x₁.1 x₁.2).1; exact (hUV_spec x₁.1 x₁.2).2.1
    have h2 : (if x₂.2 ∈ swaps x₂.1 then U x₂.1 x₂.2 else V x₂.1 x₂.2) ⊆ block x₂.1 x₂.2 := by
      split_ifs; exact (hUV_spec x₂.1 x₂.2).1; exact (hUV_spec x₂.1 x₂.2).2.1
    exact (hblk_disj x₁.1 x₁.2 x₂.1 x₂.2 hne).mono h1 h2
  have hvOf_props : ∀ swaps : Fin K_rows → Finset (Fin R),
      vOf swaps ⊆ F ∧ (vOf swaps).card = v_0.card ∧
      ((v_0 \ vOf swaps).card : ℝ) ≤ C_rep * x ^ (21 * γ) ∧
      vOf swaps \ v_0 ⊆ F \ B_pool ∧ (∀ p ∈ vOf swaps, Nat.Coprime p M) := by
    intro swaps
    have hbiB_sub : t_ret.biUnion (fun x => B' x.1 x.2) ⊆ v_0 :=
      Finset.biUnion_subset.mpr fun x _ => hB'_sub x.1 x.2
    have hbiUV_free : t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2) ⊆ F \ B_pool :=
      Finset.biUnion_subset.mpr fun x _ => by
        by_cases hs : x.2 ∈ swaps x.1
        · rw [if_pos hs]; exact hUV_sub_free x true
        · rw [if_neg hs]; exact hUV_sub_free x false
    have hcard_eq : (t_ret.biUnion (fun x => if x.2 ∈ swaps x.1 then U x.1 x.2 else V x.1 x.2)).card =
        (t_ret.biUnion (fun x => B' x.1 x.2)).card := by
      rw [Finset.card_biUnion (hpw_UV swaps), Finset.card_biUnion hpw_B']
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [(hUV_spec x.1 x.2).2.2.2.1, hB'_card x.1 x.2]
      · rw [hB'_card x.1 x.2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.sdiff_subset.trans (hv0_sub.trans hB_sub))
        (hbiUV_free.trans Finset.sdiff_subset)
    · rw [Finset.card_union_of_disjoint (hdisj_parts swaps), hcard_eq,
        Finset.card_sdiff_add_card_eq_card hbiB_sub]
    · have hsdiff : v_0 \ vOf swaps ⊆ t_ret.biUnion (fun x => B' x.1 x.2) := fun p hp => by
        obtain ⟨hpv0, hpnot⟩ := Finset.mem_sdiff.mp hp
        by_contra hnotB
        exact hpnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpv0, hnotB⟩))
      have hcard_bi : (t_ret.biUnion (fun x => B' x.1 x.2)).card ≤ K_rows * R * L₁ := by
        rw [Finset.card_biUnion hpw_B']
        calc ∑ x ∈ t_ret, (B' x.1 x.2).card
            ≤ ∑ _x ∈ t_ret, L₁ := Finset.sum_le_sum fun x _ => by
              rw [hB'_card]; exact (Finset.card_le_card (hUV_spec x.1 x.2).2.1).trans (hblk_card x.1 x.2).le
          _ = t_ret.card * L₁ := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (K_rows * R) * L₁ := Nat.mul_le_mul_right L₁
              ((Finset.card_le_univ _).trans (by simp))
      exact (by exact_mod_cast (Finset.card_le_card hsdiff).trans hcard_bi :
        ((v_0 \ vOf swaps).card : ℝ) ≤ ((K_rows * R * L₁ : ℕ) : ℝ)).trans hKRL_le
    · intro p hp
      obtain ⟨hpv, hpnot⟩ := Finset.mem_sdiff.mp hp
      rcases Finset.mem_union.mp hpv with h1 | h2
      · exact absurd (Finset.mem_sdiff.mp h1).1 hpnot
      · exact hbiUV_free h2
    · intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hv0_cop p (Finset.mem_sdiff.mp h1).1
      · obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp h2
        split_ifs at hpx
        · exact hU_cop x.1 x.2 p hpx
        · exact hV_cop x.1 x.2 p hpx
  -- Mod-M product formula: ∏ vOf swaps = (∏ v_0) * (d_base : ZMod M) with d_base ∈ D, independent of swaps!
  have hvOf_modM_base :
      (∏ p ∈ vOf (fun _ => ∅), (p : ZMod M)) =
        (∏ p ∈ v_0, (p : ZMod M)) * (((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) : ZMod M) := by
    have hbiB_sub : t_ret.biUnion (fun x => B' x.1 x.2) ⊆ v_0 :=
      Finset.biUnion_subset.mpr fun x _ => hB'_sub x.1 x.2
    have hv0_split : (∏ p ∈ v_0, (p : ZMod M)) =
        (∏ p ∈ v_0 \ t_ret.biUnion (fun x => B' x.1 x.2), (p : ZMod M)) *
        (∏ x ∈ t_ret, ∏ p ∈ B' x.1 x.2, (p : ZMod M)) := by
      rw [← Finset.prod_biUnion hpw_B', ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hbiB_sub]
    have hvbase_split : (∏ p ∈ vOf (fun _ => ∅), (p : ZMod M)) =
        (∏ p ∈ v_0 \ t_ret.biUnion (fun x => B' x.1 x.2), (p : ZMod M)) *
        (∏ x ∈ t_ret, ∏ p ∈ V x.1 x.2, (p : ZMod M)) := by
      dsimp only [vOf]
      rw [Finset.prod_union (hdisj_parts (fun _ => ∅)), Finset.prod_biUnion (hpw_UV (fun _ => ∅))]
      simp
    have hlab_prod : (((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) : ZMod M) *
        (∏ x ∈ t_ret, ∏ p ∈ B' x.1 x.2, (p : ZMod M)) =
        ∏ x ∈ t_ret, ∏ p ∈ V x.1 x.2, (p : ZMod M) := by
      have h1 : (((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) : ZMod M) =
          ∏ x ∈ t_ret, ((prodUnit (V x.1 x.2) : (ZMod M)ˣ) : ZMod M) *
            (((prodUnit (B' x.1 x.2))⁻¹ : (ZMod M)ˣ) : ZMod M) := by
        have hcoe1 : ((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) =
            ∏ x ∈ t_ret, prodUnit (V x.1 x.2) * (prodUnit (B' x.1 x.2))⁻¹ :=
          map_prod Gt.subtype labGt t_ret
        rw [hcoe1]
        have hcoe2 := map_prod (Units.coeHom (ZMod M))
          (fun x : Fin K_rows × Fin R => prodUnit (V x.1 x.2) * (prodUnit (B' x.1 x.2))⁻¹) t_ret
        simpa only [Units.coeHom_apply, Units.val_mul] using hcoe2
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← hprodUnit_val (B' x.1 x.2) (hB'_cop x.1 x.2), ← hprodUnit_val (V x.1 x.2) (hV_cop x.1 x.2),
        mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hv0_split, hvbase_split]
    calc (∏ p ∈ v_0 \ t_ret.biUnion (fun x => B' x.1 x.2), (p : ZMod M)) *
            (∏ x ∈ t_ret, ∏ p ∈ V x.1 x.2, (p : ZMod M))
        = (∏ p ∈ v_0 \ t_ret.biUnion (fun x => B' x.1 x.2), (p : ZMod M)) *
            ((((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) : ZMod M) *
              (∏ x ∈ t_ret, ∏ p ∈ B' x.1 x.2, (p : ZMod M))) := by rw [hlab_prod]
      _ = _ := by ring
  have hvOf_modM_inv : ∀ swaps : Fin K_rows → Finset (Fin R),
      (∏ p ∈ vOf swaps, (p : ZMod M)) = ∏ p ∈ vOf (fun _ => ∅), (p : ZMod M) := by
    intro swaps
    dsimp only [vOf]
    rw [Finset.prod_union (hdisj_parts swaps), Finset.prod_union (hdisj_parts (fun _ => ∅)),
      Finset.prod_biUnion (hpw_UV swaps), Finset.prod_biUnion (hpw_UV (fun _ => ∅))]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [Finset.notMem_empty, ↓reduceIte]
    split_ifs
    · have hM_dvd : M ∣ MOf x.1 := by unfold MOf prefixMod; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hmod := (hUV_spec x.1 x.2).2.2.2.2.of_dvd hM_dvd
      simpa only [Nat.cast_prod] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    · rfl
  -- Step 7: Pick correction primes u_set ⊆ pp.S via coset coverage of ω!
  obtain ⟨d₀, hd₀_D, hy_eq⟩ := hcoset
  have hd_base_D : ((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) ∈ D := hprod_D
  set d_adj : (ZMod M)ˣ := d₀ * ((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ)⁻¹
  have hd_adj_D : d_adj ∈ D := D.mul_mem hd₀_D (D.inv_mem hd_base_D)
  obtain ⟨choice, hchoice⟩ := hω_cov d_adj hd_adj_D
  let u_fn : Fin s → ℕ := fun i => if choice i then (ω i).2 else (ω i).1
  have hu_inj : Function.Injective u_fn := fun i₁ i₂ hEq => by
    have hi1 := i₁.2; have hi2 := i₂.2
    have h1 : u_fn i₁ = flatDraw ω ⟨2 * i₁.1 + if choice i₁ then 1 else 0, by split_ifs <;> omega⟩ := by
      dsimp only [u_fn, flatDraw]
      cases choice i₁ <;> simp
      exact congrArg (fun k : Fin s => (ω k).2) (Fin.ext (by dsimp only; omega))
    have h2 : u_fn i₂ = flatDraw ω ⟨2 * i₂.1 + if choice i₂ then 1 else 0, by split_ifs <;> omega⟩ := by
      dsimp only [u_fn, flatDraw]
      cases choice i₂ <;> simp
      exact congrArg (fun k : Fin s => (ω k).2) (Fin.ext (by dsimp only; omega))
    have hidx := congrArg Fin.val (hω_inj (h1.symm.trans (hEq.trans h2)))
    dsimp only at hidx
    exact Fin.ext (by cases h1c : choice i₁ <;> cases h2c : choice i₂ <;> simp [h1c, h2c] at hidx <;> omega)
  set u_set : Finset ℕ := Finset.univ.image u_fn
  have hu_sub : u_set ⊆ pp.S := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [u_fn]; split_ifs; exact (hω_mem i).2; exact (hω_mem i).1
  have hu_card : u_set.card = s := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hu_prod_M : (∏ p ∈ vOf (fun _ => ∅), (p : ZMod M)) * (∏ p ∈ u_set, (p : ZMod M)) = (y : ZMod M) := by
    have hu_eq : (∏ p ∈ u_set, (p : ZMod M)) = ((p₀ : ZMod M) ^ s) * (d_adj : ZMod M) := by
      rw [Finset.prod_image (fun _ _ _ _ h => hu_inj h)]
      exact hchoice
    rw [hvOf_modM_base, hu_eq, hy_eq]
    dsimp only [d_adj]
    rw [Units.val_mul]
    calc (∏ p ∈ v_0, (p : ZMod M)) * (((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) : ZMod M) *
            ((p₀ : ZMod M) ^ s * ((d₀ : ZMod M) * ((((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ)⁻¹ : (ZMod M)ˣ) : ZMod M)))
        = (∏ p ∈ v_0, (p : ZMod M)) * (p₀ : ZMod M) ^ s * (d₀ : ZMod M) *
            ((((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ) : ZMod M) *
              ((((∏ x ∈ t_ret, labGt x : Gt) : (ZMod M)ˣ)⁻¹ : (ZMod M)ˣ) : ZMod M)) := by ring
      _ = (∏ p ∈ v_0, (p : ZMod M)) * (p₀ : ZMod M) ^ s * (d₀ : ZMod M) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  -- Step 8: Sequential triangular row replacements on k = 0, ..., K_rows!
  -- Helper: if pos' < pos and both active, then qOf pos' ∣ MOf pos
  have hq_dvd_MOf : ∀ pos' pos : Fin K_rows, pos'.1 < pos.1 → active pos' → qOf pos' ∣ MOf pos := by
    intro pos' pos hlt hact'
    unfold MOf prefixMod qOf posPrime
    have hq_pf : (bigPrimeList x H₀ γ (flatDraw ω (idxOf pos'))).getD (jOf pos').1 0 ∈
        (bigPart x H₀ γ (flatDraw ω (idxOf pos'))).primeFactors := by
      rw [List.getD_eq_getElem _ _ hact']
      exact (mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hact')
    by_cases hidx_lt : (idxOf pos').1 < (idxOf pos).1
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ M) _
      exact (Nat.dvd_of_mem_primeFactors hq_pf).trans
        (Finset.dvd_prod_of_mem (fun u => bigPart x H₀ γ (flatDraw ω u))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_lt⟩))
    · have hidx_eq : idxOf pos' = idxOf pos := Fin.ext (by
        have h1 : pos'.1 / b_star ≤ pos.1 / b_star := Nat.div_le_div_right hlt.le
        dsimp only [idxOf] at hidx_lt ⊢; omega)
      have hj_lt : (jOf pos').1 < (jOf pos).1 := by
        have h1 : pos'.1 = (idxOf pos').1 * b_star + (jOf pos').1 := by
          dsimp only [idxOf, jOf]; rw [mul_comm, Nat.div_add_mod]
        have h2 : pos.1 = (idxOf pos).1 * b_star + (jOf pos).1 := by
          dsimp only [idxOf, jOf]; rw [mul_comm, Nat.div_add_mod]
        rw [hidx_eq] at h1; omega
      refine dvd_mul_of_dvd_right ?_ _
      have heq_get : (bigPrimeList x H₀ γ (flatDraw ω (idxOf pos'))).getD (jOf pos').1 0 =
          (bigPrimeList x H₀ γ (flatDraw ω (idxOf pos))).getD (jOf pos').1 1 := by
        dsimp only [active] at hact'
        rw [hidx_eq] at hact' ⊢
        rw [List.getD_eq_getElem _ _ hact', List.getD_eq_getElem _ _ hact']
      rw [heq_get]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩)
  -- Helper: n_0 * (∏ vOf swaps) * (∏ u_set) is coprime to qOf pos whenever active pos
  have hcop_qOf : ∀ (swaps : Fin K_rows → Finset (Fin R)) (pos : Fin K_rows),
      active pos → Nat.Coprime (n_0 * (∏ p ∈ vOf swaps, p) * (∏ p ∈ u_set, p)) (qOf pos) := by
    intro swaps pos hact
    have hq_pf : qOf pos ∈ (bigPart x H₀ γ (flatDraw ω (idxOf pos))).primeFactors := by
      dsimp only [qOf, posPrime]; rw [List.getD_eq_getElem _ _ hact]
      exact (mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hact)
    have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
    have hq_le : (qOf pos : ℝ) ≤ x ^ (1 - γ) := ((hS_mem _ (hω_S (idxOf pos))).2.2.2.2.2.2.2 _ hq_pf).2
    have hx1γ_lt : x ^ (1 - γ) < x / 2 := by
      have h2 : (2 : ℝ) < x ^ γ := by
        have h200 : (200 : ℝ) ≤ x ^ (γ / 4) := (le_max_right _ _).trans hK_le
        linarith only [h200, Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : γ / 4 ≤ γ)]
      have h1 : 2 * x ^ (1 - γ) < x ^ γ * x ^ (1 - γ) :=
        mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hxpos _)
      rw [← Real.rpow_add hxpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one] at h1
      linarith only [h1]
    refine ((hn0_cop_Q _ (hω_S (idxOf pos))).coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq_pf) |>.mul_left
      (Nat.Coprime.prod_left fun p hp => ?_)).mul_left (Nat.Coprime.prod_left fun p hp => ?_)
    · have hf := hF_mem p ((hvOf_props swaps).1 hp)
      exact (Nat.coprime_primes hf.1 hq_pr).mpr fun hEq => by rw [hEq] at hf; linarith only [hf.2.1, hx1γ_lt, hq_le]
    · have hs' := hS_mem p (hu_sub hp)
      exact (Nat.coprime_primes hs'.1 hq_pr).mpr fun hEq => by rw [hEq] at hs'; linarith only [hs'.2.1, hx1γ_lt, hq_le]
  -- Apply standalone `sequential_row_swaps` for Step 8!
  have hprime_qOf : ∀ pos : Fin K_rows, active pos → (qOf pos).Prime := fun pos hact => by
    dsimp only [qOf, posPrime]; rw [List.getD_eq_getElem _ _ hact]
    exact Nat.prime_of_mem_primeFactors ((mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hact))
  have hx1γ_lt : x ^ (1 - γ) < x / 2 := by
    have h2 : (2 : ℝ) < x ^ γ := by
      have h200 : (200 : ℝ) ≤ x ^ (γ / 4) := (le_max_right _ _).trans hK_le
      linarith only [h200, Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : γ / 4 ≤ γ)]
    have h1 : 2 * x ^ (1 - γ) < x ^ γ * x ^ (1 - γ) :=
      mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hxpos _)
    rw [← Real.rpow_add hxpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one] at h1
    linarith only [h1]
  have hratio_qOf : ∀ (pos : Fin K_rows), active pos → ∀ i : Fin R,
      (modLabelUnit (qOf pos) (blockRatio (block pos i) (MOf pos)) : ZMod (qOf pos)) *
        ((∏ p ∈ V pos i, p : ℕ) : ZMod (qOf pos)) = ((∏ p ∈ U pos i, p : ℕ) : ZMod (qOf pos)) := by
    intro pos hact i
    have hq_pf : qOf pos ∈ (bigPart x H₀ γ (flatDraw ω (idxOf pos))).primeFactors := by
      dsimp only [qOf, posPrime]; rw [List.getD_eq_getElem _ _ hact]
      exact (mem_bigPrimeList_iff _ _ _ _ _).mp (List.getElem_mem hact)
    have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
    haveI : Fact (qOf pos).Prime := ⟨hq_pr⟩
    have hq_le : (qOf pos : ℝ) ≤ x ^ (1 - γ) := ((hS_mem _ (hω_S (idxOf pos))).2.2.2.2.2.2.2 _ hq_pf).2
    have hV_ne0 : ((∏ p ∈ V pos i, p : ℕ) : ZMod (qOf pos)) ≠ 0 := by
      rw [Nat.cast_prod]
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hf := hF_mem p (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i ((hUV_spec pos i).2.1 hp))).1).1
      intro hz
      have hEq := (Nat.prime_dvd_prime_iff_eq hq_pr hf.1).mp ((ZMod.natCast_eq_zero_iff p (qOf pos)).mp hz)
      rw [hEq] at hq_le; linarith only [hf.2.1, hx1γ_lt, hq_le]
    have hpig := (hω_rows (idxOf pos) (jOf pos) hact).1
    have hsp := chooseBlockPair_spec
      (fun ℓ hℓ => (hF_mem ℓ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i hℓ)).1).1).1)
      (hblk_card pos i) (hMOf_pos pos) (hblk_cop_MOf pos i) hpig
    have hrat := rat_ratio_props
      (fun ℓ hℓ => (hF_mem ℓ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i (hsp.1 hℓ))).1).1).1)
      (fun ℓ hℓ => (hF_mem ℓ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i (hsp.2.1 hℓ))).1).1).1)
      hsp.2.2.1 hsp.2.2.2.1
    have hq_not_supp : qOf pos ∉ ratSupp (blockRatio (block pos i) (MOf pos)) := by
      intro hmem
      have hsub_blk : ratSupp (blockRatio (block pos i) (MOf pos)) ⊆ block pos i :=
        hrat.2.2.2.2.2.2.symm ▸ Finset.union_subset hsp.1 hsp.2.1
      have hf := hF_mem (qOf pos) (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hblk_sub pos i (hsub_blk hmem))).1).1
      linarith only [hf.2.1, hx1γ_lt, hq_le]
    have hw_pos : 0 < blockRatio (block pos i) (MOf pos) := hrat.1
    rw [coe_modLabelUnit hq_pr hw_pos hq_not_supp]
    unfold modLabel
    have hnum_pos : (0 : ℤ) ≤ (blockRatio (block pos i) (MOf pos)).num := (Rat.num_pos.mpr hw_pos).le
    have hnum_cast : ((blockRatio (block pos i) (MOf pos)).num : ZMod (qOf pos)) =
        (((blockRatio (block pos i) (MOf pos)).num.natAbs : ℕ) : ZMod (qOf pos)) := by
      conv_lhs => rw [← Int.natAbs_of_nonneg hnum_pos]
      simp
    have hnum_eq : (blockRatio (block pos i) (MOf pos)).num.natAbs =
        ∏ p ∈ (chooseBlockPair (block pos i) (MOf pos)).1, p := hrat.2.2.1
    have hden_eq : (blockRatio (block pos i) (MOf pos)).den =
        ∏ p ∈ (chooseBlockPair (block pos i) (MOf pos)).2, p := hrat.2.2.2.1
    rw [hnum_cast, hnum_eq, hden_eq]
    have hU_eq : U pos i = (chooseBlockPair (block pos i) (MOf pos)).1 := dif_pos hact
    have hV_eq : V pos i = (chooseBlockPair (block pos i) (MOf pos)).2 := dif_pos hact
    rw [← hU_eq, ← hV_eq, mul_assoc, inv_mul_cancel₀ hV_ne0, mul_one]
  have hcov_pos : ∀ (pos : Fin K_rows), active pos → ∀ g : (ZMod (qOf pos))ˣ,
      ∃ u ⊆ (Finset.univ : Finset (Fin R)).filter (fun i => (pos, i) ∈ t_ret),
        ∏ i ∈ u, modLabelUnit (qOf pos) (blockRatio (block pos i) (MOf pos)) = g := by
    intro pos hact g
    have h := (hω_rows (idxOf pos) (jOf pos) hact).2 (t_row pos) (ht_row_card pos) g
    have heq : (block (lexIdx (idxOf pos) (jOf pos))) = block pos := congrArg block (hlex_id pos)
    simpa only [heq] using h
  obtain ⟨swaps_fin, hfin_ok⟩ :=
    sequential_row_swaps n_0 (∏ p ∈ u_set, p) (v_0 \ t_ret.biUnion (fun x => B' x.1 x.2)) t_ret U V
      active qOf (fun pos i => modLabelUnit (qOf pos) (blockRatio (block pos i) (MOf pos)))
      hdisj_parts hpw_UV
      (fun pos' pos hlt hact' i => (hUV_spec pos i).2.2.2.2.of_dvd (hq_dvd_MOf pos' pos hlt hact'))
      hprime_qOf (fun swaps pos hact => hcop_qOf swaps pos hact) hratio_qOf hcov_pos
  set v_set := vOf swaps_fin
  have hv_props := hvOf_props swaps_fin
  refine ⟨v_set, u_set, hv_props.1, hu_sub,
    hdisj_FP.mono hv_props.1 (hu_sub.trans pp.hS_sub),
    hv_props.2.1, hu_card, hv_props.2.2.1, hv_props.2.2.2.1, hv_props.2.2.2.2, ?_, ?_⟩
  · rw [hvOf_modM_inv swaps_fin]; exact hu_prod_M
  · intro p hp
    obtain ⟨i_s, _, rfl⟩ := Finset.mem_image.mp hp
    have hi_s := i_s.2
    let idx : Fin (2 * s) := ⟨2 * i_s.1 + if choice i_s then 1 else 0, by split_ifs <;> omega⟩
    have hdraw_eq : flatDraw ω idx = u_fn i_s := by
      dsimp only [flatDraw, idx, u_fn]
      cases choice i_s <;> simp
      exact congrArg (fun k : Fin s => (ω k).2) (Fin.ext (by dsimp only; omega))
    have hms := hS_mem (u_fn i_s) (hu_sub hp)
    have hlen_le : (bigPrimeList x H₀ γ (u_fn i_s)).length ≤ b_star :=
      bigPrimeList_length_le hx100 (by positivity) hL hms.2.2.2.2.2.2.1 hms.2.2.2.2.1
        (fun q hq => (hms.2.2.2.2.2.2.2 q hq).1)
    rw [← Nat.prod_primeFactors_of_squarefree hms.2.2.2.2.1]
    refine prod_dvd_of_pw_coprime _ id _
      (fun q₁ hq₁ q₂ hq₂ hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁)
        (Nat.prime_of_mem_primeFactors hq₂)).mpr hne) fun q hq => ?_
    have hq_mem_list : q ∈ bigPrimeList x H₀ γ (u_fn i_s) := (mem_bigPrimeList_iff x H₀ γ _ _).mpr hq
    obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hq_mem_list
    let j : Fin b_star := ⟨j_nat, lt_of_lt_of_le hj_lt hlen_le⟩
    let pos : Fin K_rows := lexIdx idx j
    have hidx_pos : idxOf pos = idx := Fin.ext (by
      dsimp only [idxOf, pos, lexIdx]
      rw [mul_comm idx.1 b_star, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt j.2, add_zero])
    have hj_pos : jOf pos = j := Fin.ext (by
      dsimp only [jOf, pos, lexIdx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2])
    have hact_pos : active pos := by
      dsimp only [active]; rw [hidx_pos, hj_pos, hdraw_eq]; exact hj_lt
    have hq_eq : qOf pos = q := by
      dsimp only [qOf, posPrime]; rw [hidx_pos, hj_pos, hdraw_eq, List.getD_eq_getElem _ _ hj_lt, hj_eq]
    rw [← hq_eq]
    exact hfin_ok pos hact_pos

/-! ### Part 5: Counting reference choices (Section 7.1, eq. (7.3)) -/

/-- Elementary binomial lower bound: for `1 ≤ h ≤ B`, `(B / h)^h ≤ B.choose h`. -/
lemma div_pow_le_choose {B h : ℕ} (hh : 1 ≤ h) (hB : h ≤ B) :
    ((B : ℝ) / (h : ℝ)) ^ h ≤ (B.choose h : ℝ) := by
  -- Induction on h (generalizing B): (B / h)^h ≤ B.choose h
  induction h generalizing B with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hB1 : 1 ≤ B := by omega
      have hrec : ((B.choose (k + 1) : ℕ) : ℝ) = ((B : ℝ) / ((k + 1 : ℕ) : ℝ)) * (((B - 1).choose k : ℕ) : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (B - 1) k
        rw [Nat.sub_add_cancel hB1] at hnat
        have hcast : ((B : ℕ) : ℝ) * (((B - 1).choose k : ℕ) : ℝ) =
            ((B.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne]; linarith only [hcast]
      have hratio : (B : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub hB1, Nat.cast_one]
        push_cast
        have : (k : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hB
        nlinarith only [this]
      have hih := ih hk1 (by omega : k ≤ B - 1)
      rw [hrec, pow_succ']
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hratio k).trans hih) (by positivity)

/-- Elementary binomial tail upper bound: `∑_{i=0}^m B.choose i ≤ (B + 1)^m`. -/
lemma sum_choose_le_pow (B m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), B.choose i : ℕ) ≤ (B + 1) ^ m := by
  have h1 : ∀ i : ℕ, B.choose i ≤ B ^ i := fun i => by
    have h := Nat.choose_mul_factorial_mul_factorial (n := B) (k := i)
    -- Direct induction on i using B.choose i ≤ B^i:
    by_cases hi : i ≤ B
    · have hdesc : B.descFactorial i ≤ B ^ i := Nat.descFactorial_le_pow B i
      have hfact : B.choose i * i.factorial = B.descFactorial i := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose B i).symm
      have hfpos : 1 ≤ i.factorial := Nat.factorial_pos i
      calc B.choose i ≤ B.choose i * i.factorial := Nat.le_mul_of_pos_right _ hfpos
        _ = B.descFactorial i := hfact
        _ ≤ B ^ i := hdesc
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]; exact Nat.zero_le _
  have h2 : (B + 1) ^ m = ∑ i ∈ Finset.range (m + 1), B ^ i * m.choose i := by
    have h := add_pow B 1 m
    simpa [one_pow, mul_one] using h
  rw [h2]
  refine Finset.sum_le_sum fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch_pos : 1 ≤ m.choose i := Nat.choose_pos him
  calc B.choose i ≤ B ^ i := h1 i
    _ = B ^ i * 1 := (Nat.mul_one _).symm
    _ ≤ B ^ i * m.choose i := Nat.mul_le_mul_left _ hch_pos

/-- **Section 7.1 counting bound (`count_reference_choices`, eq. (7.3))**:
Given a fixed pool `pool` of `B₀` primes, `1 ≤ h₀ ≤ B₀`, a replacement+discard budget `m`,
and a map `out : Finset ℕ → ℕ` such that every `t ∈ pool.powersetCard h₀` satisfies
`(out t).primeFactors ∩ pool ⊆ t` and `(t \ ((out t).primeFactors ∩ pool)).card ≤ m`,
the set of distinct outputs `N_out = (pool.powersetCard h₀).image out` satisfies
`h₀ * log (B₀ / h₀) - m * log (B₀ + 1) ≤ log |N_out|`! -/
theorem count_reference_choices
    (pool : Finset ℕ) (h₀ m : ℕ) (hh₀ : 1 ≤ h₀) (hB₀ : h₀ ≤ pool.card)
    (out : Finset ℕ → ℕ)
    (hsub : ∀ t ∈ pool.powersetCard h₀, (out t).primeFactors ∩ pool ⊆ t)
    (hcost : ∀ t ∈ pool.powersetCard h₀, (t \ ((out t).primeFactors ∩ pool)).card ≤ m) :
    (h₀ : ℝ) * Real.log ((pool.card : ℝ) / (h₀ : ℝ)) -
      (m : ℝ) * Real.log ((pool.card : ℝ) + 1) ≤
      Real.log ((((pool.powersetCard h₀).image out).card : ℕ) : ℝ) := by
  have hmult := Williams.Length.multiplicity pool h₀ m out (fun n => n.primeFactors ∩ pool) hsub hcost
  have hB₀_pos : 0 < pool.card := lt_of_lt_of_le hh₀ hB₀
  have hch_pos : 0 < pool.card.choose h₀ := Nat.choose_pos hB₀
  have himg_pos : 0 < ((pool.powersetCard h₀).image out).card := by
    by_contra h0
    have heq0 : ((pool.powersetCard h₀).image out).card = 0 := by omega
    rw [heq0, zero_mul] at hmult; omega
  have hsum_pos : 0 < ∑ i ∈ Finset.range (m + 1), pool.card.choose i := by
    have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    exact lt_of_lt_of_le (by simp : 0 < pool.card.choose 0)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0)
  have hmultR : (pool.card.choose h₀ : ℝ) ≤
      (((pool.powersetCard h₀).image out).card : ℝ) *
        ((∑ i ∈ Finset.range (m + 1), pool.card.choose i : ℕ) : ℝ) := by
    exact_mod_cast hmult
  have hlo := div_pow_le_choose hh₀ hB₀
  have hhi : ((∑ i ∈ Finset.range (m + 1), pool.card.choose i : ℕ) : ℝ) ≤
      ((pool.card : ℝ) + 1) ^ m := by
    have h := sum_choose_le_pow pool.card m
    exact_mod_cast h
  have hcomb : ((pool.card : ℝ) / (h₀ : ℝ)) ^ h₀ ≤
      (((pool.powersetCard h₀).image out).card : ℝ) * ((pool.card : ℝ) + 1) ^ m :=
    hlo.trans (hmultR.trans (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)))
  have hlog := Real.log_le_log (pow_pos (div_pos (Nat.cast_pos.mpr hB₀_pos) (Nat.cast_pos.mpr hh₀)) h₀) hcomb
  rw [Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr himg_pos.ne')
    (pow_ne_zero m (by positivity)), Real.log_pow] at hlog
  linarith only [hlog]

end

end Williams.Assembly
