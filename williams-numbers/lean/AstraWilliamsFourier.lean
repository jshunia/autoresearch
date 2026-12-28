import Mathlib

/-!
# Finite Fourier estimates for products of distinct labels

Use the squared chord between a character value and one as energy.
All characters here are complex characters of the additive alias of the
finite multiplicative group. The elements need not be distinct.
-/

namespace AstraShunia

open Finset Additive

theorem unit_chord_identity (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ^ 2 + ‖1 - z‖ ^ 2 = 4 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub,
    Complex.normSq_one, ← Complex.sq_norm, hz]
  ring

/-- The expected character after a Bernoulli choice contracts by an
exponential in the square of the chord. -/
theorem bernoulli_chord (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(1 + z) / 2‖ ≤ Real.exp (-(‖1 - z‖ ^ 2) / 8) := by
  rw [norm_div]
  norm_num
  have e := unit_chord_identity z hz
  have h : (‖1 + z‖ / 2) ^ 2 ≤ (Real.exp (-(‖1 - z‖ ^ 2) / 8)) ^ 2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  exact le_of_sq_le_sq h (Real.exp_pos _).le

theorem chord_product_bound {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∏ i ∈ s, (1 + z i) / 2‖ ≤ Real.exp (-(∑ i ∈ s, ‖1 - z i‖ ^ 2) / 8) := by
  rw [norm_prod, ← sum_neg_distrib, sum_div, Real.exp_sum]
  apply prod_le_prod (fun i _ => norm_nonneg _)
  exact fun i hi => bernoulli_chord (z i) (hz i hi)

variable {G ι : Type*} [CommGroup G]

/-- Evaluation compatible with multiplication, including the empty set. -/
theorem character_of_product (ψ : AddChar (Additive G) ℂ)
    (s : Finset ι) (f : ι → G) :
    ψ (ofMul (∏ i ∈ s, f i)) = ∏ i ∈ s, ψ (ofMul (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha, ofMul_mul, ψ.map_add_eq_mul, ih]

variable [Fintype G]

/-- The sum of the unnormalized Fourier coefficients is zero if the
specified target has no representation. -/
theorem subset_fourier_vanishing (s : Finset ι) (f : ι → G) (g : G)
    (miss : ∀ u ⊆ s, ∏ i ∈ u, f i ≠ g) :
    ∑ ψ : AddChar (Additive G) ℂ, ψ (ofMul g⁻¹) *
      ∏ i ∈ s, (1 + ψ (ofMul (f i))) = 0 := by
  classical
  simp_rw [prod_one_add, mul_sum, ← character_of_product, ← AddChar.map_add_eq_mul, ← ofMul_mul]
  rw [sum_comm]
  refine sum_eq_zero fun u hu => AddChar.sum_apply_eq_zero_iff_ne_zero.mpr ?_
  have h := miss u (mem_powerset.mp hu)
  change g⁻¹ * (∏ i ∈ u, f i) ≠ (1 : G)
  exact fun e => h (inv_mul_eq_one.mp e).symm

/-- Fourier inversion with squared-chord lower bounds. -/
theorem subset_products_of_chord_energy (s : Finset ι) (f : ι → G)
    (hen : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 1 →
      8 * Real.log (Fintype.card G) < ∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2)
    (g : G) :
    ∃ u ⊆ s, ∏ i ∈ u, f i = g := by
  classical
  by_contra! hmiss
  let A := fun ψ : AddChar (Additive G) ℂ =>
    ψ (ofMul g⁻¹) * ∏ i ∈ s, (1 + ψ (ofMul (f i))) / 2
  have hzero : ∑ ψ, A ψ = 0 := by
    simp only [A, prod_div_distrib, prod_const, ← mul_div_assoc, ← sum_div]
    rw [subset_fourier_vanishing s f g hmiss, zero_div]
  have hid : A 1 = 1 := by
    simp [A, show (1 : ℂ) + 1 = 2 by norm_num]
  have hcard : (0 : ℝ) < Fintype.card G := by positivity
  have hbd : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 1 → ‖A ψ‖ ≤ (Fintype.card G : ℝ)⁻¹ := by
    intro ψ hψ
    dsimp [A]
    rw [norm_mul, AddChar.norm_apply, one_mul]
    apply le_trans (chord_product_bound s (fun i => ψ (ofMul (f i)))
      (fun i _ => ψ.norm_apply _))
    rw [← Real.exp_log hcard, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith [hen ψ hψ]
  let S := (univ : Finset (AddChar (Additive G) ℂ)).erase 1
  have hsum : ∑ ψ ∈ S, A ψ = -1 := by
    have h := sum_erase_add univ A (mem_univ 1)
    rw [hzero, hid] at h
    exact eq_neg_of_add_eq_zero_left h
  have hs : (S.card : ℝ) < Fintype.card G := by
    dsimp [S]
    rw [card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq, Fintype.card_additive]
    exact_mod_cast Nat.sub_lt (Fintype.card_pos (α := G)) (by decide : 0 < 1)
  have hlt : ‖∑ ψ ∈ S, A ψ‖ < 1 := by
    apply lt_of_le_of_lt (norm_sum_le S A)
    apply lt_of_le_of_lt (sum_le_card_nsmul _ _ _ fun ψ hψ => hbd ψ (mem_erase.mp hψ).1)
    rw [nsmul_eq_mul, ← div_eq_mul_inv, div_lt_iff₀ hcard, one_mul]
    exact hs
  simp [hsum] at hlt

/-- Erasing small numbers of entire labels leaves every target attainable.
This is the form used after selecting the base coset. -/
theorem robust_subset_products (s : Finset ι) (f : ι → G) (b : ℕ)
    (hen : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 1 →
      8 * Real.log (Fintype.card G) + 4 * b < ∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2)
    (t : Finset ι) (ht : t ⊆ s) (hcard : s.card ≤ t.card + b) (g : G) :
    ∃ u ⊆ t, ∏ i ∈ u, f i = g := by
  classical
  apply subset_products_of_chord_energy
  intro ψ hψ
  have hrest : (∑ i ∈ s \ t, ‖1 - ψ (ofMul (f i))‖ ^ 2) ≤ 4 * b := by
    have he : ∀ i ∈ s \ t, ‖1 - ψ (ofMul (f i))‖ ^ 2 ≤ 4 := by
      intro i _
      linarith [unit_chord_identity _ (ψ.norm_apply (ofMul (f i))),
        sq_nonneg ‖1 + ψ (ofMul (f i))‖]
    apply le_trans (sum_le_card_nsmul _ _ _ he)
    rw [nsmul_eq_mul, card_sdiff_of_subset ht, mul_comm]
    have hs : s.card - t.card ≤ b := by omega
    gcongr
  have he := hen ψ hψ
  rw [← sum_sdiff ht] at he
  linarith

/-- The second moment over all characters counts collisions. The values
of f may repeat, even though the indices in s are distinct. -/
theorem character_collision_sum [DecidableEq G] (s : Finset ι) (f : ι → G) :
    (∑ ψ : AddChar (Additive G) ℂ, ‖∑ i ∈ s, ψ (ofMul (f i))‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ i ∈ s, ∑ j ∈ s, if f i = f j then (1 : ℝ) else 0 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, sum_mul_sum, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, Fintype.card_additive]
  by_cases hij : f i = f j
  · simp [hij]
  have hne : ofMul (f i) ≠ ofMul (f j) := fun h => hij (congrArg Additive.toMul h)
  simp [hij, hne]

/-- Passing to a positive integral power costs at most its square in the
sum of squared chords. -/
theorem unit_chord_pow (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖1 - z ^ k‖ ≤ k * ‖1 - z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1 - z ^ (k+1) = (1 - z ^ k) + z ^ k * (1 - z) by ring]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]
    linarith

theorem character_power_energy (s : Finset ι) (f : ι → G)
    (ψ : AddChar (Additive G) ℂ) (k : ℕ) :
    ∑ i ∈ s, ‖1 - (ψ ^ k) (ofMul (f i))‖ ^ 2 ≤
      (k : ℝ) ^ 2 * ∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [AddChar.pow_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (unit_chord_pow _ (ψ.norm_apply _) k) 2

theorem chord_energy_to_mean (s : Finset ι) (f : ι → G)
    (ψ : AddChar (Additive G) ℂ) :
    (s.card : ℝ) - (∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2) / 2 ≤
      ‖∑ i ∈ s, ψ (ofMul (f i))‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have e : ∀ i, ‖1 - ψ (ofMul (f i))‖ ^ 2 = 2 - 2 * (ψ (ofMul (f i))).re := by
    intro i
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm,
      ψ.norm_apply]
    simp
    ring
  simp_rw [e]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, Complex.re_sum]
  linarith

/-- A low-energy character of large order forces many collisions. -/
theorem high_order_collision [DecidableEq G] (s : Finset ι) (f : ι → G)
    (ψ : AddChar (Additive G) ℂ) (J : ℕ) (hord : J ≤ orderOf ψ)
    (hen : (J : ℝ)^2 * (∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2) ≤ s.card) :
    (J : ℝ) * ((s.card : ℝ) / 2) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ i ∈ s, ∑ j ∈ s, if f i = f j then (1 : ℝ) else 0 := by
  classical
  let F := fun χ : AddChar (Additive G) ℂ => ‖∑ i ∈ s, χ (ofMul (f i))‖ ^ 2
  have hinj : Set.InjOn (fun k => ψ ^ k) ↑(range J) :=
    pow_injOn_Iio_orderOf.mono fun _ hk => lt_of_lt_of_le (mem_range.mp hk) hord
  rw [← character_collision_sum]
  apply le_trans _ (sum_le_univ_sum_of_nonneg
    (s := (range J).image (fun k => ψ ^ k)) (f := F) fun χ => sq_nonneg _)
  rw [sum_image hinj]
  suffices (∑ _k ∈ range J, ((s.card : ℝ) / 2) ^ 2) ≤ ∑ k ∈ range J, F (ψ ^ k) by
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

/-- The geometric series separates a nonidentity root of unity from one. -/
theorem root_chord_lower (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ)
    (hm : 0 < m) (hpow : z ^ m = 1) (hne : z ≠ 1) :
    (1 : ℝ) ≤ m * ‖1 - z‖ := by
  have hzero : (∑ k ∈ range m, z ^ k) = 0 := by
    have h := geom_sum_mul z m
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hs : (∑ k ∈ range m, (1 - z ^ k)) = (m : ℂ) := by
    rw [sum_sub_distrib, hzero, sub_zero]
    simp
  have h : ‖(m : ℂ)‖ ≤ ∑ _k ∈ range m, (m : ℝ) * ‖1 - z‖ := by
    rw [← hs]
    apply le_trans (norm_sum_le _ _)
    exact sum_le_sum fun k hk => le_trans (unit_chord_pow z hz k)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hk).le) (norm_nonneg _))
  rw [sum_const, nsmul_eq_mul, card_range, Complex.norm_natCast] at h
  exact (le_mul_iff_one_le_right (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp h

/-- In a cyclic group the kernel of a character consists of powers of
its order, and hence of powers of any divisor of the order. -/
theorem power_of_character_kernel [IsCyclic G] (ψ : AddChar (Additive G) ℂ)
    (d : ℕ) (hd : d ∣ orderOf ψ) (x : G) (hx : ψ (ofMul x) = 1) :
    ∃ y : G, y ^ d = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg x)
  rw [ofMul_pow, AddChar.map_nsmul_eq_pow] at hx
  have he : ψ ^ k = 1 := by
    apply AddChar.ext
    intro a
    obtain ⟨l, hl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg a.toMul)
    have ha : ofMul (g ^ l) = a := congrArg ofMul hl
    rw [← ha, ofMul_pow, AddChar.map_nsmul_eq_pow, AddChar.pow_apply, hx, one_pow,
      AddChar.one_apply]
  obtain ⟨v, hv⟩ := hd.trans (orderOf_dvd_of_pow_eq_one he)
  exact ⟨g ^ v, by rw [← pow_mul, mul_comm v d, ← hv]⟩

/-- Separate large orders from prime divisors of small orders, so that the
same low-order estimate applies to all even collision moments. -/
theorem coverage_of_large_order_and_nonpowers [IsCyclic G]
    (s : Finset ι) (f : ι → G) (J b : ℕ) (E : ℝ)
    (hE : 8 * Real.log (Fintype.card G) + 4 * b ≤ E)
    (hsize : (J : ℝ) ^ 2 * E ≤ s.card)
    (hlarge : ∀ ψ : AddChar (Additive G) ℂ, J ≤ orderOf ψ →
      (J : ℝ)^2 * (∑ i ∈ s, ‖1 - ψ (ofMul (f i))‖ ^ 2) ≤ s.card → False)
    (hpower : ∀ d : ℕ, d.Prime → d ≤ J → d ∣ Fintype.card G →
      ∃ u ⊆ s, (J : ℝ) ^ 2 * E < u.card ∧ ∀ i ∈ u, ¬∃ y : G, y ^ d = f i)
    (t : Finset ι) (ht : t ⊆ s) (hb : s.card ≤ t.card + b) (g : G) :
    ∃ u ⊆ t, ∏ i ∈ u, f i = g := by
  apply robust_subset_products s f b _ t ht hb
  intro ψ hψ
  apply lt_of_le_of_lt hE
  by_contra! hsmall
  have he := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (J : ℝ))
  by_cases hj : J ≤ orderOf ψ
  · exact hlarge ψ hj (he.trans hsize)
  have hm : 0 < orderOf ψ := orderOf_pos _
  obtain ⟨d, hprime, hd⟩ := Nat.exists_prime_and_dvd
    (show orderOf ψ ≠ 1 from fun h => hψ (orderOf_eq_one_iff.mp h))
  have hcard : orderOf ψ ∣ Fintype.card G := by
    simpa only [AddChar.card_eq, Fintype.card_additive] using (orderOf_dvd_card (x := ψ))
  obtain ⟨u, hu, hn, hnop⟩ :=
    hpower d hprime ((Nat.le_of_dvd hm hd).trans (by omega)) (hd.trans hcard)
  apply (not_le.mpr hn)
  apply le_trans _ he
  rw [mul_sum]
  have hsum : (∑ _i ∈ u, (1 : ℝ)) ≤
      ∑ i ∈ u, (J : ℝ)^2 * ‖1 - ψ (ofMul (f i))‖ ^ 2 := by
    apply sum_le_sum
    intro i hi
    have hz : ψ (ofMul (f i)) ^ orderOf ψ = 1 := by
      rw [← AddChar.pow_apply, pow_orderOf_eq_one, AddChar.one_apply]
    have hne : ψ (ofMul (f i)) ≠ 1 :=
      fun e => hnop i hi (power_of_character_kernel ψ d hd _ e)
    have hl := root_chord_lower _ (ψ.norm_apply _) _ hm hz hne
    have hj' : (orderOf ψ : ℝ) ≤ J := by exact_mod_cast (le_of_not_ge hj)
    have hg := hl.trans (mul_le_mul_of_nonneg_right hj' (norm_nonneg _))
    rw [← mul_pow]
    exact one_le_pow₀ hg
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  exact hsum.trans (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity))

/-- Deterministic version of the residue lemma. The two local inputs are an
upper bound for the collision count and enough nonpowers for small prime
divisors of the group order. No probability distribution on residues is
assumed. -/
theorem coverage_of_collision_and_nonpowers [IsCyclic G] [DecidableEq G]
    (s : Finset ι) (f : ι → G) (J b : ℕ) (E : ℝ)
    (hE : 8 * Real.log (Fintype.card G) + 4 * b ≤ E)
    (hsize : (J : ℝ) ^ 2 * E ≤ s.card)
    (hcoll : (Fintype.card G : ℝ) *
      (∑ i ∈ s, ∑ j ∈ s, if f i = f j then (1 : ℝ) else 0) <
        (J : ℝ) * ((s.card : ℝ) / 2) ^ 2)
    (hpower : ∀ d : ℕ, d.Prime → d ≤ J → d ∣ Fintype.card G →
      ∃ u ⊆ s, (J : ℝ) ^ 2 * E < u.card ∧ ∀ i ∈ u, ¬∃ y : G, y ^ d = f i)
    (t : Finset ι) (ht : t ⊆ s) (hb : s.card ≤ t.card + b) (g : G) :
    ∃ u ⊆ t, ∏ i ∈ u, f i = g := by
  exact coverage_of_large_order_and_nonpowers s f J b E hE hsize
    (fun ψ hj he => (not_le.mpr hcoll) (high_order_collision s f ψ J hj he))
    hpower t ht hb g

end AstraShunia
