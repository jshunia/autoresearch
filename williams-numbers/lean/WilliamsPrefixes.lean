import Mathlib

/-!
# Initial segments of the prime factors of one draw in Section 8

The exceptional set can change with every initial segment. The bound uses
the joint congruence before any part of that segment is revealed.
-/
namespace AstraShunia
open Finset
noncomputable section

/-- The count behind (8.6) with D the product of the prescribed primes. -/
theorem prefix_count (S : Finset ℕ) {X r t D : ℕ}
    (hr : 0 < r) (hD : 0 < D) (h : r.Coprime D)
    (hsize : r*D ≤ X)
    (hc : ∀ p ∈ S, p ≤ X ∧ p ≡ t [MOD r] ∧ D ∣ p+1) :
    (S.card : ℝ) ≤ 2 * X / (r*D : ℕ) := by
  have hs : S.card ≤ (range (X/(r*D)+1)).card := by
    apply card_le_card_of_injOn (fun p => p / (r*D))
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hc p hp).1))
    intro p hp q hq he
    obtain ⟨_,hp1,hp2⟩ := hc p hp
    obtain ⟨_,hq1,hq2⟩ := hc q hq
    have hmod : p ≡ q [MOD r*D] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨hp1.trans hq1.symm, Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr hp2).trans (Nat.modEq_zero_iff_dvd.mpr hq2).symm)⟩
    have hm : p % (r*D) = q % (r*D) := hmod
    exact (Nat.mod_add_div p (r*D)).symm.trans
      ((congrArg₂ (· + ·) hm (congrArg (r*D*·) he)).trans (Nat.mod_add_div q (r*D)))
  rw [card_range] at hs
  rw [le_div_iff₀ (by positivity)]
  have hh := Nat.mul_le_mul_right (r*D) hs
  rw [Nat.succ_mul] at hh
  have : S.card * (r*D) ≤ 2*X := by
    have := Nat.div_mul_le_self X (r*D)
    omega
  exact_mod_cast this

/-- A bound for the number of bad draws at a position after k preceding
entries. Dividing by the sample size gives the probability estimate.
No independence of the factors within one draw is required. -/
theorem bad_prefix_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    (q : Q → ℕ) (hq : ∀ i, 0 < q i) (S : Finset ℕ)
    {X r t k : ℕ} (hr : 0 < r) (initial : ℕ → Fin k → Q) (last : ℕ → Q)
    (bad : (Fin k → Q) → Finset Q) {δ : ℝ}
    (hbad : ∀ a, ∑ i ∈ bad a, (q i : ℝ)⁻¹ ≤ δ)
    (hc : ∀ p ∈ S, let a := initial p
                   let D := (∏ j, q (a j)) * q (last p)
                   p ≤ X ∧ p ≡ t [MOD r] ∧ D ∣ p+1 ∧
                     r.Coprime D ∧ r*D ≤ X ∧ last p ∈ bad a) :
    (S.card : ℝ) ≤ (2 * X / (r:ℝ)) * (∑ i, (q i : ℝ)⁻¹)^k * δ := by
  let W := fun a : Fin k → Q => ∏ j, (q (a j) : ℝ)⁻¹
  let C := 2 * X / (r:ℝ)
  have hw : ∑ a, W a = (∑ i, (q i : ℝ)⁻¹)^k := by
    simpa [W] using (Fintype.prod_sum (κ := fun _ : Fin k => Q)
      (fun (_ : Fin k) i => (q i : ℝ)⁻¹)).symm
  have hsum : (S.card : ℝ) = ∑ a, ∑ p ∈ S with initial p = a, (1:ℝ) := by
    rw [sum_fiberwise]; simp
  rw [hsum, ← hw, mul_sum, sum_mul]
  apply sum_le_sum
  intro a _
  let T := S.filter (fun p => initial p = a)
  have H (p) (hp : p ∈ T) :
      p ≤ X ∧ p ≡ t [MOD r] ∧ ((∏ j, q (a j))*q (last p)) ∣ p+1 ∧
        r.Coprime ((∏ j, q (a j))*q (last p)) ∧
        r*((∏ j, q (a j))*q (last p)) ≤ X ∧ last p ∈ bad a := by
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    simpa only [he] using hc p hs
  have hn : 0 ≤ C * W a := mul_nonneg (by unfold C; positivity)
    (prod_nonneg (fun _ _ => by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbad a) hn)
  rw [mul_sum, ← sum_fiberwise_of_maps_to
    (show ∀ p ∈ T, last p ∈ bad a from fun p hp => (H p hp).2.2.2.2.2) (fun _ => (1:ℝ))]
  apply sum_le_sum
  intro i _
  let U := T.filter (fun p => last p = i)
  change ∑ _ ∈ U, (1:ℝ) ≤ C * W a * (q i : ℝ)⁻¹
  rw [sum_const, nsmul_eq_mul, mul_one]
  rcases U.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he, card_empty, Nat.cast_zero]; exact mul_nonneg hn (by positivity)
  obtain ⟨ht,hi⟩ := mem_filter.mp hp
  have h := H p ht
  rw [hi] at h
  have hd : 0 < (∏ j, q (a j))*q i := mul_pos (prod_pos (fun _ _ => hq _)) (hq _)
  refine (prefix_count U (t:=t) hr hd h.2.2.2.1 h.2.2.2.2.1 ?_).trans_eq ?_
  · intro l hl
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    have h' := H l hl
    rw [he] at h'
    exact ⟨h'.1,h'.2.1,h'.2.2.1⟩
  unfold C W
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, prod_inv_distrib]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
end
end AstraShunia
