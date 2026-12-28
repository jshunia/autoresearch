import Mathlib

/-!
# A finite reserve of primes with a small common multiple

The deterministic argument in the reserve lemma of "Infinitely many
Williams numbers". Each candidate successor is given as the product
of a common part, a cofactor and K selected divisors. No independence or
primality is needed for these finite inequalities.
-/

namespace Williams.Reserve

open Finset

/-- A weighted pigeonhole bound, with an attained label. -/
theorem weighted_fiber {I J : Type*} [DecidableEq J]
    (s : Finset I) (t : Finset J) (f : I → J) (weight : J → ℝ)
    (hs : s.Nonempty) (hmem : ∀ i ∈ s, f i ∈ t) (hw : ∀ j ∈ t, 0 ≤ weight j)
    (a : ℝ) (ha : ∀ i ∈ s, a ≤ weight (f i)) :
    ∃ i ∈ s, (s.card : ℝ) * a ≤
      ((s.filter (fun j => f j = f i)).card : ℝ) * ∑ j ∈ t, weight j := by
  classical
  let size (j : J) := (s.filter (fun i => f i = j)).card
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => size (f i)) hs
  have hle (j : J) : size j ≤ size (f i) := by
    by_cases hj : (s.filter (fun i => f i = j)).Nonempty
    · obtain ⟨u, hu⟩ := hj
      obtain ⟨hus, hfu⟩ := mem_filter.mp hu
      simpa only [hfu] using hmax u hus
    · simp [size, not_nonempty_iff_eq_empty.mp hj]
  refine ⟨i, hi, ?_⟩
  calc
    (s.card : ℝ) * a = ∑ _ ∈ s, a := by simp
    _ ≤ ∑ u ∈ s, weight (f u) := sum_le_sum ha
    _ = ∑ j ∈ t, ∑ u ∈ s with f u = j, weight (f u) :=
      (sum_fiberwise_of_maps_to hmem (fun u => weight (f u))).symm
    _ = ∑ j ∈ t, (size j : ℝ) * weight j := by
      apply sum_congr rfl
      intro j _
      rw [sum_congr (s₁ := s.filter (fun u => f u = j)) (s₂ := s.filter (fun u => f u = j))
        (g := fun _ => weight j) rfl (fun u hu => congrArg weight (mem_filter.mp hu).2)]
      simp [size]
    _ ≤ (size (f i) : ℝ) * ∑ j ∈ t, weight j := by
      rw [mul_sum]
      exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hle j) (hw j hj))

/-- Positive integer intervals numbered starting at one. -/
def idx (y l : ℕ) := (l - 1) / y + 1

theorem idx_bounds {y l : ℕ} (hl : 0 < l) : 1 ≤ idx y l ∧ idx y l ≤ l := by
  unfold idx
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  have h := Nat.succ_le_succ (Nat.div_le_self (l-1) y)
  simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hl] using h

theorem idx_interval {y l : ℕ} (hy : 0 < y) (hl : 0 < l) :
    (idx y l - 1) * y < l ∧ l ≤ idx y l * y := by
  unfold idx
  rw [Nat.add_sub_cancel]
  have h₁ := Nat.div_mul_le_self (l-1) y
  have h₂ : l - 1 < ((l-1)/y + 1) * y :=
    (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
  omega

theorem idx_min (y l : ℕ) : idx y l * min y l ≤ 2 * l := by
  unfold idx
  rw [add_mul, one_mul]
  have h₁ := Nat.mul_le_mul_left ((l - 1) / y) (min_le_left y l)
  have h₂ := Nat.div_mul_le_self (l-1) y
  have h₃ := min_le_right y l
  omega

/-- The first inequality in the displayed label estimate, with denominators
cleared and an arbitrary common lower bound b on the truncated factors. -/
theorem label_bound {K A E X y b : ℕ} (l : Fin K → ℕ)
    (hsucc : A * E * ∏ i, l i ≤ X)
    (hmin : ∀ i, b ≤ min y (l i)) :
    A * b^K * (E * ∏ i, idx y (l i)) ≤ 2^K * X := by
  have hh : (∏ i, idx y (l i) * b) ≤ ∏ i, 2 * l i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
      le_trans (Nat.mul_le_mul_left _ (hmin i)) (idx_min _ _)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hh
  calc
    _ = A * E * ((∏ i, idx y (l i)) * b ^ K) := by ring
    _ ≤ A * E * (2^K * ∏ i, l i) := Nat.mul_le_mul_left _ hh
    _ = 2^K * (A * E * ∏ i, l i) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsucc

noncomputable def harmonicWeight (X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, 1 / (n : ℝ)

def labels (K X : ℕ) := Icc 1 X ×ˢ Fintype.piFinset (fun _ : Fin K => Icc 1 X)

noncomputable def mass {K : ℕ} (B : ℝ) (j : ℕ × (Fin K → ℕ)) :=
  B * ((1 / (j.1 : ℝ)) * ∏ i, 1 / (j.2 i : ℝ))

theorem sum_mass (K X : ℕ) (B : ℝ) :
    ∑ j ∈ labels K X, mass B j = B * harmonicWeight X ^ (K+1) := by
  have hprod : (∑ f ∈ Fintype.piFinset (fun _ : Fin K => Icc 1 X),
      ∏ i, 1 / (f i : ℝ)) = harmonicWeight X ^ K := by
    rw [← prod_univ_sum (fun _ : Fin K => Icc 1 X) (fun _ n => 1 / (n : ℝ))]
    simp [harmonicWeight]
  unfold labels mass
  rw [sum_product]
  simp only [← mul_sum, hprod, ← sum_mul]
  unfold harmonicWeight
  ring

/-- The large fiber has one cofactor and a fixed tuple of intervals.
The factor A is retained on the left to cancel the common progression loss. -/
theorem large_reserve {I : Type*} {K A X y b : ℕ} (s : Finset I)
    (E : I → ℕ) (l : I → Fin K → ℕ) (hs : s.Nonempty)
    (hE : ∀ p ∈ s, E p ∈ Icc 1 X)
    (hl : ∀ p ∈ s, ∀ i, l p i ∈ Icc 1 X)
    (hsucc : ∀ p ∈ s, A * E p * ∏ i, l p i ≤ X)
    (hmin : ∀ p ∈ s, ∀ i, b ≤ min y (l p i)) :
    ∃ u ∈ s, ∃ F ⊆ s,
      (∀ p ∈ F, E p = E u ∧ ∀ i, idx y (l p i) = idx y (l u i)) ∧
      (s.card : ℝ) * (A * b ^ K : ℕ) ≤
         (F.card : ℝ) * ((2 ^ K * X : ℕ) * harmonicWeight X ^ (K+1)) := by
  classical
  let f : I → ℕ × (Fin K → ℕ) := fun p => (E p, fun i => idx y (l p i))
  let M : ℝ := (2 ^ K * X : ℕ)
  have hmem (p : I) (hp : p ∈ s) : f p ∈ labels K X := by
    refine mem_product.mpr ⟨hE _ hp, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    have h := mem_Icc.mp (hl p hp i)
    have hh := idx_bounds (y := y) h.1
    exact mem_Icc.mpr ⟨hh.1, hh.2.trans h.2⟩
  have hweight (j : ℕ × (Fin K → ℕ)) (_ : j ∈ labels K X) : 0 ≤ mass M j := by
    unfold mass M
    positivity
  have hm (p : I) (hp : p ∈ s) : ((A*b^K : ℕ) : ℝ) ≤ mass M (f p) := by
    have hb := label_bound (l p) (hsucc p hp) (hmin p hp)
    have h₁ : 0 < E p := (mem_Icc.mp (hE p hp)).1
    have h₂ : 0 < ∏ i, idx y (l p i) :=
      prod_pos (fun i _ => (idx_bounds (y := y) (mem_Icc.mp (hl p hp i)).1).1)
    have hden : 0 < (E p : ℝ) * ∏ i, (idx y (l p i) : ℝ) := by
      exact_mod_cast Nat.mul_pos h₁ h₂
    simp only [mass, f, prod_div_distrib, prod_const_one]
    rw [div_mul_div_comm, one_mul, mul_one_div]
    apply (le_div_iff₀ hden).mpr
    unfold M
    exact_mod_cast hb
  obtain ⟨u, hu, h⟩ := weighted_fiber s _ f (mass M) hs hmem hweight _ hm
  rw [sum_mass] at h
  refine ⟨u, hu, s.filter (fun p => f p = f u), filter_subset _ _, ?_, h⟩
  intro p hp
  have hfu := (mem_filter.mp hp).2
  exact ⟨congrArg Prod.fst hfu, fun i => congrFun (congrArg Prod.snd hfu) i⟩

/-- A product of K intervals gives a common multiple of every selected part.
Repeated intervals are allowed. -/
def intervalProduct (y j : ℕ) := ∏ n ∈ Ioc ((j - 1) * y) (j * y), n

theorem common_multiple {K y : ℕ} (hy : 0 < y) (l j : Fin K → ℕ)
    (hl : ∀ i, 0 < l i) (hj : ∀ i, idx y (l i) = j i) :
    (∏ i, l i) ∣ ∏ i, intervalProduct y (j i) := by
  apply prod_dvd_prod_of_dvd
  intro i _
  unfold intervalProduct
  rw [← hj i]
  exact dvd_prod_of_mem (fun n => n) (mem_Ioc.mpr (idx_interval hy (hl i)))

theorem common_multiple_size {K X y : ℕ} (j : Fin K → ℕ)
    (hj : ∀ i, 1 ≤ j i ∧ j i * y ≤ X) :
    0 < (∏ i, intervalProduct y (j i)) ∧
    (∏ i, intervalProduct y (j i)) ≤ X ^ (K*y) := by
  constructor
  · apply prod_pos
    intro i _
    exact prod_pos fun n hn => Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  calc
    _ ≤ ∏ _i : Fin K, X^y := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      have hcard : (Ioc ((j i - 1) * y) (j i * y)).card = y := by
        rw [Nat.card_Ioc]
        have h := congrArg (· * y) (Nat.sub_add_cancel (hj i).1)
        rw [add_mul, one_mul] at h
        omega
      unfold intervalProduct
      refine (prod_le_prod (g := fun _ => X) (fun _ _ => Nat.zero_le _)
        (fun n hn => le_trans (mem_Ioc.mp hn).2 (hj i).2)).trans ?_
      rw [prod_const, hcard]
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

end Williams.Reserve
