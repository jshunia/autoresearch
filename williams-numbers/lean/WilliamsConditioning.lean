import AstraWilliamsSieve

/-!
# Prescribing divisors in the sieve

The finite content of Lemma 7.2. Conditioning on a possible event that
precludes a hit at every coordinate in J replaces those probabilities by zero.
The original polynomial still uses the old probabilities.
-/
namespace AstraShunia
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s J : Finset ι} {g : ι → ℝ}

omit [DecidableEq ι] in
private lemma odds_pos (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1) {r : Finset ι} (hr : r ⊆ s) :
    0 ≤ ∏ i ∈ r, sieveOdds g i :=
  prod_nonneg fun i hi => div_nonneg (hg i (hr hi)).1 (sub_nonneg.mpr (hg i (hr hi)).2.le)

private lemma split_normalizer (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1) (hJ : J ⊆ s)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset)
    (hdown : ∀ r ∈ B, r \ J ∈ B) :
    sieveNormalizer B g * (∏ i ∈ J, (1-g i)) ≤
      sieveNormalizer (B.filter (fun r => Disjoint r J)) g := by
  let H := B.filter (fun r => Disjoint r J)
  let f := fun r : Finset ι => (r \ J, r ∩ J)
  have hi : Set.InjOn f ↑B := by
    intro r _ u _ he
    simpa only [f, sdiff_union_inter] using congrArg (fun w => w.1 ∪ w.2) he
  have hs : B.image f ⊆ H ×ˢ J.powerset := by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hdown r hr, sdiff_disjoint⟩,
      mem_powerset.mpr inter_subset_right⟩
  let W := fun w : Finset ι × Finset ι => (∏ i ∈ w.1, sieveOdds g i) *
    (∏ i ∈ w.2, sieveOdds g i)
  have hpos : 0 < ∏ i ∈ J, (1-g i) := prod_pos (fun i hi => sub_pos.mpr (hg i (hJ hi)).2)
  rw [← le_div_iff₀ hpos, div_eq_mul_inv, ← prod_inv_distrib]
  have he : ∏ i ∈ J, (1-g i)⁻¹ = ∏ i ∈ J, (1+sieveOdds g i) := by
    apply prod_congr rfl
    intro i hi
    have := (sub_pos.mpr (hg i (hJ hi)).2).ne'
    unfold sieveOdds
    field_simp
    ring
  rw [he, prod_one_add]
  calc
    _ = ∑ w ∈ B.image f, W w := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro r _
      unfold W f
      exact (sdiff_inter_self_left r J ▸ prod_sdiff (inter_subset_left (s₁:=r) (s₂:=J))).symm
    _ ≤ ∑ w ∈ H ×ˢ J.powerset, W w := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro w hw _
      obtain ⟨h₁,h₂⟩ := mem_product.mp hw
      exact mul_nonneg (odds_pos hg (mem_powerset.mp (hB (mem_filter.mp h₁).1)))
        (odds_pos hg ((mem_powerset.mp h₂).trans hJ))
    _ = _ := by rw [sum_product, sieveNormalizer, sum_mul]; simp only [H, W, mul_sum]

private lemma masked_gram (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    (J : Finset ι) {r u : Finset ι} (hr : r ⊆ s) (hu : u ⊆ s) :
    let g' := fun i => if i ∈ J then 0 else g i
    (∑ t ∈ s.powerset, sieveMass s g' t * (sieveTerm g r t * sieveTerm g u t)) =
      (∏ i ∈ r ∩ J, sieveOdds g i) * (∏ i ∈ u ∩ J, sieveOdds g i) *
        (if r \ J = u \ J then ∏ i ∈ r \ J, sieveOdds g i else 0) := by
  intro g'
  have hg' (i) (hi : i ∈ s) : 0 ≤ g' i ∧ g' i < 1 := by
    by_cases hh : i ∈ J <;> simp [g',hh,hg i hi]
  have he : (∏ i ∈ r \ J, sieveOdds g i) = ∏ i ∈ r \ J, sieveOdds g' i := by
    apply prod_congr rfl
    intro i hi
    simp [sieveOdds, g', (mem_sdiff.mp hi).2]
  rw [he, ← sieve_orthogonal hg' (sdiff_subset.trans hr) (sdiff_subset.trans hu), mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases h0 : sieveMass s g' t = 0
  · simp [h0]
  have hf (v : Finset ι) (hv : v ⊆ s) :
      sieveTerm g v t = sieveTerm g' (v \ J) t * ∏ i ∈ v ∩ J, sieveOdds g i := by
    unfold sieveTerm
    rw [← prod_sdiff (inter_subset_left (s₁:=v) (s₂:=J)), sdiff_inter_self_left]
    congr 1
    · apply prod_congr rfl
      intro i hi
      simp [sieveOdds,g',(mem_sdiff.mp hi).2]
    · apply prod_congr rfl
      intro i hi
      rw [if_neg]
      intro hit
      apply h0
      exact prod_eq_zero (hv (mem_inter.mp hi).1) (by simp [hit,g',(mem_inter.mp hi).2])
  rw [hf r hr,hf u hu]
  ring

/-- Lemma 7.2 in the Bernoulli model, in its normalized form. The family
need only be closed under deleting the prescribed coordinates. -/
theorem sieve_conditioning (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1) (hJ : J ⊆ s)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset)
    (hdown : ∀ r ∈ B, r \ J ∈ B) (hG : 0 < sieveNormalizer B g) :
    let G := sieveNormalizer B g
    let P := fun t => (∑ r ∈ B, sieveTerm g r t) / G
    let E := ∑ t ∈ s.powerset, sieveMass s (fun i => if i ∈ J then 0 else g i) t * (P t)^2
    (∏ i ∈ J, (1-g i)) ≤ G*E ∧ G*E ≤ (∏ i ∈ J, (1-g i))⁻¹ := by
  intro G P E
  let g' := fun i => if i ∈ J then 0 else g i
  let S := ∑ t ∈ s.powerset, sieveMass s g' t * (∑ r ∈ B, sieveTerm g r t)^2
  let W := fun r u => ∑ t ∈ s.powerset, sieveMass s g' t * (sieveTerm g r t * sieveTerm g u t)
  have hs : S = ∑ r ∈ B, ∑ u ∈ B, W r u := by
    unfold S W
    simp_rw [pow_two, sum_mul_sum, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hp (r) (hr : r ∈ B) (u) (hu : u ∈ B) : 0 ≤ W r u := by
    have h₁ := mem_powerset.mp (hB hr)
    have h₂ := mem_powerset.mp (hB hu)
    unfold W g'
    rw [masked_gram hg J h₁ h₂]
    apply mul_nonneg (mul_nonneg (odds_pos hg (inter_subset_left.trans h₁))
      (odds_pos hg (inter_subset_left.trans h₂)))
    split
    · exact odds_pos hg (sdiff_subset.trans h₁)
    exact le_rfl
  have he : G*E = S/G := by
    have hh : G ≠ 0 := hG.ne'
    unfold E P S g'
    simp_rw [div_pow, ← mul_div_assoc, ← sum_div]
    field_simp
  rw [he]
  constructor
  · rw [le_div_iff₀ hG, mul_comm, hs]
    refine (split_normalizer hg hJ hB hdown).trans ?_
    unfold sieveNormalizer
    refine (sum_le_sum (g:=fun r => ∑ u ∈ B, W r u) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ =>
        sum_nonneg (fun u hu => hp r hr u hu))
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    have hv := mem_powerset.mp (hB h₁)
    apply le_trans _ (single_le_sum (fun u hu => hp r h₁ u hu) h₁)
    unfold W g'
    rw [masked_gram hg J hv hv, sdiff_eq_self_of_disjoint h₂, disjoint_iff_inter_eq_empty.mp h₂]
    simp
  · have hpos := prod_pos (s:=J) (f:=fun i => 1-g i) (fun i hi => sub_pos.mpr (hg i (hJ hi)).2)
    rw [div_le_iff₀ hG, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
    unfold S g'
    rw [← sieve_second_moment hg hB, sum_mul]
    apply sum_le_sum
    intro t _
    rw [mul_right_comm]
    have hh := sieve_mask_mass hg J t
    rw [inter_eq_right.mpr hJ] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
end

/-- Weighted selection at the end of Proposition 7.1. Given a nonempty
set S and a chosen prime r dividing p²+1 for each p in S, select one
modulus and one root. Only the reciprocal sum of the available moduli
is lost, with a factor of two for the two possible roots. -/
theorem select_modulus (S : Finset ℕ) (hs : S.Nonempty) (r : ℕ → ℕ)
    (hp : ∀ p ∈ S, (r p).Prime ∧ r p ∣ p^2+1) :
    ∃ m ∈ S.image r, ∃ t : ℕ, m.Prime ∧ t < m ∧ m ∣ t^2+1 ∧
      (S.card : ℝ) ≤ 2 * ((m : ℝ) * (S.filter (fun p => r p = m ∧ p % m = t)).card) *
        ∑ q ∈ S.image r, (q : ℝ)⁻¹ := by
  let T := fun m t => S.filter (fun p => r p = m ∧ p % m = t)
  let A := fun p => (r p : ℝ) * (T (r p) (p % r p)).card
  obtain ⟨p,hp',hmax⟩ := S.exists_max_image A hs
  have hmod : p % r p ≡ p [MOD r p] := Nat.mod_mod _ _
  refine ⟨r p,mem_image_of_mem r hp', p % r p, (hp p hp').1,
    Nat.mod_lt _ (hp p hp').1.pos,
    (((hmod.pow 2).add_right 1).dvd_iff (dvd_refl _)).mpr (hp p hp').2,?_⟩
  have hsum : (S.card : ℝ) = ∑ q ∈ S.image r, ∑ _ ∈ S.filter (fun i => r i = q), (1:ℝ) := by
    rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem r hi)]
    simp
  rw [hsum, mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨a,ha,hqa⟩ := mem_image.mp hq
  have hprime : q.Prime := hqa ▸ (hp a ha).1
  haveI : Fact q.Prime := ⟨hprime⟩
  let U := S.filter (fun i => r i = q)
  let roots := U.image (· % q)
  have he (i) (hi : i ∈ U) : (i:ZMod q)^2 = -1 := by
    obtain ⟨hh,hi⟩ := mem_filter.mp hi
    have hd : q ∣ i^2+1 := hi ▸ (hp i hh).2
    simpa [add_eq_zero_iff_eq_neg] using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hr : roots.card ≤ 2 := by
    apply le_trans (b:=({a % q, (-(a:ZMod q)).val} : Finset ℕ).card) _ card_le_two
    apply card_le_card
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hh := (he i hi).trans (he a (mem_filter.mpr ⟨ha,hqa⟩)).symm
    rw [mem_insert,mem_singleton,← ZMod.val_natCast,← ZMod.val_natCast q a]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).imp (congrArg ZMod.val) (congrArg ZMod.val)
  have hpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hprime.pos
  change ∑ _ ∈ U, (1:ℝ) ≤ 2 * A p * (q:ℝ)⁻¹
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ U, i % q ∈ roots from
    fun i hi => mem_image_of_mem (· % q) hi) (fun _ => (1:ℝ))]
  calc
    _ ≤ ∑ _ ∈ roots, A p * (q:ℝ)⁻¹ := by
      apply sum_le_sum
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨his,hiq⟩ := mem_filter.mp hi
      have h := hmax i his
      unfold A at h
      rw [hiq] at h
      rw [sum_const,nsmul_eq_mul,mul_one,← div_eq_mul_inv,le_div_iff₀ hpos,mul_comm]
      simpa only [U, T, filter_filter, A] using h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact_mod_cast hr
end AstraShunia
