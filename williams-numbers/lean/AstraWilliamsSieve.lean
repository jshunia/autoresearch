import Mathlib

/-!
# A finite Selberg upper bound with forbidden residues removed

The independent bits record hits on forbidden residue classes. For a
non-unit cofactor some hits are impossible. We compare their second
moment to the independent model before those hits are excluded.
-/

namespace AstraShunia

open Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The mass of a single configuration in a product of Bernoulli laws. -/
def sieveMass (s : Finset ι) (g : ι → ℝ) (t : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ t then g i else 1 - g i

theorem sieve_mass_nonneg {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1) (t : Finset ι) : 0 ≤ sieveMass s g t := by
  apply prod_nonneg
  intro i hi
  split
  · exact (hg i hi).1
  · exact sub_nonneg.mpr (hg i hi).2.le

/-- Expectation of a product of functions of individual bits. -/
theorem sieve_expect_prod (s : Finset ι) (g f₁ f₀ : ι → ℝ) :
    (∑ t ∈ s.powerset, sieveMass s g t * ∏ i ∈ s, if i ∈ t then f₁ i else f₀ i)
    = ∏ i ∈ s, (g i * f₁ i + (1 - g i) * f₀ i) := by
  rw [prod_add]
  apply sum_congr rfl
  intro t ht
  have h : t ⊆ s := mem_powerset.mp ht
  unfold sieveMass
  simp only [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr h,
    filter_notMem_eq_sdiff, prod_mul_distrib]
  ring

theorem sieve_mass_total (s : Finset ι) (g : ι → ℝ) :
    ∑ t ∈ s.powerset, sieveMass s g t = 1 := by
  simpa using sieve_expect_prod s g (fun _ => 1) (fun _ => 1)

def sieveOdds (g : ι → ℝ) (i : ι) : ℝ := g i / (1 - g i)

/-- The value of the unnormalized square root of the sieve weight. -/
def sieveTerm (g : ι → ℝ) (r t : Finset ι) : ℝ :=
  ∏ i ∈ r, if i ∈ t then (-1 : ℝ) else sieveOdds g i

/-- The Gram matrix of the selected sieve monomials is diagonal. -/
theorem sieve_orthogonal {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    {u v : Finset ι} (hu : u ⊆ s) (hv : v ⊆ s) :
    (∑ t ∈ s.powerset, sieveMass s g t * (sieveTerm g u t * sieveTerm g v t)) =
      if u = v then ∏ i ∈ u, sieveOdds g i else 0 := by
  let a := fun (r : Finset ι) (i : ι) => if i ∈ r then (-1 : ℝ) else 1
  let b := fun (r : Finset ι) (i : ι) => if i ∈ r then sieveOdds g i else 1
  let m := fun i => g i * (a u i * a v i) + (1 - g i) * (b u i * b v i)
  have ht (r : Finset ι) (hr : r ⊆ s) (t : Finset ι) :
      sieveTerm g r t = ∏ i ∈ s, if i ∈ t then a r i else b r i := by
    unfold sieveTerm
    rw [← inter_eq_right.mpr hr, ← prod_ite_mem]
    apply prod_congr rfl
    intro i hi
    by_cases h : i ∈ t <;> simp [a, b, h, hi]
  have hmain : (∑ t ∈ s.powerset,
      sieveMass s g t * (sieveTerm g u t * sieveTerm g v t)) = ∏ i ∈ s, m i := by
    dsimp [m]
    rw [← sieve_expect_prod]
    apply sum_congr rfl
    intro t _
    rw [ht u hu, ht v hv, ← prod_mul_distrib]
    apply congrArg (sieveMass s g t * ·)
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ t <;> simp [h]
  rw [hmain]
  split_ifs with huv
  · calc
      _ = ∏ i ∈ s, if i ∈ u then sieveOdds g i else 1 := by
        apply prod_congr rfl
        intro i hi
        have hn := (sub_pos.mpr (hg i hi).2).ne'
        dsimp [m, a, b]
        rw [← huv]
        by_cases h : i ∈ u <;> simp [h, sieveOdds]
        field_simp
        ring
      _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr hu]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ u ↔ i ∈ v) := by
      by_contra! h
      exact huv (Finset.ext h)
    have his : i ∈ s := by
      by_cases h : i ∈ u
      · exact hu h
      · exact hv (by tauto)
    apply prod_eq_zero his
    have hn := (sub_pos.mpr (hg i his).2).ne'
    by_cases h : i ∈ u
    · have hv' : i ∉ v := by tauto
      simp [m, a, b, h, hv', sieveOdds]
      field_simp
      ring
    · have hv' : i ∈ v := by tauto
      simp [m, a, b, h, hv', sieveOdds]
      field_simp
      ring

def sieveNormalizer (B : Finset (Finset ι)) (g : ι → ℝ) : ℝ :=
  ∑ r ∈ B, ∏ i ∈ r, sieveOdds g i

theorem sieve_second_moment {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset) :
    (∑ t ∈ s.powerset, sieveMass s g t * (∑ r ∈ B, sieveTerm g r t)^2)
      = sieveNormalizer B g := by
  simp_rw [pow_two, sum_mul_sum, mul_sum]
  rw [sum_comm]
  unfold sieveNormalizer
  apply sum_congr rfl
  intro r hr
  rw [sum_comm, sum_eq_single_of_mem r hr]
  · simpa only [if_true] using
      sieve_orthogonal hg (mem_powerset.mp (hB hr)) (mem_powerset.mp (hB hr))
  · intro u hu hur
    rw [sieve_orthogonal hg (mem_powerset.mp (hB hr)) (mem_powerset.mp (hB hu)),
      if_neg (Ne.symm hur)]

/-- The expected sum of costs in an independent configuration. -/
theorem sieve_mean_cost (s : Finset ι) (g cost : ι → ℝ) :
    (∑ t ∈ s.powerset, sieveMass s g t * ∑ i ∈ t, cost i) =
      ∑ i ∈ s, g i * cost i := by
  have hm (i : ι) (hi : i ∈ s) :
      ∑ t ∈ s.powerset, sieveMass s g t * (if i ∈ t then (1 : ℝ) else 0) = g i := by
    have e := sieve_expect_prod s g (fun _ => 1) (fun j => if i = j then 0 else 1)
    have e₁ (t : Finset ι) :
        (∏ j ∈ s, if j ∈ t then (1 : ℝ) else if i = j then 0 else 1) =
          if i ∈ t then 1 else 0 := by
      by_cases h : i ∈ t
      · rw [if_pos h]
        apply prod_eq_one
        intro j _
        by_cases hij : i = j
        · simp [← hij, h]
        · simp [hij]
      · rw [if_neg h]
        apply prod_eq_zero hi
        simp [h]
    simp_rw [e₁] at e
    rw [e, prod_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  have h (t : Finset ι) (ht : t ∈ s.powerset) :
      (∑ i ∈ t, cost i) = ∑ i ∈ s, (if i ∈ t then 1 else 0) * cost i := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp ht)]
  trans ∑ t ∈ s.powerset, ∑ i ∈ s, sieveMass s g t * (if i ∈ t then 1 else 0) * cost i
  · apply sum_congr rfl
    intro t ht
    rw [h t ht, mul_sum]
    simp_rw [mul_assoc]
  · rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_mul, hm i hi]

/-- For a cost cut above twice the expected cost, at least half the
independent mass occurs on retained configurations. -/
theorem sieve_markov_cut {s : Finset ι} {g cost : ι → ℝ} {L : ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hL : 0 < L)
    (hmean : ∑ i ∈ s, g i * cost i ≤ L / 2)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset)
    (hcut : ∀ t ⊆ s, (∑ i ∈ t, cost i) ≤ L → t ∈ B) :
    (1 : ℝ) / 2 ≤ ∑ t ∈ B, sieveMass s g t := by
  have hstep : (∑ t ∈ s.powerset,
      (sieveMass s g t * L - sieveMass s g t * ∑ i ∈ t, cost i)) ≤
      ∑ t ∈ s.powerset, if t ∈ B then sieveMass s g t * L else 0 := by
    apply sum_le_sum
    intro t ht
    have hts := mem_powerset.mp ht
    split_ifs with h
    · exact sub_le_self _ (mul_nonneg (sieve_mass_nonneg hg _)
        (sum_nonneg (fun i hi => hc i (hts hi))))
    · exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (le_of_not_ge (fun e => h (hcut t hts e))) (sieve_mass_nonneg hg _))
  rw [sum_sub_distrib, ← sum_mul, sieve_mass_total, one_mul, sieve_mean_cost,
    sum_ite_mem, inter_eq_right.mpr hB, ← sum_mul] at hstep
  apply (mul_le_mul_iff_left₀ hL).mp
  linarith

/-- The normalizing sum is exactly the ratio between the probability of
retaining a configuration and the all-zero probability. -/
theorem sieve_normalizer_identity {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset) :
    sieveNormalizer B g * (∏ i ∈ s, (1 - g i)) =
      ∑ t ∈ B, sieveMass s g t := by
  unfold sieveNormalizer
  rw [sum_mul]
  apply sum_congr rfl
  intro t ht
  have hts := mem_powerset.mp (hB ht)
  rw [← prod_sdiff hts, mul_left_comm, ← prod_mul_distrib]
  unfold sieveMass
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hts, filter_notMem_eq_sdiff,
    mul_comm _ (∏ i ∈ s \ t, (1 - g i))]
  apply congrArg ((∏ i ∈ s \ t, (1 - g i)) * ·)
  exact prod_congr rfl fun i hi => div_mul_cancel₀ _ ((sub_pos.mpr (hg i (hts hi)).2).ne')

/-- If hits on D are impossible, the new law is bounded by the original
law divided by the original probability of avoiding D. -/
theorem sieve_mask_mass {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1) (D t : Finset ι) :
    sieveMass s (fun i => if i ∈ D then 0 else g i) t *
      (∏ i ∈ s ∩ D, (1 - g i)) ≤ sieveMass s g t := by
  unfold sieveMass
  rw [← prod_ite_mem, ← prod_mul_distrib]
  apply prod_le_prod
  · intro i hi
    rcases hg i hi with ⟨hg0,hg1⟩
    by_cases h : i ∈ D <;> by_cases h' : i ∈ t <;> simp [h,h'] <;>
      nlinarith
  intro i hi
  by_cases h : i ∈ D <;> by_cases h' : i ∈ t <;> simp [h,h', (hg i hi).1]

/-- The upper sieve with a cut on logarithmic cost. The same square works
for every set D of coordinates on which hits cannot occur. -/
theorem sieve_masked_upper {s : Finset ι} {g cost : ι → ℝ} {L : ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hL : 0 < L)
    (hmean : ∑ i ∈ s, g i * cost i ≤ L / 2)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset)
    (hcut : ∀ t ⊆ s, (∑ i ∈ t, cost i) ≤ L → t ∈ B)
    (D : Finset ι) :
    let G := sieveNormalizer B g
    let P := fun t => (∑ r ∈ B, sieveTerm g r t) / G
    P ∅ = 1 ∧
      (∑ t ∈ s.powerset, sieveMass s (fun i => if i ∈ D then 0 else g i) t * (P t)^2)
        ≤ 2 * ∏ i ∈ s \ D, (1 - g i) := by
  let G := sieveNormalizer B g
  have hmass : (1 : ℝ) / 2 ≤ G * (∏ i ∈ s, (1 - g i)) := by
    rw [sieve_normalizer_identity hg hB]
    exact sieve_markov_cut hg hc hL hmean hB hcut
  have hprod : 0 < ∏ i ∈ s, (1 - g i) := prod_pos fun i hi => sub_pos.mpr (hg i hi).2
  have hG : 0 < G := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hmass) hprod.le
  dsimp only
  constructor
  · have hzero : (∑ r ∈ B, sieveTerm g r ∅) = sieveNormalizer B g := by
      simp [sieveTerm, sieveNormalizer]
    rw [hzero, div_self hG.ne']
  have hpos : 0 < ∏ i ∈ s ∩ D, (1 - g i) :=
    prod_pos fun i hi => sub_pos.mpr (hg i (mem_inter.mp hi).1).2
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [mul_assoc, show (∏ i ∈ s \ D, (1 - g i)) * (∏ i ∈ s ∩ D, (1 - g i)) =
      ∏ i ∈ s, (1 - g i) by
      rw [← prod_union (sdiff_disjoint.mono_right inter_subset_right), sdiff_union_inter]]
  simp only [div_pow, ← mul_div_assoc, ← sum_div]
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hG 2), sum_mul]
  apply le_trans _ (show (∑ t ∈ s.powerset, sieveMass s g t *
      (∑ r ∈ B, sieveTerm g r t)^2) ≤ 2 * (∏ i ∈ s, (1 - g i)) * G ^ 2 by
    rw [sieve_second_moment hg hB]
    change G ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hmass hG.le])
  apply sum_le_sum
  intro t _
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right (sieve_mask_mass hg D t) (sq_nonneg _)

/-- Probability that a set of positions is missed by fair independent flags. -/
theorem sieve_half_flags_miss (s : Finset ι) {u : Finset ι} (hu : u ⊆ s) :
    (∑ t ∈ s.powerset, sieveMass s (fun _ => 1/2) t *
      (if Disjoint t u then (1 : ℝ) else 0)) = (1/2 : ℝ) ^ u.card := by
  have h (t : Finset ι) (ht : t ∈ s.powerset) :
      (if Disjoint t u then (1 : ℝ) else 0) =
      ∏ i ∈ s, if i ∈ t then (if i ∈ u then 0 else 1) else 1 := by
    split_ifs with hd
    · symm
      apply prod_eq_one
      intro i _
      by_cases h : i ∈ t
      · simp [h, disjoint_left.mp hd h]
      · simp [h]
    · rw [disjoint_left] at hd
      push Not at hd
      obtain ⟨i, hi, hi'⟩ := hd
      symm
      apply prod_eq_zero (mem_powerset.mp ht hi)
      simp [hi, hi']
  trans ∑ t ∈ s.powerset, sieveMass s (fun _ => 1/2) t *
      ∏ i ∈ s, if i ∈ t then (if i ∈ u then (0 : ℝ) else 1) else 1
  · exact sum_congr rfl fun t ht => congrArg (_ * ·) (h t ht)
  rw [sieve_expect_prod]
  trans ∏ i ∈ s, if i ∈ u then (1 : ℝ)/2 else 1
  · apply prod_congr rfl
    intro i _
    split <;> norm_num
  rw [prod_ite_mem, inter_eq_right.mpr hu, prod_const]

/-- Random flagging converts an upper bound for avoidance into a bound for
having at most k indices in the band. No independence of the observed
indices themselves is used. -/
theorem sieve_few_hits {α : Type*} (s : Finset ι) (T : Finset α)
    (u : α → Finset ι) (weight : α → ℝ) (a : ι → ℝ) (K : ℝ) (k : ℕ)
    (hu : ∀ x ∈ T, u x ⊆ s) (hw : ∀ x ∈ T, 0 ≤ weight x)
    (hsieve : ∀ t ⊆ s, (∑ x ∈ T, weight x * (if Disjoint t (u x) then 1 else 0))
      ≤ K * ∏ i ∈ t, (1 - a i)) :
    (∑ x ∈ T with (u x).card ≤ k, weight x) ≤
      2 ^ k * (K * ∏ i ∈ s, (1 - a i / 2)) := by
  let m := sieveMass s (fun _ => 1 / 2)
  have hm (t : Finset ι) : 0 ≤ m t := sieve_mass_nonneg (by intros; norm_num) _
  have hmean : (∑ t ∈ s.powerset, m t * (K * ∏ i ∈ t, (1 - a i))) =
      K * ∏ i ∈ s, (1 - a i / 2) := by
    simp_rw [mul_left_comm (m _) K, ← mul_sum]
    apply congrArg (K * ·)
    trans ∑ t ∈ s.powerset, m t * ∏ i ∈ s, if i ∈ t then (1 - a i) else 1
    · apply sum_congr rfl
      intro t ht
      rw [prod_ite_mem, inter_eq_right.mpr (mem_powerset.mp ht)]
    unfold m
    rw [sieve_expect_prod]
    exact prod_congr rfl (fun i _ => by ring)
  rw [← hmean]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := s.powerset) fun t ht =>
      mul_le_mul_of_nonneg_left (hsieve t (mem_powerset.mp ht)) (hm t)) (by positivity))
  simp_rw [mul_sum]
  rw [sum_comm, sum_filter]
  apply sum_le_sum
  intro x hx
  have hh := sieve_half_flags_miss s (hu x hx)
  change (∑ t ∈ s.powerset, m t * (if Disjoint t (u x) then (1 : ℝ) else 0)) = _ at hh
  have e : (∑ t ∈ s.powerset, (2:ℝ)^k *
      (m t * (weight x * if Disjoint t (u x) then 1 else 0))) =
      (2:ℝ)^k * weight x * (1/2 : ℝ) ^ (u x).card := by
    rw [← hh, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [e]
  split_ifs with h
  · rw [mul_right_comm, one_div, inv_pow, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left (hw x hx) ((one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) h))
  · exact mul_nonneg (mul_nonneg (by positivity) (hw x hx)) (by positivity)

/-- A signed error summed over all bit patterns containing the specified
set of hits. -/
def sieveMoment (s : Finset ι) (μ : Finset ι → ℝ) (v : Finset ι) : ℝ :=
  ∑ t ∈ s.powerset, if v ⊆ t then μ t else 0

/-- Errors in joint-hit counts control the error after inserting a
sieve monomial. The extra set v lets the statement iterate. -/
theorem sieve_term_error {s : Finset ι} {g : ι → ℝ} {δ : ℝ}
    (μ : Finset ι → ℝ) (u v : Finset ι)
    (hg : ∀ i ∈ u, 0 ≤ g i ∧ g i ≤ 1/2)
    (hm : ∀ w ⊆ u ∪ v, |sieveMoment s μ w| ≤ δ) :
    |sieveMoment s (fun t => μ t * sieveTerm g u t) v| ≤ δ * 3 ^ u.card := by
  induction u using Finset.induction_on generalizing v with
  | empty =>
    simpa [sieveTerm] using hm v (by simp)
  | @insert i u hi ih =>
    have hgi := hg i (mem_insert_self _ _)
    have hh : ∀ j ∈ u, 0 ≤ g j ∧ g j ≤ 1/2 := fun j hj => hg j (mem_insert_of_mem hj)
    have hpos : 0 < 1 - g i := by linarith
    have h0 : 0 ≤ sieveOdds g i := div_nonneg hgi.1 hpos.le
    have h1 : sieveOdds g i ≤ 1 :=
      (div_le_one hpos).mpr (by linarith)
    let m := fun t => μ t * sieveTerm g u t
    have hx : |sieveMoment s m v| ≤ δ * 3 ^ u.card := by
      apply ih v hh
      intro w hw
      exact hm w (hw.trans (by rw [insert_union]; exact subset_insert _ _))
    have hy : |sieveMoment s m (insert i v)| ≤ δ * 3 ^ u.card := by
      apply ih (insert i v) hh
      intro w hw
      exact hm w (by rwa [insert_union_comm])
    have he : sieveMoment s (fun t => μ t * sieveTerm g (insert i u) t) v =
        sieveOdds g i * sieveMoment s m v -
          (1 + sieveOdds g i) * sieveMoment s m (insert i v) := by
      unfold sieveMoment
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      dsimp [m, sieveTerm]
      rw [prod_insert hi]
      by_cases h : i ∈ t <;> by_cases h' : v ⊆ t <;>
        simp [h, h', insert_subset_iff] <;> ring
    rw [he, card_insert_of_notMem hi, pow_succ]
    apply le_trans (abs_sub _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 + sieveOdds g i)]
    apply le_trans (add_le_add
      (mul_le_mul h1 hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul (by linarith : 1 + sieveOdds g i ≤ 2) hy (abs_nonneg _) (by norm_num)))
    exact le_of_eq (by ring)

/-- Transfer the full square from the model to the actual weights by
testing only hit sets lying inside the union of two retained sets. -/
theorem sieve_square_error {s : Finset ι} {g : ι → ℝ} {δ : ℝ}
    (μ : Finset ι → ℝ) (B : Finset (Finset ι))
    (hg : ∀ u ∈ B, ∀ i ∈ u, 0 ≤ g i ∧ g i ≤ 1/2)
    (hm : ∀ u ∈ B, ∀ v ∈ B, ∀ w ⊆ u ∪ v, |sieveMoment s μ w| ≤ δ) :
    |∑ t ∈ s.powerset, μ t * (∑ u ∈ B, sieveTerm g u t)^2| ≤
      δ * (∑ u ∈ B, (3:ℝ)^u.card)^2 := by
  simp_rw [pow_two, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro u hu
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro v hv
  have h := sieve_term_error (s := s) (g := g) (δ := δ * 3 ^ u.card)
    (fun t => μ t * sieveTerm g u t) v ∅ (hg v hv) (by
      intro w hw
      rw [union_empty] at hw
      exact sieve_term_error (δ := δ) μ u w (hg u hu)
        (fun t ht => hm u hu v hv t (ht.trans (union_subset_union (Subset.refl _) hw))))
  simpa [sieveMoment, mul_assoc] using h

/-- The independent model gets mixed over cofactors, each of which can
exclude its own set of coordinates. -/
def maskedMixture {α : Type*} (s : Finset ι) (g : ι → ℝ) (T : Finset α)
    (ν : α → ℝ) (D : α → Finset ι) (t : Finset ι) : ℝ :=
  ∑ x ∈ T, ν x * sieveMass s (fun i => if i ∈ D x then 0 else g i) t

theorem sieve_mask_monomial (s : Finset ι) (g : ι → ℝ) {u : Finset ι} (hu : u ⊆ s) :
    sieveMoment s (sieveMass s g) u = ∏ i ∈ u, g i := by
  have he (t : Finset ι) : (if u ⊆ t then sieveMass s g t else 0) =
      sieveMass s g t * (∏ i ∈ s, if i ∈ t then (1:ℝ) else if i ∈ u then 0 else 1) := by
    by_cases ht : u ⊆ t
    · rw [if_pos ht, prod_eq_one _, mul_one]
      intro i _
      by_cases h : i ∈ u
      · simp [ht h]
      · simp [h]
    · rw [if_neg ht]
      obtain ⟨i, hi, hit⟩ := not_subset.mp ht
      rw [prod_eq_zero (hu hi) (by simp [hi, hit]), mul_zero]
  unfold sieveMoment
  simp_rw [he]
  rw [sieve_expect_prod]
  trans ∏ i ∈ s, if i ∈ u then g i else 1
  · exact prod_congr rfl fun i _ => by by_cases hi : i ∈ u <;> simp [hi]
  rw [prod_ite_mem, inter_eq_right.mpr hu]

theorem masked_mixture_moment {α : Type*} (s : Finset ι) (g : ι → ℝ) (T : Finset α)
    (ν : α → ℝ) (D : α → Finset ι) {u : Finset ι} (hu : u ⊆ s) :
    sieveMoment s (maskedMixture s g T ν D) u =
      ∑ x ∈ T, ν x * (∏ i ∈ u, if i ∈ D x then (0:ℝ) else g i) := by
  unfold sieveMoment maskedMixture
  conv_rhs =>
    arg 2
    ext x
    rw [← sieve_mask_monomial s (fun i => if i ∈ D x then 0 else g i) hu]
  unfold sieveMoment
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  split <;> simp_all only [mul_zero, sum_const_zero]

/-- Upper-bound the total mass with no forbidden hit using only joint-hit
estimates through unions of two sets below the sieve cut. -/
theorem sieve_transfer_upper {α : Type*} {s : Finset ι} {g cost : ι → ℝ} {L δ : ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1/2)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hL : 0 < L)
    (hmean : ∑ i ∈ s, g i * cost i ≤ L / 2)
    {B : Finset (Finset ι)} (hB : B ⊆ s.powerset)
    (hcut : ∀ t ⊆ s, (∑ i ∈ t, cost i) ≤ L → t ∈ B)
    (T : Finset α) (ν : α → ℝ) (D : α → Finset ι) (hν : ∀ x ∈ T, 0 ≤ ν x)
    (μ : Finset ι → ℝ) (hμ : ∀ t ∈ s.powerset, 0 ≤ μ t)
    (hm : ∀ u ∈ B, ∀ v ∈ B, ∀ w ⊆ u ∪ v,
      |sieveMoment s μ w - ∑ x ∈ T, ν x * (∏ i ∈ w, if i ∈ D x then 0 else g i)| ≤ δ) :
    μ ∅ ≤ 2 * (∑ x ∈ T, ν x * ∏ i ∈ s \ D x, (1 - g i)) +
      δ * (∑ u ∈ B, (3:ℝ)^u.card)^2 / (sieveNormalizer B g)^2 := by
  let m := maskedMixture s g T ν D
  let Q := fun t => (∑ u ∈ B, sieveTerm g u t)
  let G := sieveNormalizer B g
  let P := fun t => Q t / G
  have hg' : ∀ i ∈ s, 0 ≤ g i ∧ g i < 1 :=
    fun i hi => ⟨(hg i hi).1, lt_of_le_of_lt (hg i hi).2 (by norm_num)⟩
  have hmain : (∑ t ∈ s.powerset, m t * (P t)^2) ≤
      2 * (∑ x ∈ T, ν x * ∏ i ∈ s \ D x, (1 - g i)) := by
    unfold m maskedMixture
    simp_rw [sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro x hx
    simp_rw [mul_assoc, ← mul_sum]
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (sieve_masked_upper hg' hc hL hmean hB hcut (D x)).2 (hν x hx)
  have herror := sieve_square_error (s := s) (g := g) (δ := δ)
    (fun t => μ t - m t) B (fun u hu i hi => hg i ((mem_powerset.mp (hB hu)) hi))
    (by
      intro u hu v hv w hw
      have hws := hw.trans (union_subset
        (mem_powerset.mp (hB hu)) (mem_powerset.mp (hB hv)))
      have e : sieveMoment s (fun t => μ t - m t) w =
          sieveMoment s μ w - sieveMoment s m w := by
        unfold sieveMoment
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro t _
        split <;> simp
      rw [e, masked_mixture_moment s g T ν D hws]
      exact hm u hu v hv w hw)
  have hdiv := div_le_div_of_nonneg_right (le_trans (le_abs_self _) herror) (sq_nonneg G)
  have hnorm : (∑ t ∈ s.powerset, μ t * (P t)^2) -
      (∑ t ∈ s.powerset, m t * (P t)^2) =
        (∑ t ∈ s.powerset, (μ t - m t) * (Q t)^2) / G^2 := by
    simp only [P, div_pow, ← mul_div_assoc, ← sum_div, ← sub_div,
      sub_mul, sum_sub_distrib]
  have hzero : P ∅ = 1 := (sieve_masked_upper hg' hc hL hmean hB hcut ∅).1
  have hz : μ ∅ ≤ ∑ t ∈ s.powerset, μ t * (P t)^2 := by
    have h := single_le_sum (s := s.powerset) (f := fun t => μ t * (P t)^2)
      (fun t ht => mul_nonneg (hμ t ht) (sq_nonneg _))
      (mem_powerset.mpr (empty_subset s))
    simpa only [hzero, one_pow, mul_one] using h
  have hr := hnorm.le.trans hdiv
  change μ ∅ ≤ _ + _ / G ^ 2
  linarith

end

end AstraShunia
