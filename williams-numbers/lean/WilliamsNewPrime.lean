/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.

Includes the algebraic variance expansion (`small_order_variance_core`) adapted from
V. Mele's Apache-2.0 licensed formalization on Prove2Me (2026), generalized to arbitrary
split-estimate error bounds for Section 6 (Proposition 6.1 and Corollary 6.2) of the manuscript.
-/
import Mathlib
import WilliamsAnalyticInputs
import WilliamsKummer
import WilliamsMoments

/-!
# Section 6.2–6.3: Exceptional primes modulo short lists (Proposition 6.1 and Corollary 6.2)

This module proves:
1. `lem_collision_moment` (Section 6.1, eq. (6.1)): even moment `2 k` of character sums
   over short lists `w : Fin R → ℚ` with pairwise disjoint squarefree supports of size
   `≤ L₁` in `(2 Q, X]`:
   `∑_{Q < q ≤ 2 Q} T_k(q) ≤ 4 k! Q² / R^k + (4 k / δ) Q L₁`.
2. `lem_small_order_variance` (eq. (6.5)): variance bound for `A_d(q) - B_d(q) / d`
   deduced from `Williams.Kummer.lem_kummer_split_estimate` (Lemma 6.1).
3. `prop_residue_exceptions` (**Proposition 6.1**, eqs. (6.3)–(6.4)): combined bound on
   the exceptional set `E` of primes `q ∈ (Q, 2 Q]` admitting a low-energy nonidentity
   character of `(ZMod q)ˣ`, plus deletion-robust subset-product coverage outside `E`.
4. `cor_short_exceptions` (**Corollary 6.2**): instantiation at `R = ⌈x^(16 γ)⌉₊`,
   `L₁ = ⌈x^(3 γ)⌉₊`, `J = ⌈x^(7 γ)⌉₊`, giving `|E| ≤ C_γ Q x^(-4 γ)` and coverage after
   any `≤ ⌊x^(γ/2)⌋₊` deletions.
-/

namespace Williams.NewPrime

open Finset BigOperators Classical Additive Williams.Analytic Williams.Kummer

noncomputable section

/-! ### Part 1: Unit reductions of positive rationals coprime to `q` -/

/-- When `q` is prime, `0 < w`, and `q ∉ ratSupp w`, `modLabel q w` is nonzero in `ZMod q`. -/
lemma modLabel_ne_zero {q : ℕ} (hq : q.Prime) {w : ℚ} (hw : 0 < w) (hnot : q ∉ ratSupp w) :
    modLabel q w ≠ 0 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hu0 : 0 < w.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt hw))
  have hv0 : 0 < w.den := w.den_pos
  have hqu : ¬ q ∣ w.num.natAbs := fun hd =>
    hnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq, hd, hu0.ne'⟩))
  have hqv : ¬ q ∣ w.den := fun hd =>
    hnot (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, hd, hv0.ne'⟩))
  have hnum_ne : (w.num : ZMod q) ≠ 0 := by
    have hn : (0 : ℤ) ≤ w.num := (Rat.num_pos.mpr hw).le
    have hcast : (w.num : ZMod q) = ((w.num.natAbs : ℕ) : ZMod q) := by
      conv_lhs => rw [← Int.natAbs_of_nonneg hn]
      simp
    rw [hcast]
    intro hz
    exact hqu ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hden_ne : (w.den : ZMod q) ≠ 0 := fun hz => hqv ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  unfold modLabel
  exact mul_ne_zero hnum_ne (inv_ne_zero hden_ne)

/-- Unit reduction of `w` in `(ZMod q)ˣ` (returns `1` outside the prime/coprime hypotheses
so the definition stays completely non-dependent inside sums and filters). -/
def modLabelUnit (q : ℕ) (w : ℚ) : (ZMod q)ˣ :=
  if h : q.Prime ∧ 0 < w ∧ q ∉ ratSupp w then
    letI : Fact q.Prime := ⟨h.1⟩
    Units.mk0 (modLabel q w) (modLabel_ne_zero h.1 h.2.1 h.2.2)
  else 1

lemma coe_modLabelUnit {q : ℕ} (hq : q.Prime) {w : ℚ} (hw : 0 < w) (hnot : q ∉ ratSupp w) :
    (modLabelUnit q w : ZMod q) = modLabel q w := by
  unfold modLabelUnit
  rw [dif_pos ⟨hq, hw, hnot⟩]
  rfl

lemma isDthPowerMod_of_unit_pow {d q : ℕ} (hq : q.Prime) {w : ℚ} (hw : 0 < w)
    (hnot : q ∉ ratSupp w) (hd : d ∣ q - 1) (_hd_pos : 0 < d) (hd_ne1 : 1 < d)
    (hpow : ∃ y : (ZMod q)ˣ, y ^ d = modLabelUnit q w) :
    IsDthPowerMod d q w := by
  have hB : IsModCongOne d q := by
    obtain ⟨m, hm⟩ := hd
    have hq1 : q = 1 + d * m := by have := hq.one_lt; omega
    unfold IsModCongOne
    rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_ne1]
  obtain ⟨y, hy⟩ := hpow
  refine ⟨hB, (y : ZMod q), ?_⟩
  rw [← Units.val_pow_eq_pow_val, hy, coe_modLabelUnit hq hw hnot]

/-! ### Part 2: Collision moment (Section 6.1, eq. (6.1)) -/

/-- Normalized `2 k`-th character moment `T_k(q)` on `(ZMod q)ˣ`. -/
def momentT (R k q : ℕ) (w : Fin R → ℚ) : ℝ :=
  ((R : ℝ) ^ (2 * k))⁻¹ *
    ∑ ψ : AddChar (Additive (ZMod q)ˣ) ℂ,
      ‖∑ i : Fin R, ψ (ofMul (modLabelUnit q (w i)))‖ ^ (2 * k)

lemma momentT_eq_collisions {R k q : ℕ} (hq : q.Prime) (w : Fin R → ℚ) :
    momentT R k q w =
      (((q - 1 : ℕ) : ℝ) / (R : ℝ) ^ (2 * k)) *
        AstraShunia.tupleCollisions (Finset.univ : Finset (Fin R))
          (fun i => modLabelUnit q (w i)) k := by
  haveI : Fact q.Prime := ⟨hq⟩
  unfold momentT
  rw [AstraShunia.character_even_moment, ZMod.card_units q]
  ring

private lemma padicValRat_prod_fin {p k : ℕ} (hp : p.Prime) {f : Fin k → ℚ}
    (hf : ∀ a, f a ≠ 0) :
    padicValRat p (∏ a : Fin k, f a) = ∑ a : Fin k, padicValRat p (f a) := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      padicValRat.mul (Finset.prod_ne_zero_iff.mpr fun a _ => hf a.castSucc) (hf (Fin.last k)),
      ih fun a => hf a.castSucc]

private lemma rat_prod_eq_implies_perm {R k : ℕ} {w : Fin R → ℚ}
    (hwpos : ∀ i, 0 < w i ∧ w i ≠ 1)
    (hsq : ∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den)
    (hdisj : ∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j)))
    {u v : Fin k → Fin R} (heq : (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ a : Fin k, v a = u (σ a) := by
  -- First show equal fiber cardinalities for every i : Fin R via p-adic valuation!
  have hfib_card : ∀ i : Fin R,
      (Finset.univ.filter (fun a : Fin k => u a = i)).card =
        (Finset.univ.filter (fun a : Fin k => v a = i)).card := by
    intro i
    -- Pick a prime p ∈ ratSupp (w i)
    have hne : (ratSupp (w i)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : (w i).num.natAbs.primeFactors = ∅ := (Finset.union_eq_empty.mp hemp).1
      have h2 : (w i).den.primeFactors = ∅ := (Finset.union_eq_empty.mp hemp).2
      have hu0 : 0 < (w i).num.natAbs :=
        Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt (hwpos i).1))
      have hnum1 : (w i).num.natAbs = 1 := by have := Nat.primeFactors_eq_empty.mp h1; omega
      have hden1 : (w i).den = 1 := by
        have := (w i).den_pos; have := Nat.primeFactors_eq_empty.mp h2; omega
      have hnumZ : (w i).num = 1 := by
        have hnn : 0 ≤ (w i).num := (Rat.num_pos.mpr (hwpos i).1).le
        have hcast := Int.natAbs_of_nonneg hnn
        rw [hnum1] at hcast; exact hcast.symm
      have hw1 : w i = 1 := by
        have hq := Rat.num_div_den (w i)
        rw [hnumZ, hden1] at hq; simpa using hq.symm
      exact (hwpos i).2 hw1
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    haveI : Fact p.Prime := ⟨hpr⟩
    -- Valuation of w j at p is 0 for j ≠ i, and ±1 for j = i
    have hval_ne : ∀ j : Fin R, j ≠ i → padicValRat p (w j) = 0 := by
      intro j hji
      have hnot : p ∉ ratSupp (w j) := fun hmem =>
        (Finset.disjoint_left.mp (hdisj j i hji)) hmem hp
      rw [ratSupp, Finset.mem_union, not_or] at hnot
      have hu_ne : (w j).num.natAbs ≠ 0 :=
        (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt (hwpos j).1))).ne'
      have hv_ne : (w j).den ≠ 0 := (w j).den_pos.ne'
      have hnu : ¬ p ∣ (w j).num.natAbs := fun hd =>
        hnot.1 (Nat.mem_primeFactors.mpr ⟨hpr, hd, hu_ne⟩)
      have hnv : ¬ p ∣ (w j).den := fun hd =>
        hnot.2 (Nat.mem_primeFactors.mpr ⟨hpr, hd, hv_ne⟩)
      unfold padicValRat padicValInt
      rw [padicValNat.eq_zero_of_not_dvd hnu, padicValNat.eq_zero_of_not_dvd hnv]; simp
    have hval_i_ne0 : padicValRat p (w i) ≠ 0 := by
      rcases Finset.mem_union.mp hp with hnum | hden
      · have hd1 : p ∣ (w i).num.natAbs := Nat.dvd_of_mem_primeFactors hnum
        have hnd2 : ¬ p ∣ (w i).den := fun hd2 =>
          hpr.ne_one (Nat.dvd_one.mp ((w i).reduced.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
        have hv1 : padicValNat p (w i).num.natAbs = 1 := by
          have := Nat.factorization_eq_one_of_squarefree (hsq i).1 hpr hd1
          rwa [Nat.factorization_def _ hpr] at this
        have hv2 : padicValNat p (w i).den = 0 := padicValNat.eq_zero_of_not_dvd hnd2
        unfold padicValRat padicValInt
        rw [hv1, hv2]; simp
      · have hd2 : p ∣ (w i).den := Nat.dvd_of_mem_primeFactors hden
        have hnd1 : ¬ p ∣ (w i).num.natAbs := fun hd1 =>
          hpr.ne_one (Nat.dvd_one.mp ((w i).reduced.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
        have hv2 : padicValNat p (w i).den = 1 := by
          have := Nat.factorization_eq_one_of_squarefree (hsq i).2 hpr hd2
          rwa [Nat.factorization_def _ hpr] at this
        have hv1 : padicValNat p (w i).num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hnd1
        unfold padicValRat padicValInt
        rw [hv1, hv2]; simp
    have hsum_val : ∀ f : Fin k → Fin R,
        padicValRat p (∏ a : Fin k, w (f a)) =
          ((Finset.univ.filter (fun a : Fin k => f a = i)).card : ℤ) * padicValRat p (w i) := by
      intro f
      rw [padicValRat_prod_fin hpr fun a => (hwpos (f a)).1.ne']
      have hterm : ∀ a : Fin k, padicValRat p (w (f a)) =
          if f a = i then padicValRat p (w i) else 0 := fun a => by
        by_cases h : f a = i
        · rw [if_pos h, h]
        · rw [if_neg h, hval_ne (f a) h]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 := congrArg (padicValRat p) heq
    rw [hsum_val u, hsum_val v] at h1
    exact Int.ofNat.inj (mul_right_cancel₀ hval_i_ne0 h1)
  -- Glue fiber bijections {a // v a = i} ≃ {a // u a = i} across all i : Fin R!
  have hequiv_fib : ∀ i : Fin R, {a : Fin k // v a = i} ≃ {a : Fin k // u a = i} := fun i =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, hfib_card i])
  let e_v : Fin k ≃ Σ i : Fin R, {a : Fin k // v a = i} :=
    { toFun := fun a => ⟨v a, a, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, h⟩ => by cases h; rfl }
  let e_u : Fin k ≃ Σ i : Fin R, {a : Fin k // u a = i} :=
    { toFun := fun a => ⟨u a, a, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, h⟩ => by cases h; rfl }
  let σ : Equiv.Perm (Fin k) := e_v.trans ((Equiv.sigmaCongrRight hequiv_fib).trans e_u.symm)
  refine ⟨σ, fun a => ?_⟩
  have h1 : u (σ a) = v a := (hequiv_fib (v a) ⟨a, rfl⟩).2
  exact h1.symm

/-- **Collision moment bound (Section 6.1, eq. (6.1))**:
For `0 < δ < 1`, `k ≥ 1`, `X ≥ 100`, `X^δ ≤ Q`, `2 Q ≤ X`, `L₁ ≥ 1`, and `w : Fin R → ℚ`
with pairwise disjoint squarefree supports of size `≤ L₁` in `(2 Q, X]`:
`∑_{Q < q ≤ 2 Q} T_k(q) ≤ 4 * k! * Q² / R^k + (4 * k / δ) * Q * L₁`. -/
theorem lem_collision_moment
    {δ X Q : ℝ} (hδ0 : 0 < δ) (hX : 100 ≤ X) (hQlo : X ^ δ ≤ Q) (_hQhi : 2 * Q ≤ X)
    {R k L₁ : ℕ} (hR : 0 < R) (hk : 1 ≤ k) (hL₁ : 1 ≤ L₁)
    (w : Fin R → ℚ)
    (hwpos : ∀ i, 0 < w i ∧ w i ≠ 1)
    (hsq : ∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den)
    (hsupp : ∀ i, ∀ ℓ ∈ ratSupp (w i), 2 * Q < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ X)
    (hcard : ∀ i, (ratSupp (w i)).card ≤ L₁)
    (hdisj : ∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j))) :
    let W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
    (∑ q ∈ W, momentT R k q w) ≤
      4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k +
        (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ) := by
  have hXpos : 0 < X := by linarith only [hX]
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos δ) hQlo
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
  have hW_mem : ∀ q ∈ W, q.Prime ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q := fun q hq => by
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_filter.mp h1.1
    have hr := Finset.mem_range.mp h2.1
    exact ⟨h2.2, h1.2, (Nat.cast_le.mpr (by omega : q ≤ ⌊2 * Q⌋₊)).trans (Nat.floor_le (by linarith only [hQpos]))⟩
  have hW_not_supp : ∀ q ∈ W, ∀ i : Fin R, q ∉ ratSupp (w i) := fun q hq i hmem => by
    linarith only [(hW_mem q hq).2.2, (hsupp i q hmem).1]
  -- Rewrite ∑_{q ∈ W} T_k(q) ≤ (2 Q / R^(2k)) * ∑_{u, v : Fin k → Fin R} #(W matching u, v)
  have hpi_univ : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin R))) = Finset.univ := by
    ext f; simp
  have hsum_le :
      (∑ q ∈ W, momentT R k q w) ≤
      (2 * Q / (R : ℝ) ^ (2 * k)) *
        ∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
          ((W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
            ∏ a : Fin k, modLabelUnit q (w (v a)))).card : ℝ) := by
    have hq_le : ∀ q ∈ W,
        momentT R k q w ≤
          (2 * Q / (R : ℝ) ^ (2 * k)) *
            ∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
              if (∏ a : Fin k, modLabelUnit q (w (u a))) = ∏ a : Fin k, modLabelUnit q (w (v a))
              then (1 : ℝ) else 0 := by
      intro q hq
      rw [momentT_eq_collisions (hW_mem q hq).1 w]
      dsimp only [AstraShunia.tupleCollisions]
      rw [hpi_univ]
      have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ 2 * Q := by
        have h1 : (q - 1 : ℕ) ≤ q := Nat.sub_le q 1
        exact (Nat.cast_le.mpr h1).trans (hW_mem q hq).2.2
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqm1 (by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    calc ∑ q ∈ W, momentT R k q w
        ≤ ∑ q ∈ W, (2 * Q / (R : ℝ) ^ (2 * k)) *
            ∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
              if (∏ a : Fin k, modLabelUnit q (w (u a))) = ∏ a : Fin k, modLabelUnit q (w (v a))
              then (1 : ℝ) else 0 := Finset.sum_le_sum hq_le
      _ = (2 * Q / (R : ℝ) ^ (2 * k)) *
            ∑ q ∈ W, ∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
              if (∏ a : Fin k, modLabelUnit q (w (u a))) = ∏ a : Fin k, modLabelUnit q (w (v a))
              then (1 : ℝ) else 0 := (Finset.mul_sum _ _ _).symm
      _ = (2 * Q / (R : ℝ) ^ (2 * k)) *
            ∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
              ((W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
                ∏ a : Fin k, modLabelUnit q (w (v a)))).card : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bound W.card ≤ 2 * Q
  have hW_card : (W.card : ℝ) ≤ 2 * Q := by
    have hsub : W ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      have hpr := (hW_mem q hq).1
      have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, by omega⟩
    have hc : W.card ≤ ⌊2 * Q⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith only [hQpos]))
  -- Off-diagonal bound: if ∏ w(u a) ≠ ∏ w(v a), at most (2 * k / δ) * L₁ primes q ∈ W match!
  have hoff_card : ∀ (u v : Fin k → Fin R),
      (∏ a : Fin k, w (u a)) ≠ (∏ a : Fin k, w (v a)) →
      ((W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
        ∏ a : Fin k, modLabelUnit q (w (v a)))).card : ℝ) ≤
        (2 * (k : ℝ) / δ) * (L₁ : ℝ) := by
    intro u v hne
    set Nu : ℕ := ∏ a : Fin k, (w (u a)).num.natAbs
    set Du : ℕ := ∏ a : Fin k, (w (u a)).den
    set Nv : ℕ := ∏ a : Fin k, (w (v a)).num.natAbs
    set Dv : ℕ := ∏ a : Fin k, (w (v a)).den
    have hDu_pos : 0 < Du := Finset.prod_pos fun a _ => (w (u a)).den_pos
    have hDv_pos : 0 < Dv := Finset.prod_pos fun a _ => (w (v a)).den_pos
    have hNu_pos : 0 < Nu := Finset.prod_pos fun a _ =>
      Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt (hwpos (u a)).1))
    have hNv_pos : 0 < Nv := Finset.prod_pos fun a _ =>
      Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt (hwpos (v a)).1))
    have hrat_eq : ∀ f : Fin k → Fin R,
        (∏ a : Fin k, w (f a)) =
          ((∏ a : Fin k, (w (f a)).num.natAbs : ℕ) : ℚ) / ((∏ a : Fin k, (w (f a)).den : ℕ) : ℚ) := by
      intro f
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hnn : (0 : ℤ) ≤ (w (f a)).num := (Rat.num_pos.mpr (hwpos (f a)).1).le
      have hcast : (((w (f a)).num.natAbs : ℕ) : ℚ) = ((w (f a)).num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
      rw [hcast, Rat.num_div_den]
    have hcross_ne : Nu * Dv ≠ Nv * Du := by
      intro hEq
      apply hne
      rw [hrat_eq u, hrat_eq v]
      have hDuQ : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDu_pos.ne'
      have hDvQ : (Dv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDv_pos.ne'
      rw [div_eq_div_iff hDuQ hDvQ]
      exact_mod_cast hEq
    let Δ : ℕ := Int.natAbs ((Nu * Dv : ℤ) - (Nv * Du : ℤ))
    have hΔ_pos : 0 < Δ := by
      refine Int.natAbs_pos.mpr (sub_ne_zero.mpr ?_)
      exact_mod_cast hcross_ne
    -- Every q in the filter divides Δ!
    set S_q := W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
      ∏ a : Fin k, modLabelUnit q (w (v a)))
    have hSq_dvd : ∀ q ∈ S_q, q ∣ Δ := by
      intro q hq
      obtain ⟨hqW, hprod⟩ := Finset.mem_filter.mp hq
      have hq_pr := (hW_mem q hqW).1
      have hcast := congrArg (fun g : (ZMod q)ˣ => (g : ZMod q)) hprod
      have hside : ∀ f : Fin k → Fin R,
          ((∏ a : Fin k, modLabelUnit q (w (f a)) : (ZMod q)ˣ) : ZMod q) *
            ((∏ a : Fin k, (w (f a)).den : ℕ) : ZMod q) =
            ((∏ a : Fin k, (w (f a)).num.natAbs : ℕ) : ZMod q) := by
        intro f
        have h1 : ((∏ a : Fin k, modLabelUnit q (w (f a)) : (ZMod q)ˣ) : ZMod q) =
            ∏ a : Fin k, modLabel q (w (f a)) := by
          have hmp := map_prod (Units.coeHom (ZMod q)) (fun a => modLabelUnit q (w (f a))) Finset.univ
          simp only [Units.coeHom_apply] at hmp
          rw [hmp]
          exact Finset.prod_congr rfl fun a _ =>
            coe_modLabelUnit hq_pr (hwpos (f a)).1 (hW_not_supp q hqW (f a))
        rw [h1, Nat.cast_prod, ← Finset.prod_mul_distrib, Nat.cast_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        haveI : Fact q.Prime := ⟨hq_pr⟩
        have hden_ne : ((w (f a)).den : ZMod q) ≠ 0 := by
          intro hz
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
          exact hW_not_supp q hqW (f a)
            (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, (w (f a)).den_pos.ne'⟩))
        have hnn : (0 : ℤ) ≤ (w (f a)).num := (Rat.num_pos.mpr (hwpos (f a)).1).le
        have hnum_cast : ((w (f a)).num : ZMod q) = (((w (f a)).num.natAbs : ℕ) : ZMod q) := by
          conv_lhs => rw [← Int.natAbs_of_nonneg hnn]
          simp
        unfold modLabel
        rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one, hnum_cast]
      have hmodZ : ((Nu * Dv : ℕ) : ZMod q) = ((Nv * Du : ℕ) : ZMod q) := by
        push_cast
        calc (Nu : ZMod q) * (Dv : ZMod q)
            = (((∏ a : Fin k, modLabelUnit q (w (u a)) : (ZMod q)ˣ) : ZMod q) * (Du : ZMod q)) * (Dv : ZMod q) := by
              rw [hside u]
          _ = (((∏ a : Fin k, modLabelUnit q (w (v a)) : (ZMod q)ˣ) : ZMod q) * (Dv : ZMod q)) * (Du : ZMod q) := by
              rw [hcast]; ring
          _ = (Nv : ZMod q) * (Du : ZMod q) := by rw [hside v]
      have hsub0 : (Int.cast ((Nu * Dv : ℤ) - (Nv * Du : ℤ)) : ZMod q) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact_mod_cast hmodZ
      have hdvdZ : (q : ℤ) ∣ (Nu * Dv : ℤ) - (Nv * Du : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
      exact Int.natCast_dvd.mp hdvdZ
    -- Upper bound Δ ≤ X^(2 k L₁)
    have hwi_le : ∀ i : Fin R, (((w i).num.natAbs * (w i).den : ℕ) : ℝ) ≤ X ^ L₁ := by
      intro i
      have hdisj_uv : Disjoint (w i).num.natAbs.primeFactors (w i).den.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpu hpv
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpu
        exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (w i).reduced
          (Nat.dvd_of_mem_primeFactors hpu) (Nat.dvd_of_mem_primeFactors hpv))
      have hprod_eq : (w i).num.natAbs * (w i).den = ∏ ℓ ∈ ratSupp (w i), ℓ := by
        rw [ratSupp, Finset.prod_union hdisj_uv,
          Nat.prod_primeFactors_of_squarefree (hsq i).1,
          Nat.prod_primeFactors_of_squarefree (hsq i).2]
      rw [hprod_eq, Nat.cast_prod]
      calc ∏ ℓ ∈ ratSupp (w i), (ℓ : ℝ)
          ≤ ∏ _ℓ ∈ ratSupp (w i), X :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun ℓ hℓ => (hsupp i ℓ hℓ).2
        _ = X ^ (ratSupp (w i)).card := Finset.prod_const X
        _ ≤ X ^ L₁ := pow_le_pow_right₀ (by linarith only [hX]) (hcard i)
    have hf_prod_le : ∀ f : Fin k → Fin R,
        (((∏ a : Fin k, (w (f a)).num.natAbs) * (∏ a : Fin k, (w (f a)).den) : ℕ) : ℝ) ≤ X ^ (k * L₁) := by
      intro f
      rw [← Finset.prod_mul_distrib, Nat.cast_prod]
      calc ∏ a : Fin k, (((w (f a)).num.natAbs * (w (f a)).den : ℕ) : ℝ)
          ≤ ∏ _a : Fin k, X ^ L₁ :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun a _ => hwi_le (f a)
        _ = (X ^ L₁) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = X ^ (k * L₁) := by rw [← pow_mul, mul_comm]
    have hΔ_le : (Δ : ℝ) ≤ X ^ (2 * k * L₁) := by
      have hNuDv_le : ((Nu * Dv : ℕ) : ℝ) ≤ X ^ (2 * k * L₁) := by
        have h1 : Nu * Dv ≤ (Nu * Du) * (Nv * Dv) := by
          have : 1 ≤ Du * Nv := Nat.mul_pos hDu_pos hNv_pos
          calc Nu * Dv = (Nu * Dv) * 1 := (Nat.mul_one _).symm
            _ ≤ (Nu * Dv) * (Du * Nv) := Nat.mul_le_mul_left _ this
            _ = (Nu * Du) * (Nv * Dv) := by ring
        calc ((Nu * Dv : ℕ) : ℝ) ≤ (((Nu * Du) * (Nv * Dv) : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ((Nu * Du : ℕ) : ℝ) * ((Nv * Dv : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ X ^ (k * L₁) * X ^ (k * L₁) := mul_le_mul (hf_prod_le u) (hf_prod_le v) (by positivity) (by positivity)
          _ = X ^ (2 * k * L₁) := by rw [← pow_add]; congr 1; ring
      have hNvDu_le : ((Nv * Du : ℕ) : ℝ) ≤ X ^ (2 * k * L₁) := by
        have h1 : Nv * Du ≤ (Nu * Du) * (Nv * Dv) := by
          have : 1 ≤ Nu * Dv := Nat.mul_pos hNu_pos hDv_pos
          calc Nv * Du = (Nv * Du) * 1 := (Nat.mul_one _).symm
            _ ≤ (Nv * Du) * (Nu * Dv) := Nat.mul_le_mul_left _ this
            _ = (Nu * Du) * (Nv * Dv) := by ring
        calc ((Nv * Du : ℕ) : ℝ) ≤ (((Nu * Du) * (Nv * Dv) : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ((Nu * Du : ℕ) : ℝ) * ((Nv * Dv : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ X ^ (k * L₁) * X ^ (k * L₁) := mul_le_mul (hf_prod_le u) (hf_prod_le v) (by positivity) (by positivity)
          _ = X ^ (2 * k * L₁) := by rw [← pow_add]; congr 1; ring
      have hΔ_nat : Δ ≤ max (Nu * Dv) (Nv * Du) := by dsimp only [Δ]; omega
      have hΔ_R : (Δ : ℝ) ≤ max ((Nu * Dv : ℕ) : ℝ) ((Nv * Du : ℕ) : ℝ) := by exact_mod_cast hΔ_nat
      exact hΔ_R.trans (max_le hNuDv_le hNvDu_le)
    -- Product of distinct primes in S_q divides Δ, so Q ^ S_q.card ≤ Δ ≤ X ^ (2 k L₁)
    have hSq_sub : S_q ⊆ Δ.primeFactors := fun q hq =>
      Nat.mem_primeFactors.mpr ⟨(hW_mem q (Finset.mem_filter.mp hq).1).1, hSq_dvd q hq, hΔ_pos.ne'⟩
    have hQpow_le : Q ^ S_q.card ≤ (Δ : ℝ) := by
      have hprod_dvd : (∏ q ∈ S_q, q) ∣ Δ :=
        (Finset.prod_dvd_prod_of_subset S_q Δ.primeFactors id hSq_sub).trans (Nat.prod_primeFactors_dvd Δ)
      have hprod_le : (∏ q ∈ S_q, (q : ℝ)) ≤ (Δ : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hΔ_pos hprod_dvd
      calc Q ^ S_q.card = ∏ _q ∈ S_q, Q := (Finset.prod_const Q).symm
        _ ≤ ∏ q ∈ S_q, (q : ℝ) := Finset.prod_le_prod (fun _ _ => hQpos.le)
            fun q hq => (hW_mem q (Finset.mem_filter.mp hq).1).2.1.le
        _ ≤ (Δ : ℝ) := hprod_le
    have hlog := Real.log_le_log (pow_pos hQpos _) (hQpow_le.trans hΔ_le)
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlogQ_ge : δ * Real.log X ≤ Real.log Q := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos δ) hQlo
      rwa [Real.log_rpow hXpos] at h1
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX])
    have h1 : (S_q.card : ℝ) * (δ * Real.log X) ≤ (2 * (k : ℝ) * (L₁ : ℝ)) * Real.log X := by
      have h2 := mul_le_mul_of_nonneg_left hlogQ_ge (Nat.cast_nonneg S_q.card)
      push_cast at hlog
      linarith only [h2, hlog]
    have h2 : (S_q.card : ℝ) * δ ≤ 2 * (k : ℝ) * (L₁ : ℝ) := by
      have h1' : ((S_q.card : ℝ) * δ) * Real.log X ≤ (2 * (k : ℝ) * (L₁ : ℝ)) * Real.log X := by
        linarith only [h1]
      exact le_of_mul_le_mul_right h1' hlogX_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
    exact h2
  -- Split double sum into diagonal (∏ w(u a) = ∏ w(v a)) and off-diagonal
  have hdiag_count : ∀ u : Fin k → Fin R,
      ((Finset.univ.filter (fun v : Fin k → Fin R =>
        (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a))).card : ℝ) ≤ (k.factorial : ℝ) := by
    intro u
    have hsub : (Finset.univ.filter (fun v : Fin k → Fin R =>
        (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a))) ⊆
        (Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ => fun a => u (σ a)) := by
      intro v hv
      obtain ⟨σ, hσ⟩ := rat_prod_eq_implies_perm hwpos hsq hdisj (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, funext fun a => (hσ a).symm⟩
    have hc : (Finset.univ.filter (fun v : Fin k → Fin R =>
        (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a))).card ≤ k.factorial := by
      calc _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ => fun a => u (σ a))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
        _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hc
  have hdouble_le :
      (∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
        ((W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
          ∏ a : Fin k, modLabelUnit q (w (v a)))).card : ℝ)) ≤
      (R : ℝ) ^ k * (k.factorial : ℝ) * (2 * Q) +
        (R : ℝ) ^ (2 * k) * ((2 * (k : ℝ) / δ) * (L₁ : ℝ)) := by
    have hterm : ∀ (u v : Fin k → Fin R),
        ((W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
          ∏ a : Fin k, modLabelUnit q (w (v a)))).card : ℝ) ≤
        (if (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a) then 2 * Q else 0) +
          (2 * (k : ℝ) / δ) * (L₁ : ℝ) := by
      intro u v
      by_cases heq : (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a)
      · rw [if_pos heq]
        have h1 : ((W.filter (fun q => (∏ a : Fin k, modLabelUnit q (w (u a))) =
            ∏ a : Fin k, modLabelUnit q (w (v a)))).card : ℝ) ≤ (W.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : 0 ≤ (2 * (k : ℝ) / δ) * (L₁ : ℝ) := by positivity
        linarith only [h1, hW_card, h2]
      · rw [if_neg heq, zero_add]
        exact hoff_card u v heq
    have hcard_fn : ((Finset.univ : Finset (Fin k → Fin R)).card : ℝ) = (R : ℝ) ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    calc _ ≤ ∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
            ((if (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a) then 2 * Q else 0) +
              (2 * (k : ℝ) / δ) * (L₁ : ℝ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
      _ = (∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
            if (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a) then 2 * Q else 0) +
          (∑ _u : Fin k → Fin R, ∑ _v : Fin k → Fin R, (2 * (k : ℝ) / δ) * (L₁ : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (R : ℝ) ^ k * (k.factorial : ℝ) * (2 * Q) +
            (R : ℝ) ^ (2 * k) * ((2 * (k : ℝ) / δ) * (L₁ : ℝ)) := by
          refine add_le_add ?_ ?_
          · calc (∑ u : Fin k → Fin R, ∑ v : Fin k → Fin R,
                    if (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a) then 2 * Q else 0)
                = (∑ u : Fin k → Fin R,
                    ((Finset.univ.filter (fun v : Fin k → Fin R =>
                      (∏ a : Fin k, w (u a)) = ∏ a : Fin k, w (v a))).card : ℝ) * (2 * Q)) := by
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ (∑ _u : Fin k → Fin R, (k.factorial : ℝ) * (2 * Q)) :=
                  Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdiag_count u) (by positivity)
              _ = (R : ℝ) ^ k * (k.factorial : ℝ) * (2 * Q) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_fn]; ring
          · rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_fn,
              ← mul_assoc, ← pow_add, show k + k = 2 * k by omega]
  calc ∑ q ∈ W, momentT R k q w
      ≤ (2 * Q / (R : ℝ) ^ (2 * k)) *
          ((R : ℝ) ^ k * (k.factorial : ℝ) * (2 * Q) +
            (R : ℝ) ^ (2 * k) * ((2 * (k : ℝ) / δ) * (L₁ : ℝ))) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hdouble_le (by positivity))
    _ = 4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ) := by
        have hRk_ne : (R : ℝ) ^ k ≠ 0 := pow_ne_zero k hRpos.ne'
        have hR2k_eq : (R : ℝ) ^ (2 * k) = ((R : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [hR2k_eq]
        field_simp [hRk_ne]
        ring

/-! ### Part 3: Small-order variance bound (eq. (6.5)) -/

/-- Fraction `A_d(q) = R⁻¹ ∑_i I_i(q)` of ratios that are `d`-th powers mod `q` (when `q ≡ 1 [MOD d]`). -/
def powerFrac (R d q : ℕ) (w : Fin R → ℚ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ i : Fin R, if IsDthPowerMod d q (w i) then (1 : ℝ) else 0

/-- General algebraic variance expansion (eq. (6.5)), parameterized over an arbitrary
split-estimate error `E_split ≥ 0` (adapted from V. Mele's Apache-2.0 Prove2Me proof). -/
lemma small_order_variance_core
    (R : ℕ) (hRpos : 0 < (R : ℝ)) (d : ℕ) (hd2 : 2 ≤ d)
    (Q E_split : ℝ) (hE : 0 ≤ E_split)
    (W : Finset ℕ) (w : Fin R → ℚ)
    (hsplit : ∀ S : Finset (Fin R), S.card ≤ 2 →
      |(∑ q ∈ W, if IsModCongOne d q ∧ ∀ i ∈ S, IsDthPowerMod d q (w i) then Real.log q else 0) -
        Q / (((d : ℝ) - 1) * (d : ℝ) ^ S.card)| ≤ E_split) :
    ∑ q ∈ W, Real.log q *
        (powerFrac R d q w - (if IsModCongOne d q then (1 : ℝ) else 0) / (d : ℝ)) ^ 2 ≤
      (Q / ((d : ℝ) - 1)) * ((1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) / (R : ℝ)) + 4 * E_split := by
  have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdne : (d : ℝ) ≠ 0 := hdposR.ne'
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hd1ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  let f : Fin R → ℕ → ℝ := fun i q => if IsDthPowerMod d q (w i) then (1 : ℝ) else 0
  let b : ℕ → ℝ := fun q => if IsModCongOne d q then (1 : ℝ) else 0
  let P : Fin R → Fin R → ℝ := fun i j => ∑ q ∈ W, Real.log q * (f i q * f j q)
  let T1 : Fin R → ℝ := fun i => ∑ q ∈ W, Real.log q * f i q
  let T0 : ℝ := ∑ q ∈ W, Real.log q * b q
  let M1 : ℝ := Q / (((d : ℝ) - 1) * (d : ℝ))
  let M2 : ℝ := Q / (((d : ℝ) - 1) * (d : ℝ) ^ 2)
  let M0 : ℝ := Q / ((d : ℝ) - 1)
  have hf_sq : ∀ i q, f i q * f i q = f i q := fun i q => by dsimp [f]; split_ifs <;> norm_num
  have hf_b : ∀ i q, f i q * b q = f i q := fun i q => by
    dsimp [f, b]; by_cases h : IsDthPowerMod d q (w i)
    · rw [if_pos h, if_pos h.1]; norm_num
    · rw [if_neg h]; simp
  have hb_sq : ∀ q, b q * b q = b q := fun q => by dsimp [b]; split_ifs <;> norm_num
  have hpoint : ∀ q : ℕ,
      Real.log q * (powerFrac R d q w - b q / (d : ℝ)) ^ 2 =
        ((R : ℝ) ^ 2)⁻¹ * (Real.log q * ∑ i : Fin R, ∑ j : Fin R, f i q * f j q) -
        (2 / ((R : ℝ) * (d : ℝ))) * (Real.log q * ∑ i : Fin R, f i q) +
        (1 / (d : ℝ) ^ 2) * (Real.log q * b q) := by
    intro q
    set s : ℝ := ∑ i : Fin R, f i q with hs
    have hss : s * s = ∑ i : Fin R, ∑ j : Fin R, f i q * f j q := by
      rw [hs]; simpa using Finset.sum_mul_sum Finset.univ Finset.univ (fun i => f i q) (fun j => f j q)
    have hsb : s * b q = s := by rw [hs, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => hf_b i q
    have halg : ((R : ℝ)⁻¹ * s - b q / (d : ℝ)) ^ 2 =
        ((R : ℝ) ^ 2)⁻¹ * (s * s) - (2 / ((R : ℝ) * (d : ℝ))) * s + (1 / (d : ℝ) ^ 2) * b q := by
      field_simp [hRne, hdne]
      linear_combination (-2 * (R : ℝ) * (d : ℝ)) * hsb + (R : ℝ) ^ 2 * (hb_sq q)
    change Real.log q * ((R : ℝ)⁻¹ * s - b q / (d : ℝ)) ^ 2 = _
    rw [halg, hss]; ring
  have hexp :
      (∑ q ∈ W, Real.log q * (powerFrac R d q w - b q / (d : ℝ)) ^ 2) =
        ((R : ℝ) ^ 2)⁻¹ * (∑ i : Fin R, ∑ j : Fin R, P i j) -
        (2 / ((R : ℝ) * (d : ℝ))) * (∑ i : Fin R, T1 i) +
        (1 / (d : ℝ) ^ 2) * T0 := by
    have hP_swap : (∑ q ∈ W, Real.log q * ∑ i : Fin R, ∑ j : Fin R, f i q * f j q) =
        ∑ i : Fin R, ∑ j : Fin R, P i j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hT1_swap : (∑ q ∈ W, Real.log q * ∑ i : Fin R, f i q) = ∑ i : Fin R, T1 i := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun q _ => hpoint q, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hP_swap, hT1_swap]
  have hsingle : ∀ i : Fin R, |T1 i - M1| ≤ E_split := fun i => by
    have hb := hsplit {i} (by simp)
    have hsum_eq : (∑ q ∈ W, if IsModCongOne d q ∧ ∀ j ∈ ({i} : Finset (Fin R)), IsDthPowerMod d q (w j)
        then Real.log q else 0) = T1 i := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [f]; by_cases h : IsDthPowerMod d q (w i)
      · simp [h, h.1]
      · simp [h]
    rw [hsum_eq] at hb; simpa [M1] using hb
  have hpair : ∀ i j : Fin R, i ≠ j → |P i j - M2| ≤ E_split := fun i j hij => by
    have hcard : ({i, j} : Finset (Fin R)).card = 2 := Finset.card_pair hij
    have hb := hsplit {i, j} (by omega)
    have hsum_eq : (∑ q ∈ W, if IsModCongOne d q ∧ ∀ k ∈ ({i, j} : Finset (Fin R)), IsDthPowerMod d q (w k)
        then Real.log q else 0) = P i j := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [f]
      by_cases hi : IsDthPowerMod d q (w i)
      · by_cases hj : IsDthPowerMod d q (w j)
        · simp [hi, hj, hi.1]
        · simp [hi, hj]
      · simp [hi]
    rw [hsum_eq, hcard] at hb; simpa [M2] using hb
  have hT0 : |T0 - M0| ≤ E_split := by
    have hb := hsplit ∅ (by simp)
    have hsum_eq : (∑ q ∈ W, if IsModCongOne d q ∧ ∀ j ∈ (∅ : Finset (Fin R)), IsDthPowerMod d q (w j)
        then Real.log q else 0) = T0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [b]; by_cases h : IsModCongOne d q <;> simp [h]
    rw [hsum_eq] at hb; simpa [M0] using hb
  have hPbound : ∀ i j : Fin R, |P i j - (if i = j then M1 else M2)| ≤ E_split := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
      have hdiag : P i i = T1 i := Finset.sum_congr rfl fun q _ => by rw [hf_sq i q]
      rw [hdiag]; exact hsingle i
    · rw [if_neg hij]; exact hpair i j hij
  have hsum_if : (∑ i : Fin R, ∑ j : Fin R, if i = j then M1 else M2) =
      (R : ℝ) * M1 + ((R : ℝ) ^ 2 - (R : ℝ)) * M2 := by
    have hinner : ∀ i : Fin R, (∑ j : Fin R, if i = j then M1 else M2) = M1 + ((R : ℝ) - 1) * M2 := by
      intro i
      have h1 : (∑ j : Fin R, if i = j then M1 else M2) =
          (∑ _j : Fin R, M2) + ∑ j : Fin R, if i = j then M1 - M2 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
      rw [h1, Finset.sum_eq_single i (fun j _ hj => if_neg (Ne.symm hj)) (fun hi => absurd (Finset.mem_univ i) hi),
        if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hD_le : (∑ i : Fin R, ∑ j : Fin R, P i j) ≤
      (R : ℝ) * M1 + ((R : ℝ) ^ 2 - (R : ℝ)) * M2 + (R : ℝ) ^ 2 * E_split := by
    have hbd : |(∑ i : Fin R, ∑ j : Fin R, P i j) - ((R : ℝ) * M1 + ((R : ℝ) ^ 2 - (R : ℝ)) * M2)| ≤
        (R : ℝ) ^ 2 * E_split := by
      rw [← hsum_if]; simp_rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ i : Fin R, |∑ j : Fin R, (P i j - if i = j then M1 else M2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin R, ∑ j : Fin R, |P i j - if i = j then M1 else M2| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin R, ∑ _j : Fin R, E_split :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hPbound i j
        _ = (R : ℝ) ^ 2 * E_split := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith only [(abs_le.mp hbd).2]
  have hX_ge : (R : ℝ) * M1 - (R : ℝ) * E_split ≤ ∑ i : Fin R, T1 i := by
    have hbd : |(∑ i : Fin R, T1 i) - (R : ℝ) * M1| ≤ (R : ℝ) * E_split := by
      have heq : (∑ i : Fin R, T1 i) - (R : ℝ) * M1 = ∑ i : Fin R, (T1 i - M1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [heq]
      calc _ ≤ ∑ i : Fin R, |T1 i - M1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin R, E_split := Finset.sum_le_sum fun i _ => hsingle i
        _ = (R : ℝ) * E_split := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [(abs_le.mp hbd).1]
  have hB_le : T0 ≤ M0 + E_split := by linarith only [(abs_le.mp hT0).2]
  have hmain_eq :
      ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * M1 + ((R : ℝ) ^ 2 - (R : ℝ)) * M2 + (R : ℝ) ^ 2 * E_split) -
        (2 / ((R : ℝ) * (d : ℝ))) * ((R : ℝ) * M1 - (R : ℝ) * E_split) +
        (1 / (d : ℝ) ^ 2) * (M0 + E_split) =
      (Q / ((d : ℝ) - 1)) * ((1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) / (R : ℝ)) +
        E_split * (1 + 2 / (d : ℝ) + 1 / (d : ℝ) ^ 2) := by
    dsimp [M1, M2, M0]; field_simp [hRne, hdne, hd1ne]; ring
  have herr_coeff : 1 + 2 / (d : ℝ) + 1 / (d : ℝ) ^ 2 ≤ 4 := by
    have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hinv_nn : 0 ≤ 1 / (d : ℝ) := by positivity
    have h1 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2R
    have h2 : 1 / (d : ℝ) ^ 2 ≤ 1 / 4 := by
      have : (1 / (d : ℝ)) ^ 2 = 1 / (d : ℝ) ^ 2 := by rw [div_pow, one_pow]
      rw [← this]; nlinarith only [h1, hinv_nn]
    have h2d : 2 / (d : ℝ) = 2 * (1 / (d : ℝ)) := by ring
    linarith only [h1, h2, h2d]
  have hstep :
      ((R : ℝ) ^ 2)⁻¹ * (∑ i : Fin R, ∑ j : Fin R, P i j) -
        (2 / ((R : ℝ) * (d : ℝ))) * (∑ i : Fin R, T1 i) + (1 / (d : ℝ) ^ 2) * T0 ≤
      ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * M1 + ((R : ℝ) ^ 2 - (R : ℝ)) * M2 + (R : ℝ) ^ 2 * E_split) -
        (2 / ((R : ℝ) * (d : ℝ))) * ((R : ℝ) * M1 - (R : ℝ) * E_split) +
        (1 / (d : ℝ) ^ 2) * (M0 + E_split) := by
    have h1 := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ ((R : ℝ) ^ 2)⁻¹)
    have h2 := mul_le_mul_of_nonneg_left hX_ge (by positivity : (0 : ℝ) ≤ 2 / ((R : ℝ) * (d : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left hB_le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2)
    linarith only [h1, h2, h3]
  rw [hexp]
  exact hstep.trans (by rw [hmain_eq]; nlinarith only [herr_coeff, hE])

/-! ### Part 4: Proposition 6.1 and Corollary 6.2 -/

/-- **Proposition 6.1 (`prop_residue_exceptions`, eqs. (6.3)–(6.4))**:
Given `HasPrimeIdealBound`, `0 < δ < 1`, `k ≥ 1`, `X ≥ 100`, `Q ≥ 100`, `X^δ ≤ Q`, `2 Q ≤ X`,
`R, L₁ ≥ 1`, `2 ≤ J < Q`, positive squarefree rationals `w : Fin R → ℚ` with pairwise
disjoint supports of size `≤ L₁` in `(2 Q, X]`, and `E > 0` with `8 * k * J^2 * E ≤ R`:

1. The exceptional set `E_bad` of primes `q ∈ (Q, 2 Q]` admitting a nonidentity character `ξ`
   of `(ZMod q)ˣ` with chord energy `∑_i ‖1 - ξ(w_i)‖² ≤ E` satisfies
   `|E_bad| ≤ C_res * ((Q² / R^k + Q L₁) / J + J * (Q / R + √Q L₁ (log X)²))`.
2. For every `q ∈ (Q, 2 Q] \ E_bad` and `m : ℕ` with `8 * log (2 Q) + 4 * m < E`,
   subset products of `{w_i}` cover `(ZMod q)ˣ` after deleting any `≤ m` indices! -/
theorem prop_residue_exceptions
    (hPI : HasPrimeIdealBound)
    {δ : ℝ} (hδ0 : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_res : ℝ, 0 < C_res ∧
      ∀ (X Q E : ℝ), 100 ≤ X → 100 ≤ Q → X ^ δ ≤ Q → 2 * Q ≤ X → 0 < E →
        ∀ (R L₁ J : ℕ), 0 < R → 1 ≤ L₁ → 2 ≤ J → (J : ℝ) < Q →
          8 * (k : ℝ) * (J : ℝ) ^ 2 * E ≤ (R : ℝ) →
          ∀ (w : Fin R → ℚ),
            (∀ i, 0 < w i ∧ w i ≠ 1) →
            (∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den) →
            (∀ i, ∀ ℓ ∈ ratSupp (w i), 2 * Q < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ X) →
            (∀ i, (ratSupp (w i)).card ≤ L₁) →
            (∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j))) →
            let W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
            let E_bad := W.filter (fun q =>
              ∃ ψ : AddChar (Additive (ZMod q)ˣ) ℂ, ψ ≠ 1 ∧
                (∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2) ≤ E)
            (E_bad.card : ℝ) ≤
              C_res * ((Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) / (J : ℝ) +
                (J : ℝ) * (Q / (R : ℝ) + Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2)) ∧
            (∀ q ∈ W \ E_bad, ∀ (m : ℕ), 8 * Real.log (2 * Q) + 4 * (m : ℝ) < E →
              ∀ t : Finset (Fin R), R ≤ t.card + m →
                ∀ g : (ZMod q)ˣ, ∃ u ⊆ t, ∏ i ∈ u, modLabelUnit q (w i) = g) := by
  obtain ⟨C_s, hCs, hsplit_est⟩ := lem_kummer_split_estimate hPI
  let C_res : ℝ := max (8 * (k.factorial : ℝ) + 8 * (k : ℝ) / δ + 1) (36 * C_s + 10)
  refine ⟨C_res, by dsimp only [C_res]; positivity, ?_⟩
  intro X Q E hX hQ hQlo hQhi hE R L₁ J hR hL₁ hJ hJQ hR_big w hwpos hsq hsupp hcard hdisj
  set W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
  set E_bad := W.filter (fun q =>
    ∃ ψ : AddChar (Additive (ZMod q)ˣ) ℂ, ψ ≠ 1 ∧
      (∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2) ≤ E)
  have hQpos : 0 < Q := by linarith only [hQ]
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hW_mem : ∀ q ∈ W, q.Prime ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q := fun q hq => by
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_filter.mp h1.1
    have hr := Finset.mem_range.mp h2.1
    exact ⟨h2.2, h1.2, (Nat.cast_le.mpr (by omega : q ≤ ⌊2 * Q⌋₊)).trans (Nat.floor_le (by linarith only [hQpos]))⟩
  have hW_not_supp : ∀ q ∈ W, ∀ i : Fin R, q ∉ ratSupp (w i) := fun q hq i hmem => by
    linarith only [(hW_mem q hq).2.2, (hsupp i q hmem).1]
  -- Split E_bad into large-order (J < orderOf ψ) and small-order (orderOf ψ ≤ J)
  set E_large := W.filter (fun q =>
    ∃ ψ : AddChar (Additive (ZMod q)ˣ) ℂ, ψ ≠ 1 ∧ J < orderOf ψ ∧
      (∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2) ≤ E)
  set E_small := W.filter (fun q =>
    ∃ ψ : AddChar (Additive (ZMod q)ˣ) ℂ, ψ ≠ 1 ∧ orderOf ψ ≤ J ∧
      (∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2) ≤ E)
  have hE_sub : E_bad ⊆ E_large ∪ E_small := fun q hq => by
    obtain ⟨hqW, ψ, hψ1, hen⟩ := Finset.mem_filter.mp hq
    by_cases hord : J < orderOf ψ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqW, ψ, hψ1, hord, hen⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqW, ψ, hψ1, not_lt.mp hord, hen⟩)
  -- Bound #E_large via collision moment (eq. (6.1))
  have hlarge_bd : (E_large.card : ℝ) ≤
      (8 / 7 : ℝ) / (J : ℝ) *
        (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ)) := by
    have hq_T : ∀ q ∈ E_large, (7 / 8 : ℝ) * (J : ℝ) ≤ momentT R k q w := by
      intro q hq
      obtain ⟨hqW, ψ, _, hord, hen⟩ := Finset.mem_filter.mp hq
      haveI : Fact q.Prime := ⟨(hW_mem q hqW).1⟩
      let F : AddChar (Additive (ZMod q)ˣ) ℂ → ℝ := fun χ =>
        ‖∑ i : Fin R, χ (ofMul (modLabelUnit q (w i)))‖ ^ (2 * k)
      have hinj : Set.InjOn (fun j : ℕ => ψ ^ j) ↑(Finset.range J) :=
        pow_injOn_Iio_orderOf.mono fun _ hj => lt_trans (Finset.mem_range.mp hj) hord
      have hterm_ge : ∀ j ∈ Finset.range J, ((7 / 8 : ℝ) * (R : ℝ) ^ (2 * k)) ≤ F (ψ ^ j) := by
        intro j hj
        have hj_le : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        have hch : (∑ i : Fin R, ‖1 - (ψ ^ j) (ofMul (modLabelUnit q (w i)))‖ ^ 2) ≤ (R : ℝ) / (8 * (k : ℝ)) := by
          calc _ ≤ (j : ℝ) ^ 2 * ∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2 :=
                AstraShunia.character_power_energy Finset.univ (fun i => modLabelUnit q (w i)) ψ j
            _ ≤ (J : ℝ) ^ 2 * E :=
                mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2) hen
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ ≤ (R : ℝ) / (8 * (k : ℝ)) := by
                rw [le_div_iff₀ (by positivity)]
                linarith only [hR_big]
        have hmean := AstraShunia.chord_energy_to_mean Finset.univ (fun i => modLabelUnit q (w i)) (ψ ^ j)
        rw [Finset.card_univ, Fintype.card_fin] at hmean
        have hbase : (R : ℝ) * (1 - 1 / (16 * (k : ℝ))) ≤ ‖∑ i : Fin R, (ψ ^ j) (ofMul (modLabelUnit q (w i)))‖ := by
          have : (R : ℝ) - ((R : ℝ) / (8 * (k : ℝ))) / 2 = (R : ℝ) * (1 - 1 / (16 * (k : ℝ))) := by ring
          linarith only [hmean, hch, this]
        have hbase_nn : 0 ≤ (R : ℝ) * (1 - 1 / (16 * (k : ℝ))) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h1 : 1 / (16 * (k : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hk1])
          exact mul_nonneg hRpos.le (by linarith only [h1])
        have hbern : (7 / 8 : ℝ) ≤ (1 - 1 / (16 * (k : ℝ))) ^ (2 * k) := by
          have hsub_ge : -(2 : ℝ) ≤ -(1 / (16 * (k : ℝ))) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have h1 : 1 / (16 * (k : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hk1])
            linarith only [h1]
          have h1 := one_add_mul_le_pow hsub_ge (2 * k)
          have h2 : 1 + ((2 * k : ℕ) : ℝ) * -(1 / (16 * (k : ℝ))) = 7 / 8 := by
            push_cast; field_simp [hkpos.ne']; ring
          have h3 : 1 + -(1 / (16 * (k : ℝ))) = 1 - 1 / (16 * (k : ℝ)) := by ring
          rw [h2, h3] at h1
          exact h1
        dsimp only [F]
        calc (7 / 8 : ℝ) * (R : ℝ) ^ (2 * k)
            ≤ (1 - 1 / (16 * (k : ℝ))) ^ (2 * k) * (R : ℝ) ^ (2 * k) :=
              mul_le_mul_of_nonneg_right hbern (by positivity)
          _ = ((R : ℝ) * (1 - 1 / (16 * (k : ℝ)))) ^ (2 * k) := by rw [mul_pow, mul_comm]
          _ ≤ ‖∑ i : Fin R, (ψ ^ j) (ofMul (modLabelUnit q (w i)))‖ ^ (2 * k) :=
              pow_le_pow_left₀ hbase_nn hbase (2 * k)
      have hsum_ge : (J : ℝ) * ((7 / 8 : ℝ) * (R : ℝ) ^ (2 * k)) ≤ ∑ χ : AddChar (Additive (ZMod q)ˣ) ℂ, F χ := by
        calc (J : ℝ) * ((7 / 8 : ℝ) * (R : ℝ) ^ (2 * k))
            = ∑ _j ∈ Finset.range J, ((7 / 8 : ℝ) * (R : ℝ) ^ (2 * k)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range J, F (ψ ^ j) := Finset.sum_le_sum hterm_ge
          _ = ∑ χ ∈ (Finset.range J).image (fun j => ψ ^ j), F χ := (Finset.sum_image hinj).symm
          _ ≤ ∑ χ : AddChar (Additive (ZMod q)ˣ) ℂ, F χ :=
              Finset.sum_le_univ_sum_of_nonneg fun χ => by dsimp [F]; positivity
      unfold momentT
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ ((R : ℝ) ^ (2 * k))⁻¹)
      have hne : (R : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hRpos.ne'
      have heq : ((R : ℝ) ^ (2 * k))⁻¹ * ((J : ℝ) * ((7 / 8 : ℝ) * (R : ℝ) ^ (2 * k))) = (7 / 8 : ℝ) * (J : ℝ) := by
        field_simp [hne]
      linarith only [hmul, heq]
    have hmarkov : (E_large.card : ℝ) * ((7 / 8 : ℝ) * (J : ℝ)) ≤ ∑ q ∈ W, momentT R k q w := by
      calc (E_large.card : ℝ) * ((7 / 8 : ℝ) * (J : ℝ))
          = ∑ _q ∈ E_large, ((7 / 8 : ℝ) * (J : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ E_large, momentT R k q w := Finset.sum_le_sum hq_T
        _ ≤ ∑ q ∈ W, momentT R k q w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              unfold momentT; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hcoll := lem_collision_moment hδ0 hX hQlo hQhi hR hk hL₁ w hwpos hsq hsupp hcard hdisj
    have hcomb := hmarkov.trans hcoll
    have hdiv_pos : (0 : ℝ) < (7 / 8 : ℝ) * (J : ℝ) := by positivity
    have hle := (le_div_iff₀ hdiv_pos).mpr hcomb
    have heq : (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ)) /
        ((7 / 8 : ℝ) * (J : ℝ)) =
        (8 / 7 : ℝ) / (J : ℝ) * (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ)) := by
      field_simp [hJpos.ne']
    linarith only [hle, heq]
  -- Bound #E_small via variance sum over primes d ≤ J (eq. (6.5))
  have hsmall_bd : (E_small.card : ℝ) ≤
      9 * (J : ℝ) * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) := by
    let P_J := (Finset.range (J + 1)).filter Nat.Prime
    -- Every q ∈ E_small has some d ∈ P_J with IsModCongOne d q and powerFrac R d q w ≥ 7/8
    have hsub_union : E_small ⊆ P_J.biUnion (fun d =>
        W.filter (fun q => IsModCongOne d q ∧ (7 / 8 : ℝ) ≤ powerFrac R d q w)) := by
      intro q hq
      obtain ⟨hqW, ψ, hψ1, hord_le, hen⟩ := Finset.mem_filter.mp hq
      have hq_pr := (hW_mem q hqW).1
      haveI : Fact q.Prime := ⟨hq_pr⟩
      have hord_pos : 0 < orderOf ψ := orderOf_pos ψ
      have hord_ne1 : orderOf ψ ≠ 1 := fun h1 => hψ1 (orderOf_eq_one_iff.mp h1)
      obtain ⟨d, hd_pr, hd_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
      have hd_le_J : d ≤ J := (Nat.le_of_dvd hord_pos hd_dvd).trans hord_le
      have hord_dvd_q1 : orderOf ψ ∣ q - 1 := by
        have h1 := orderOf_dvd_card (x := ψ)
        rwa [AddChar.card_eq, Fintype.card_additive, ZMod.card_units q] at h1
      have hd_dvd_q1 : d ∣ q - 1 := hd_dvd.trans hord_dvd_q1
      have hB : IsModCongOne d q := by
        obtain ⟨m, hm⟩ := hd_dvd_q1
        have hq1 : q = 1 + d * m := by have := hq_pr.one_lt; omega
        unfold IsModCongOne; rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_pr.one_lt]
      -- Count indices where ψ(f_q i) ≠ 1
      let non1 := (Finset.univ : Finset (Fin R)).filter (fun i => ψ (ofMul (modLabelUnit q (w i))) ≠ 1)
      have hnon1_card : (non1.card : ℝ) ≤ (R : ℝ) / 8 := by
        have h1 : (non1.card : ℝ) ≤ (orderOf ψ : ℝ) ^ 2 * ∑ i ∈ non1, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2 := by
          rw [Finset.mul_sum]
          calc (non1.card : ℝ) = ∑ _i ∈ non1, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ∑ i ∈ non1, (orderOf ψ : ℝ) ^ 2 * ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hne : ψ (ofMul (modLabelUnit q (w i))) ≠ 1 := (Finset.mem_filter.mp hi).2
                have hz : (ψ (ofMul (modLabelUnit q (w i)))) ^ orderOf ψ = 1 := by
                  rw [← AddChar.pow_apply, pow_orderOf_eq_one, AddChar.one_apply]
                have hlow := AstraShunia.root_chord_lower _ (ψ.norm_apply _) (orderOf ψ) hord_pos hz hne
                rw [← mul_pow]; exact one_le_pow₀ hlow
        have h2 : (orderOf ψ : ℝ) ^ 2 * ∑ i ∈ non1, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2 ≤
            (J : ℝ) ^ 2 * E :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hord_le) 2)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hen)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h3 : (J : ℝ) ^ 2 * E ≤ (R : ℝ) / 8 := by nlinarith only [hR_big, hk1, hE, sq_nonneg (J : ℝ)]
        exact h1.trans (h2.trans h3)
      -- Every i ∉ non1 gives IsDthPowerMod d q (w i)!
      have hA_ge : (7 / 8 : ℝ) ≤ powerFrac R d q w := by
        let yes := (Finset.univ : Finset (Fin R)).filter (fun i => ψ (ofMul (modLabelUnit q (w i))) = 1)
        have hyes_card : (7 / 8 : ℝ) * (R : ℝ) ≤ (yes.card : ℝ) := by
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R)))
            (p := fun i => ψ (ofMul (modLabelUnit q (w i))) = 1)
          have hcast : (yes.card : ℝ) + (non1.card : ℝ) = (R : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hsum
            simpa [yes, non1] using this
          linarith only [hcast, hnon1_card]
        have hsum_ge : (yes.card : ℝ) ≤ ∑ i : Fin R, if IsDthPowerMod d q (w i) then (1 : ℝ) else 0 := by
          calc (yes.card : ℝ) = ∑ _i ∈ yes, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ∑ i ∈ yes, if IsDthPowerMod d q (w i) then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hψ1_i : ψ (ofMul (modLabelUnit q (w i))) = 1 := (Finset.mem_filter.mp hi).2
                have hpow := AstraShunia.power_of_character_kernel ψ d hd_dvd (modLabelUnit q (w i)) hψ1_i
                have hI := isDthPowerMod_of_unit_pow hq_pr (hwpos i).1 (hW_not_supp q hqW i)
                  hd_dvd_q1 hd_pr.pos hd_pr.one_lt hpow
                rw [if_pos hI]
            _ ≤ ∑ i : Fin R, if IsDthPowerMod d q (w i) then (1 : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by split_ifs <;> norm_num
        unfold powerFrac
        calc (7 / 8 : ℝ) = (R : ℝ)⁻¹ * ((7 / 8 : ℝ) * (R : ℝ)) := by field_simp [hRpos.ne']
          _ ≤ (R : ℝ)⁻¹ * (∑ i : Fin R, if IsDthPowerMod d q (w i) then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_left (hyes_card.trans hsum_ge) (by positivity)
      exact Finset.mem_biUnion.mpr ⟨d,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd_pr⟩,
        Finset.mem_filter.mpr ⟨hqW, hB, hA_ge⟩⟩
    -- Bound each prime d ∈ P_J using small_order_variance_core + lem_kummer_split_estimate
    have hd_bd : ∀ d ∈ P_J,
        ((W.filter (fun q => IsModCongOne d q ∧ (7 / 8 : ℝ) ≤ powerFrac R d q w)).card : ℝ) ≤
        9 * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) := by
      intro d hd
      have hd_pr : d.Prime := (Finset.mem_filter.mp hd).2
      have hd_le_J : d ≤ J := by have := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; omega
      have hdQ : (d : ℝ) ≤ Q := (by exact_mod_cast hd_le_J : (d : ℝ) ≤ (J : ℝ)).trans hJQ.le
      have hvar := small_order_variance_core R hRpos d hd_pr.two_le Q
        (C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) (by positivity) W w
        (fun S hS => hsplit_est X Q hX hQ hQhi R L₁ hL₁ w hwpos hsq hsupp hcard hdisj d hd_pr hdQ S hS)
      set Fd := W.filter (fun q => IsModCongOne d q ∧ (7 / 8 : ℝ) ≤ powerFrac R d q w)
      have hFd_ge : (Fd.card : ℝ) * (1 / 9 : ℝ) ≤
          ∑ q ∈ W, Real.log q * (powerFrac R d q w - (if IsModCongOne d q then (1 : ℝ) else 0) / (d : ℝ)) ^ 2 := by
        calc (Fd.card : ℝ) * (1 / 9 : ℝ)
            = ∑ _q ∈ Fd, (1 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ q ∈ Fd, Real.log q * (powerFrac R d q w - (if IsModCongOne d q then (1 : ℝ) else 0) / (d : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun q hq => ?_
              obtain ⟨hqW, hB, hA⟩ := Finset.mem_filter.mp hq
              rw [if_pos hB]
              have hlogq : (1 : ℝ) ≤ Real.log (q : ℝ) := by
                have hq100 : (100 : ℝ) ≤ (q : ℝ) := by linarith only [hQ, (hW_mem q hqW).2.1]
                have hexp_le : Real.exp 1 ≤ (q : ℝ) :=
                  Real.exp_one_lt_d9.le.trans (by linarith only [hq100] : (2.7182818286 : ℝ) ≤ (q : ℝ))
                have := Real.log_le_log (Real.exp_pos 1) hexp_le
                rwa [Real.log_exp] at this
              have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pr.two_le
              have hinv : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2R
              have hdiff : (3 / 8 : ℝ) ≤ powerFrac R d q w - 1 / (d : ℝ) := by linarith only [hA, hinv]
              have hsq9 : (1 / 9 : ℝ) ≤ (powerFrac R d q w - 1 / (d : ℝ)) ^ 2 := by nlinarith only [hdiff]
              nlinarith only [hlogq, hsq9]
          _ ≤ ∑ q ∈ W, Real.log q * (powerFrac R d q w - (if IsModCongOne d q then (1 : ℝ) else 0) / (d : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
                mul_nonneg (Real.log_nonneg (by linarith only [hQ, (hW_mem q hq).2.1])) (sq_nonneg _)
      have hcoef : (Q / ((d : ℝ) - 1)) * ((1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) / (R : ℝ)) ≤ Q / (R : ℝ) := by
        have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pr.two_le
        have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith only [hd2R]
        have h1 : (1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) ≤ 1 := by
          have : 1 / (d : ℝ) ≤ 1 := (one_div_le_one_div_of_le (by norm_num) hd2R).trans (by norm_num)
          have : 0 ≤ 1 / (d : ℝ) ^ 2 := by positivity
          linarith
        have h2 : Q / ((d : ℝ) - 1) ≤ Q := div_le_self hQpos.le hd1
        have h3 : (1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) / (R : ℝ) ≤ 1 / (R : ℝ) :=
          div_le_div_of_nonneg_right h1 hRpos.le
        have hnn : 0 ≤ (1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) / (R : ℝ) := by
          have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2R]
          have : 1 / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le (by positivity) this
          exact div_nonneg (by linarith) hRpos.le
        calc (Q / ((d : ℝ) - 1)) * ((1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) / (R : ℝ))
            ≤ Q * (1 / (R : ℝ)) := mul_le_mul h2 h3 hnn hQpos.le
          _ = Q / (R : ℝ) := by ring
      linarith only [hFd_ge, hvar, hcoef]
    have hPJ_le : (P_J.card : ℝ) ≤ (J : ℝ) := by
      have hsub : P_J ⊆ Finset.Icc 1 J := fun d hd => by
        have h1 := Finset.mem_filter.mp hd
        have h2 := Finset.mem_range.mp h1.1
        exact Finset.mem_Icc.mpr ⟨h1.2.one_lt.le, by omega⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc (E_small.card : ℝ)
        ≤ ((P_J.biUnion (fun d => W.filter (fun q => IsModCongOne d q ∧ (7 / 8 : ℝ) ≤ powerFrac R d q w))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_union
      _ ≤ ∑ d ∈ P_J, ((W.filter (fun q => IsModCongOne d q ∧ (7 / 8 : ℝ) ≤ powerFrac R d q w)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ P_J, (9 * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2)) :=
          Finset.sum_le_sum hd_bd
      _ = (P_J.card : ℝ) * (9 * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) * (9 * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2)) :=
          mul_le_mul_of_nonneg_right hPJ_le (by positivity)
      _ = 9 * (J : ℝ) * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) := by ring
  -- Combine E_large + E_small and prove deletion-robust coverage outside E_bad!
  refine ⟨?_, ?_⟩
  · have hcard_union : (E_bad.card : ℝ) ≤ (E_large.card : ℝ) + (E_small.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hE_sub).trans (Finset.card_union_le E_large E_small)
    have hL_le : (8 / 7 : ℝ) / (J : ℝ) *
          (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ)) ≤
        C_res * ((Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) / (J : ℝ)) := by
      have hC1 : 8 * (k.factorial : ℝ) + 8 * (k : ℝ) / δ + 1 ≤ C_res := le_max_left _ _
      have hkf_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
      have hkd_nn : (0 : ℝ) ≤ (k : ℝ) / δ := by positivity
      have h1 : (8 / 7 : ℝ) * (4 * (k.factorial : ℝ)) ≤ C_res := by
        have h8d : 8 * (k : ℝ) / δ = 8 * ((k : ℝ) / δ) := by ring
        linarith only [hC1, hkf_nn, hkd_nn, h8d]
      have h2 : (8 / 7 : ℝ) * (4 * (k : ℝ) / δ) ≤ C_res := by
        have h8d : 8 * (k : ℝ) / δ = 8 * ((k : ℝ) / δ) := by ring
        have h4d : 4 * (k : ℝ) / δ = 4 * ((k : ℝ) / δ) := by ring
        linarith only [hC1, hkf_nn, hkd_nn, h8d, h4d]
      have h3 : (8 / 7 : ℝ) * (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ)) ≤
          C_res * (Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ Q ^ 2 / (R : ℝ) ^ k)
        have hb := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Q * (L₁ : ℝ))
        have hlhs : (8 / 7 : ℝ) * (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ)) =
            (8 / 7 : ℝ) * (4 * (k.factorial : ℝ)) * (Q ^ 2 / (R : ℝ) ^ k) +
            (8 / 7 : ℝ) * (4 * (k : ℝ) / δ) * (Q * (L₁ : ℝ)) := by ring
        have hrhs : C_res * (Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) =
            C_res * (Q ^ 2 / (R : ℝ) ^ k) + C_res * (Q * (L₁ : ℝ)) := by ring
        linarith only [ha, hb, hlhs, hrhs]
      have h4 := div_le_div_of_nonneg_right h3 hJpos.le
      calc (8 / 7 : ℝ) / (J : ℝ) *
              (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ))
          = ((8 / 7 : ℝ) * (4 * (k.factorial : ℝ) * Q ^ 2 / (R : ℝ) ^ k + (4 * (k : ℝ) / δ) * Q * (L₁ : ℝ))) / (J : ℝ) := by
            ring
        _ ≤ (C_res * (Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ))) / (J : ℝ) := h4
        _ = C_res * ((Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) / (J : ℝ)) := by ring
    have hS_le : 9 * (J : ℝ) * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) ≤
        C_res * ((J : ℝ) * (Q / (R : ℝ) + Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2)) := by
      have hC2 : 36 * C_s + 10 ≤ C_res := le_max_right _ _
      have ha : 9 * (Q / (R : ℝ)) ≤ C_res * (Q / (R : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC2, hCs]) (by positivity)
      have hb : 36 * C_s * (Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) ≤
          C_res * (Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC2]) (by positivity)
      have hsum : 9 * (Q / (R : ℝ) + 4 * C_s * Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) ≤
          C_res * (Q / (R : ℝ) + Real.sqrt Q * (L₁ : ℝ) * (Real.log X) ^ 2) := by
        linarith only [ha, hb]
      have hmul := mul_le_mul_of_nonneg_left hsum hJpos.le
      linarith only [hmul]
    linarith only [hcard_union, hlarge_bd, hsmall_bd, hL_le, hS_le]
  · intro q hq m hm t ht g
    obtain ⟨hqW, hq_not_bad⟩ := Finset.mem_sdiff.mp hq
    have hq_pr := (hW_mem q hqW).1
    haveI : Fact q.Prime := ⟨hq_pr⟩
    have hnot_ex : ∀ ψ : AddChar (Additive (ZMod q)ˣ) ℂ, ψ ≠ 1 →
        E < ∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2 := by
      intro ψ hψ1
      by_contra hle; push Not at hle
      exact hq_not_bad (Finset.mem_filter.mpr ⟨hqW, ψ, hψ1, hle⟩)
    refine AstraShunia.robust_subset_products Finset.univ (fun i => modLabelUnit q (w i)) m ?_ t
      (Finset.subset_univ t) (by simpa using ht) g
    intro ψ hψ1
    have hcard_le : (Fintype.card (ZMod q)ˣ : ℝ) ≤ 2 * Q := by
      rw [ZMod.card_units q]
      exact (Nat.cast_le.mpr (Nat.sub_le q 1)).trans (hW_mem q hqW).2.2
    have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod q)ˣ : ℝ) := by
      rw [ZMod.card_units q]; exact_mod_cast (by have := hq_pr.one_lt; omega : 0 < q - 1)
    have hlog_le : Real.log (Fintype.card (ZMod q)ˣ : ℝ) ≤ Real.log (2 * Q) :=
      Real.log_le_log hcard_pos hcard_le
    linarith only [hlog_le, hm, hnot_ex ψ hψ1]

/-- **Corollary 6.2 (`cor_short_exceptions`)**:
With `R = ⌈x^(16 γ)⌉₊`, `L₁ = ⌈x^(3 γ)⌉₊`, `J = ⌈x^(7 γ)⌉₊`, for `H₀ ≥ 40`, `0 < γ < 1/1000`,
sufficiently large `x`, any `Q ∈ [x^(H₀ γ), x^(1 - γ)]`, and `R` positive squarefree rationals
`w : Fin R → ℚ` with pairwise disjoint supports of size `≤ L₁` in `(x / 2, x]`, there is an
exceptional set `E_bad` of primes in `(Q, 2 Q]` of size `≤ C_short * Q * x^(-4 γ)` such that
for every `q ∈ (Q, 2 Q] \ E_bad`, subset products of `{w_i}` cover `(ZMod q)ˣ` after deleting
any `≤ ⌊x^(γ/2)⌋₊` entries. -/
theorem cor_short_exceptions
    (hPI : HasPrimeIdealBound)
    {γ H₀ : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hH₀ : 40 ≤ H₀) :
    ∃ C_short x₀ : ℝ, 0 < C_short ∧ 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let R := ⌈x ^ (16 * γ)⌉₊
        let L₁ := ⌈x ^ (3 * γ)⌉₊
        ∀ Q : ℝ, x ^ (H₀ * γ) ≤ Q → Q ≤ x ^ (1 - γ) →
          ∀ w : Fin R → ℚ,
            (∀ i, 0 < w i ∧ w i ≠ 1) →
            (∀ i, Squarefree (w i).num.natAbs ∧ Squarefree (w i).den) →
            (∀ i, ∀ ℓ ∈ ratSupp (w i), x / 2 < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ x) →
            (∀ i, (ratSupp (w i)).card ≤ L₁) →
            (∀ i j, i ≠ j → Disjoint (ratSupp (w i)) (ratSupp (w j))) →
            let W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
            ∃ E_bad ⊆ W,
              (E_bad.card : ℝ) ≤ C_short * Q * x ^ (-(4 * γ)) ∧
              ∀ q ∈ W \ E_bad, ∀ t : Finset (Fin R), R ≤ t.card + ⌊x ^ (γ / 2)⌋₊ →
                ∀ g : (ZMod q)ˣ, ∃ u ⊆ t, ∏ i ∈ u, modLabelUnit q (w i) = g := by
  set k : ℕ := ⌈1 / γ⌉₊
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by positivity)
  have hδ0 : 0 < 40 * γ := by positivity
  obtain ⟨C_res, hCres, hprop⟩ := prop_residue_exceptions hPI hδ0 hk1
  -- Threshold x₀ so all asymptotic inequalities hold cleanly
  let K_thr : ℝ := max (32 * (k : ℝ) + 1000) ((2 / γ) ^ 2 + 100)
  let x₀ : ℝ := max 100 (K_thr ^ (2 / γ))
  refine ⟨10 * C_res, x₀, by positivity, le_max_left _ _, ?_⟩
  intro x hx
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hK_le : K_thr ≤ x ^ (γ / 2) := by
    have h1 : K_thr ^ (2 / γ) ≤ x := (le_max_right _ _).trans hx
    have hKp : 0 < K_thr := by dsimp only [K_thr]; positivity
    calc K_thr = (K_thr ^ (2 / γ)) ^ (γ / 2) := by
          rw [← Real.rpow_mul hKp.le, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ0.ne'], Real.rpow_one]
      _ ≤ x ^ (γ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hxγ2_ge100 : (100 : ℝ) ≤ x ^ (γ / 2) := by
    have : (100 : ℝ) ≤ K_thr :=
      le_trans (by have := sq_nonneg (2 / γ); linarith only [this]) (le_max_right _ _)
    linarith only [this, hK_le]
  have hxγ_ge100 : (100 : ℝ) ≤ x ^ γ := by
    have h1 : x ^ (γ / 2) ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
    linarith only [hxγ2_ge100, h1]
  dsimp only
  set R := ⌈x ^ (16 * γ)⌉₊
  set L₁ := ⌈x ^ (3 * γ)⌉₊
  set J := ⌈x ^ (7 * γ)⌉₊
  intro Q hQlo hQhi w hwpos hsq hsupp hcard hdisj
  have hQ_ge100 : 100 ≤ Q := by
    have h1 : x ^ γ ≤ x ^ (H₀ * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hγ0, hH₀])
    linarith only [hxγ_ge100, h1, hQlo]
  have hQ_delta : x ^ (40 * γ) ≤ Q :=
    (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hγ0, hH₀])).trans hQlo
  have h2Q_lt_half : 2 * Q < x / 2 := by
    have h4_le : (4 : ℝ) < x ^ γ := by linarith only [hxγ_ge100]
    have h1 : 4 * Q < x ^ γ * x ^ (1 - γ) :=
      (mul_le_mul_of_nonneg_left hQhi (by norm_num)).trans_lt
        (mul_lt_mul_of_pos_right h4_le (Real.rpow_pos_of_pos hxpos _))
    rw [← Real.rpow_add hxpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one] at h1
    linarith only [h1]
  have h2Qx : 2 * Q ≤ x := by linarith only [h2Q_lt_half, hx100]
  have hR_pos : 0 < R := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hxpos _)
  have hL₁_pos : 1 ≤ L₁ := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hxpos _)
  have hJ_ge2 : 2 ≤ J := by
    have h1 : (1 : ℝ) < x ^ (7 * γ) := by
      have : x ^ γ ≤ x ^ (7 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
      linarith only [hxγ_ge100, this]
    exact Nat.le_ceil _ |> fun h => by
      have h2 : (1 : ℝ) < (J : ℝ) := lt_of_lt_of_le h1 h
      have : 1 < J := by exact_mod_cast h2
      omega
  have hR_lo : x ^ (16 * γ) ≤ (R : ℝ) := Nat.le_ceil _
  have hL₁_hi : (L₁ : ℝ) ≤ 2 * x ^ (3 * γ) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le (3 * γ))
    have h2 : (1 : ℝ) ≤ x ^ (3 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [h1, h2]
  have hJ_lo : x ^ (7 * γ) ≤ (J : ℝ) := Nat.le_ceil _
  have hJ_hi : (J : ℝ) ≤ 2 * x ^ (7 * γ) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le (7 * γ))
    have h2 : (1 : ℝ) ≤ x ^ (7 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [h1, h2]
  have hJQ : (J : ℝ) < Q := by
    have h1 : 2 * x ^ (7 * γ) < x ^ γ * x ^ (7 * γ) :=
      mul_lt_mul_of_pos_right (by linarith only [hxγ_ge100]) (Real.rpow_pos_of_pos hxpos _)
    have h2 : x ^ γ * x ^ (7 * γ) = x ^ (8 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have h3 : x ^ (8 * γ) ≤ x ^ (H₀ * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hγ0, hH₀])
    linarith only [hJ_hi, h1, h2, h3, hQlo]
  have hR_big : 8 * (k : ℝ) * (J : ℝ) ^ 2 * x ^ γ ≤ (R : ℝ) := by
    have h32k : 32 * (k : ℝ) ≤ x ^ γ := by
      have h1 : 32 * (k : ℝ) ≤ K_thr := le_trans (by linarith) (le_max_left _ _)
      have h2 : x ^ (γ / 2) ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
      linarith only [h1, hK_le, h2]
    calc 8 * (k : ℝ) * (J : ℝ) ^ 2 * x ^ γ
        ≤ 8 * (k : ℝ) * (2 * x ^ (7 * γ)) ^ 2 * x ^ γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_hi 2) (by positivity)) (by positivity)
      _ = (32 * (k : ℝ)) * (x ^ (7 * γ) * x ^ (7 * γ) * x ^ γ) := by ring
      _ ≤ x ^ γ * (x ^ (7 * γ) * x ^ (7 * γ) * x ^ γ) := mul_le_mul_of_nonneg_right h32k (by positivity)
      _ = x ^ (16 * γ) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ (R : ℝ) := hR_lo
  obtain ⟨hE_bd, hcov⟩ := hprop x Q (x ^ γ) hx100 hQ_ge100 hQ_delta h2Qx
    (Real.rpow_pos_of_pos hxpos γ) R L₁ J hR_pos hL₁_pos hJ_ge2 hJQ hR_big w
    hwpos hsq (fun i ℓ hℓ => ⟨lt_trans h2Q_lt_half (hsupp i ℓ hℓ).1, (hsupp i ℓ hℓ).2⟩) hcard hdisj
  set W := ((Finset.range (⌊2 * Q⌋₊ + 1)).filter Nat.Prime).filter (fun (q : ℕ) => Q < (q : ℝ))
  set E_bad := W.filter (fun q =>
    ∃ ψ : AddChar (Additive (ZMod q)ˣ) ℂ, ψ ≠ 1 ∧
      (∑ i : Fin R, ‖1 - ψ (ofMul (modLabelUnit q (w i)))‖ ^ 2) ≤ x ^ γ)
  refine ⟨E_bad, Finset.filter_subset _ _, ?_, ?_⟩
  · -- Bound each of the four terms in Proposition 6.1 by ≤ 2 * Q * x^(-4 γ)
    have hQ_pos : 0 < Q := by linarith only [hQ_ge100]
    have hterm1 : (Q ^ 2 / (R : ℝ) ^ k) / (J : ℝ) ≤ Q * x ^ (-(4 * γ)) := by
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) * γ := by
        have h1 : 1 / γ ≤ (k : ℝ) := Nat.le_ceil _
        have h2 := mul_le_mul_of_nonneg_right h1 hγ0.le
        rwa [one_div_mul_cancel hγ0.ne'] at h2
      have hRk_ge : x ^ (16 : ℝ) ≤ (R : ℝ) ^ k := by
        calc x ^ (16 : ℝ) ≤ x ^ (16 * γ * (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hk_ge])
          _ = (x ^ (16 * γ)) ^ (k : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
          _ ≤ (R : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hR_lo k
      have hQ_le_x : Q ≤ x := hQhi.trans
        ((Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : 1 - γ ≤ 1)).trans (by rw [Real.rpow_one]))
      have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
      calc (Q ^ 2 / (R : ℝ) ^ k) / (J : ℝ)
          ≤ Q ^ 2 / (R : ℝ) ^ k := div_le_self (by positivity) hJ_ge1
        _ ≤ Q * x / x ^ (16 : ℝ) := by
            have hnum : Q ^ 2 ≤ Q * x := by nlinarith only [hQ_le_x, hQ_pos]
            exact div_le_div₀ (by positivity) hnum (by positivity) hRk_ge
        _ = Q * x ^ (-(15 : ℝ)) := by
            rw [mul_div_assoc, Real.rpow_neg hxpos.le, div_eq_mul_inv]
            congr 1
            have : x * (x ^ (16 : ℝ))⁻¹ = x ^ (1 - 16 : ℝ) := by
              rw [Real.rpow_sub hxpos, Real.rpow_one, div_eq_mul_inv]
            rw [this, show (1 - 16 : ℝ) = -(15 : ℝ) by norm_num, Real.rpow_neg hxpos.le]
        _ ≤ Q * x ^ (-(4 * γ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_small])) hQ_pos.le
    have hterm2 : (Q * (L₁ : ℝ)) / (J : ℝ) ≤ 2 * Q * x ^ (-(4 * γ)) := by
      calc (Q * (L₁ : ℝ)) / (J : ℝ)
          ≤ (Q * (2 * x ^ (3 * γ))) / x ^ (7 * γ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL₁_hi hQ_pos.le)
              (Real.rpow_pos_of_pos hxpos _) hJ_lo
        _ = 2 * Q * x ^ (-(4 * γ)) := by
            rw [mul_div_assoc, show (2 * x ^ (3 * γ)) / x ^ (7 * γ) = 2 * (x ^ (3 * γ) / x ^ (7 * γ)) by ring,
              ← Real.rpow_sub hxpos]
            have : 3 * γ - 7 * γ = -(4 * γ) := by ring
            rw [this]; ring
    have hterm3 : (J : ℝ) * (Q / (R : ℝ)) ≤ 2 * Q * x ^ (-(4 * γ)) := by
      calc (J : ℝ) * (Q / (R : ℝ))
          ≤ (2 * x ^ (7 * γ)) * (Q / x ^ (16 * γ)) :=
            mul_le_mul hJ_hi (div_le_div_of_nonneg_left hQ_pos.le (Real.rpow_pos_of_pos hxpos _) hR_lo)
              (by positivity) (by positivity)
        _ = 2 * Q * x ^ (-(9 * γ)) := by
            rw [show (2 * x ^ (7 * γ)) * (Q / x ^ (16 * γ)) = 2 * Q * (x ^ (7 * γ) / x ^ (16 * γ)) by ring,
              ← Real.rpow_sub hxpos]
            congr 2; ring
        _ ≤ 2 * Q * x ^ (-(4 * γ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])) (by positivity)
    have hterm4 : (J : ℝ) * (Real.sqrt Q * (L₁ : ℝ) * (Real.log x) ^ 2) ≤ 4 * Q * x ^ (-(4 * γ)) := by
      -- First bound (log x)^2 ≤ x^γ (since log x ≤ (2/γ) x^(γ/2) ≤ x^(γ/2) * x^(γ/2)?)
      -- Wait: log x ≤ (2/γ) * x^(γ/2), and (2/γ)^2 ≤ K_thr ≤ x^(γ/2), so (log x)^2 ≤ x^(3γ/2)!
      -- Wait: J * L₁ / √Q ≤ 4 * x^(10 γ - 20 γ) = 4 * x^(-10 γ), and x^(-10 γ) * x^(3 γ / 2) ≤ x^(-4 γ)!
      have hlogx_bd : Real.log x ≤ (2 / γ) * x ^ (γ / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (γ / 2))
        rw [Real.log_rpow hxpos] at h
        calc Real.log x = (2 / γ) * ((γ / 2) * Real.log x) := by field_simp [hγ0.ne']
          _ ≤ (2 / γ) * x ^ (γ / 2) := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
      have hlogx_sq : (Real.log x) ^ 2 ≤ x ^ (3 * γ / 2) := by
        have h2γ : (2 / γ) ^ 2 ≤ x ^ (γ / 2) := by
          have : (2 / γ) ^ 2 ≤ K_thr := le_trans (by linarith) (le_max_right _ _)
          linarith only [this, hK_le]
        calc (Real.log x) ^ 2 ≤ ((2 / γ) * x ^ (γ / 2)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg hx_ge1) hlogx_bd 2
          _ = (2 / γ) ^ 2 * (x ^ (γ / 2) * x ^ (γ / 2)) := by ring
          _ ≤ x ^ (γ / 2) * (x ^ (γ / 2) * x ^ (γ / 2)) := mul_le_mul_of_nonneg_right h2γ (by positivity)
          _ = x ^ (3 * γ / 2) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      have hinv_sqrtQ : Real.sqrt Q ≤ Q * x ^ (-(20 * γ)) := by
        have h1 : x ^ (20 * γ) ≤ Real.sqrt Q := by
          rw [Real.sqrt_eq_rpow]
          calc x ^ (20 * γ) = (x ^ (40 * γ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_mul hxpos.le]; congr 1; ring
            _ ≤ Q ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hQ_delta (by norm_num)
        have h2 : Real.sqrt Q * x ^ (20 * γ) ≤ Q := by
          calc Real.sqrt Q * x ^ (20 * γ) ≤ Real.sqrt Q * Real.sqrt Q :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Q)
            _ = Q := Real.mul_self_sqrt hQ_pos.le
        rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)]
        exact h2
      calc (J : ℝ) * (Real.sqrt Q * (L₁ : ℝ) * (Real.log x) ^ 2)
          ≤ (2 * x ^ (7 * γ)) * ((Q * x ^ (-(20 * γ))) * (2 * x ^ (3 * γ)) * x ^ (3 * γ / 2)) :=
            mul_le_mul hJ_hi
              (mul_le_mul (mul_le_mul hinv_sqrtQ hL₁_hi (by positivity) (by positivity))
                hlogx_sq (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 4 * Q * (x ^ (7 * γ) * x ^ (-(20 * γ)) * x ^ (3 * γ) * x ^ (3 * γ / 2)) := by ring
        _ = 4 * Q * x ^ (-(17 * γ / 2)) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ 4 * Q * x ^ (-(4 * γ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])) (by positivity)
    have hsum4 : ((Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) / (J : ℝ) +
          (J : ℝ) * (Q / (R : ℝ) + Real.sqrt Q * (L₁ : ℝ) * (Real.log x) ^ 2)) ≤
        9 * Q * x ^ (-(4 * γ)) := by
      have hsplit : (Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) / (J : ℝ) +
            (J : ℝ) * (Q / (R : ℝ) + Real.sqrt Q * (L₁ : ℝ) * (Real.log x) ^ 2) =
          (Q ^ 2 / (R : ℝ) ^ k) / (J : ℝ) + (Q * (L₁ : ℝ)) / (J : ℝ) +
          (J : ℝ) * (Q / (R : ℝ)) + (J : ℝ) * (Real.sqrt Q * (L₁ : ℝ) * (Real.log x) ^ 2) := by ring
      rw [hsplit]
      linarith only [hterm1, hterm2, hterm3, hterm4]
    have hmul := mul_le_mul_of_nonneg_left hsum4 hCres.le
    calc (E_bad.card : ℝ)
        ≤ C_res * ((Q ^ 2 / (R : ℝ) ^ k + Q * (L₁ : ℝ)) / (J : ℝ) +
            (J : ℝ) * (Q / (R : ℝ) + Real.sqrt Q * (L₁ : ℝ) * (Real.log x) ^ 2)) := hE_bd
      _ ≤ C_res * (9 * Q * x ^ (-(4 * γ))) := hmul
      _ ≤ 10 * C_res * Q * x ^ (-(4 * γ)) := by
          have : 0 ≤ C_res * Q * x ^ (-(4 * γ)) := by positivity
          linarith only [this]
  · -- Check 8 log (2 Q) + 4 ⌊x^(γ/2)⌋₊ < x^γ
    intro q hq t ht g
    refine hcov q hq ⌊x ^ (γ / 2)⌋₊ ?_ t ht g
    have hlog2Q : Real.log (2 * Q) ≤ Real.log x := Real.log_le_log (by linarith only [hQ_ge100]) h2Qx
    have hlogx_bd : Real.log x ≤ (2 / γ) * x ^ (γ / 2) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (γ / 2))
      rw [Real.log_rpow hxpos] at h
      calc Real.log x = (2 / γ) * ((γ / 2) * Real.log x) := by field_simp [hγ0.ne']
        _ ≤ (2 / γ) * x ^ (γ / 2) := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    have h8log : 8 * Real.log (2 * Q) ≤ (1 / 2 : ℝ) * x ^ γ := by
      have h16γ : 16 * (2 / γ) ≤ x ^ (γ / 2) := by
        have h2000 : (2000 : ℝ) < 2 / γ := by rw [lt_div_iff₀ hγ0]; linarith only [hγ_small]
        have h16 : 16 * (2 / γ) ≤ (2 / γ) ^ 2 := by nlinarith only [h2000]
        have hK : (2 / γ) ^ 2 ≤ K_thr := le_trans (by linarith) (le_max_right _ _)
        linarith only [h16, hK, hK_le]
      calc 8 * Real.log (2 * Q) ≤ 8 * ((2 / γ) * x ^ (γ / 2)) := by linarith only [hlog2Q, hlogx_bd]
        _ = (1 / 2 : ℝ) * ((16 * (2 / γ)) * x ^ (γ / 2)) := by ring
        _ ≤ (1 / 2 : ℝ) * (x ^ (γ / 2) * x ^ (γ / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16γ (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * x ^ γ := by rw [← Real.rpow_add hxpos]; congr 2; ring
    have h4fl : 4 * (⌊x ^ (γ / 2)⌋₊ : ℝ) < (1 / 2 : ℝ) * x ^ γ := by
      have hfl : (⌊x ^ (γ / 2)⌋₊ : ℝ) ≤ x ^ (γ / 2) := Nat.floor_le (by positivity)
      have h8 : (8 : ℝ) < x ^ (γ / 2) := by linarith only [hxγ2_ge100]
      have hmul : 8 * x ^ (γ / 2) < x ^ (γ / 2) * x ^ (γ / 2) :=
        mul_lt_mul_of_pos_right h8 (Real.rpow_pos_of_pos hxpos _)
      rw [← Real.rpow_add hxpos, show γ / 2 + γ / 2 = γ by ring] at hmul
      linarith only [hfl, hmul]
    linarith only [h8log, h4fl]

end

end Williams.NewPrime
