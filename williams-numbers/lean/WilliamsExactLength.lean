/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import Mathlib
import WilliamsAnalyticInputs
import WilliamsSmooth
import WilliamsSieveBound
import WilliamsWindows
import WilliamsProductGroup
import WilliamsAssemblyBridge
import WilliamsCommon
import WilliamsLifts
import WilliamsReciprocal
import WilliamsCubics

/-!
# Section 8: Choosing the additional primes at fixed length (Proposition 2.2 & main exports)

This module formalizes Section 8 of *Infinitely many Williams numbers* and wires
Proposition 2.2 (`prop_local_main`) into all fixed-length algebraic deductions of Tier A:

* **Part 0 (Smooth window & `LocalPrescription` bridge)**:
  `canonicalSmoothWindow : SmoothWindow`, `localPrescription_to_sieve_data`,
  `localPrescription_window_i`, and `localPrescription_window_ii` (reused in Section 9).
* **Part 1 (Section 8.1 — pre-modulus character group)**:
  `CharEquivMod` equivalence-relation lemmas, `preModulus_group` constructing `D₀`,
  the small character subgroup `J ≤ DirichletCharacter ℂ D₀`, anchor prime `p_* ∈ P_rem`,
  target `Y_mod`, and coset transfer `coset_of_preModulus` to any permissible modulus `M`.
* **Part 2 (Section 8.2 — Lemma 8.1)**:
  `lem_extras`, constructing two distinct primes `r₁, r₂ ∈ (R₀/2, R₀]` in classes
  `a₁, a₂ mod B` avoiding forbidden residues up to `z₀`, matching `χ(r₁ r₂) = χ(y_*)`
  on `J`, and avoiding opposite-sign primes above `z₀`.
* **Part 3 (Section 8.3 — Proposition 2.2)**:
  `choose_auxiliary_prime`, `prop_local_main` proving the `≥ k^(3k)` fixed-length count
  in `InW ν` with `n ≤ k^(C k)` (`C = 10^99`) and prescribed `d ∣ n`, `n/d ≡ U [MOD H]`.
* **Part 4 (End-to-end Tier A + Tier B theorem exports conditional on `AnalyticInputs`)**:
  Theorems 2.3, 1.1, 2.5, 1.6, 1.4, Corollaries 1.2, 1.3, 2.6, 10.2, 11.2, and
  Proposition 11.4.
-/

namespace Williams.ExactLength

open Finset BigOperators AstraShunia Williams.Algebra Williams.Progressions
open Williams.Analytic Williams.Smooth Williams.SieveBound Williams.Windows
open Williams.ProductGroup Williams.Assembly Williams.Reciprocal Williams.Cubics
open Classical

noncomputable section

/-! ### Part 0: Canonical smooth window and `LocalPrescription` ↔ sieve bridge -/

/-- A concrete smooth bump function `W` supported in `(1/2, 1)` with `0 ≤ W ≤ 1` and
`∫_{1/2}^1 W > 0`, constructed from Mathlib's `ContDiffBump (3 / 4 : ℝ)`. -/
def canonicalSmoothWindow : SmoothWindow := by
  let f : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩
  refine
    { W := f
      smooth := f.contDiff
      supp := ?_
      nonneg := f.nonneg'
      le_one := fun _ => f.le_one
      integral_pos := ?_ }
  · rw [f.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  · have hcont : Continuous f := f.continuous
    have hint1 : IntervalIntegrable f MeasureTheory.volume (1 / 2) (5 / 8) :=
      hcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable f MeasureTheory.volume (5 / 8) (7 / 8) :=
      hcont.intervalIntegrable _ _
    have hint3 : IntervalIntegrable f MeasureTheory.volume (7 / 8) 1 :=
      hcont.intervalIntegrable _ _
    have hint12 : IntervalIntegrable f MeasureTheory.volume (1 / 2) (7 / 8) :=
      hcont.intervalIntegrable _ _
    have hsplit : (∫ t in (1 / 2 : ℝ)..1, f t) =
        (∫ t in (1 / 2 : ℝ)..(5 / 8 : ℝ), f t) +
        (∫ t in (5 / 8 : ℝ)..(7 / 8 : ℝ), f t) +
        (∫ t in (7 / 8 : ℝ)..1, f t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have h1_nn : 0 ≤ ∫ t in (1 / 2 : ℝ)..(5 / 8 : ℝ), f t :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => f.nonneg' t)
    have h3_nn : 0 ≤ ∫ t in (7 / 8 : ℝ)..1, f t :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => f.nonneg' t)
    have h2_eq : (∫ t in (5 / 8 : ℝ)..(7 / 8 : ℝ), f t) = 1 / 4 := by
      have hcongr : ∀ t ∈ Set.uIcc (5 / 8 : ℝ) (7 / 8 : ℝ), f t = (1 : ℝ) := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (5 / 8 : ℝ) ≤ 7 / 8)] at ht
        apply f.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      rw [intervalIntegral.integral_congr hcongr]
      norm_num
    linarith only [hsplit, h1_nn, h2_eq, h3_nn]

/-- Extract the exact sieve parameters `(g, D, dLoc, rLoc, exclLoc)` from a
`LocalPrescription ν k` and prove that `a ↦ lp.g * a + 1` gives an exact bijection between
the allowed residue set `A ⊆ range D` and `lp.Ω`. -/
theorem localPrescription_to_sieve_data {ν k : ℕ} (lp : LocalPrescription ν k) :
    let D := lp.B / lp.g
    0 < lp.g ∧ 0 < D ∧ lp.g * D = lp.B ∧ 30 ∣ D ∧
    lp.g.primeFactors ⊆ D.primeFactors ∧
    ∃ (dLoc rLoc : ℕ → ℕ) (exclLoc : ℕ → Finset ℕ),
      (∀ ℓ ∈ D.primeFactors,
        let q := ℓ ^ (D.factorization ℓ)
        dLoc ℓ ∣ q ∧ 0 < dLoc ℓ ∧ Nat.Coprime (rLoc ℓ) (dLoc ℓ) ∧ (exclLoc ℓ).card ≤ 2 ∧
        ∀ e ∈ exclLoc ℓ, e < q ∧ Nat.Coprime e q ∧ e ≡ rLoc ℓ [MOD dLoc ℓ]) ∧
      let inA (u : ℕ) : Prop :=
        ∀ ℓ ∈ D.primeFactors,
          let q := ℓ ^ (D.factorization ℓ)
          Nat.Coprime u q ∧ u ≡ rLoc ℓ [MOD dLoc ℓ] ∧ u % q ∉ exclLoc ℓ
      let A : Finset ℕ := (Finset.range D).filter (fun a => inA a)
      A.Nonempty ∧ A.card = lp.Ω.card ∧
      (∀ a ∈ A, lp.g * a + 1 ∈ lp.Ω ∧ Nat.Coprime (a * (lp.g * a + 1)) D) := by
  intro D
  have hgD_eq : lp.g * D = lp.B := Nat.mul_div_cancel' lp.g_dvd_B
  have hD_pos : 0 < D := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hgD_eq; exact lp.B_pos.ne' hgD_eq.symm
  have hD_pf : D.primeFactors = lp.S := lp.rad_D_eq.trans lp.S_eq_B.symm
  have h2D : 2 ∣ D := Nat.dvd_of_mem_primeFactors (hD_pf ▸ lp.two_mem)
  have h3D : 3 ∣ D := Nat.dvd_of_mem_primeFactors (hD_pf ▸ lp.three_mem)
  have h5D : 5 ∣ D := Nat.dvd_of_mem_primeFactors (hD_pf ▸ lp.five_mem)
  have h30D : 30 ∣ D := by
    have h6D : 6 ∣ D := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2D h3D
    exact (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6D h5D
  have hg_sub_D : lp.g.primeFactors ⊆ D.primeFactors := by
    rw [lp.rad_D_eq]
    intro ℓ hℓ
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ,
      (Nat.dvd_of_mem_primeFactors hℓ).trans lp.g_dvd_B, lp.B_pos.ne'⟩
  have hB30 : 30 ≤ lp.B := Nat.le_of_dvd lp.B_pos (h30D.trans (hgD_eq ▸ dvd_mul_left D lp.g))
  obtain ⟨d_loc, r_loc, excl, hcart_spec, hcart_iff⟩ := lp.cartesian_local
  -- Filter excl ℓ to valid lifts modulo q = ℓ^(D.factorization ℓ)
  let exclLoc : ℕ → Finset ℕ := fun ℓ =>
    let q := ℓ ^ (D.factorization ℓ)
    (excl ℓ).filter (fun e => e < q ∧ Nat.Coprime e q ∧ e ≡ r_loc ℓ [MOD d_loc ℓ])
  obtain ⟨b₀, hb₀_Ω⟩ := lp.Ω_nonempty
  have hb₀_cart := (hcart_iff b₀ (lp.Ω_lt_B b₀ hb₀_Ω)).mp hb₀_Ω
  have hlocal : ∀ ℓ ∈ D.primeFactors,
      let q := ℓ ^ (D.factorization ℓ)
      d_loc ℓ ∣ q ∧ 0 < d_loc ℓ ∧ Nat.Coprime (r_loc ℓ) (d_loc ℓ) ∧ (exclLoc ℓ).card ≤ 2 ∧
      ∀ e ∈ exclLoc ℓ, e < q ∧ Nat.Coprime e q ∧ e ≡ r_loc ℓ [MOD d_loc ℓ] := by
    intro ℓ hℓ
    dsimp only
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hq_pos : 0 < ℓ ^ (D.factorization ℓ) := pow_pos hℓ_pr.pos _
    obtain ⟨hd_dvd, hex_le⟩ := hcart_spec ℓ hℓ
    have hd_pos : 0 < d_loc ℓ := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
    have hr_cop : Nat.Coprime (r_loc ℓ) (d_loc ℓ) := by
      have h0 := hb₀_cart.2 ℓ hℓ
      refine Nat.coprime_of_dvd fun p hp hpr hpd => ?_
      have hp_eq : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓ_pr).mp (hp.dvd_of_dvd_pow (hpd.trans hd_dvd))
      subst p
      have hmod_p : ((b₀ + lp.B - 1) / lp.g) % (ℓ ^ D.factorization ℓ) ≡ r_loc ℓ [MOD ℓ] :=
        h0.2.1.of_dvd hpd
      have hdiv_u : ℓ ∣ ((b₀ + lp.B - 1) / lp.g) % (ℓ ^ D.factorization ℓ) :=
        Nat.modEq_zero_iff_dvd.mp (hmod_p.trans (Nat.modEq_zero_iff_dvd.mpr hpr))
      exact hℓ_pr.not_dvd_one ((Nat.dvd_gcd hdiv_u dvd_rfl).trans (by rw [h0.1.gcd_eq_one]))
    exact ⟨hd_dvd, hd_pos, hr_cop, (Finset.card_filter_le _ _).trans hex_le,
      fun e he => (Finset.mem_filter.mp he).2⟩
  refine ⟨lp.g_pos, hD_pos, hgD_eq, h30D, hg_sub_D, d_loc, r_loc, exclLoc, hlocal, ?_⟩
  dsimp only
  set inA : ℕ → Prop := fun u =>
    ∀ ℓ ∈ D.primeFactors,
      let q := ℓ ^ (D.factorization ℓ)
      Nat.Coprime u q ∧ u ≡ r_loc ℓ [MOD d_loc ℓ] ∧ u % q ∉ exclLoc ℓ
  set A : Finset ℕ := (Finset.range D).filter (fun a => inA a)
  -- Helper: any u satisfies inA u ↔ (∀ ℓ ∈ D.primeFactors, u%q coprime ℓ ∧ ≡ r_loc [MOD d_loc] ∧ ∉ excl)
  have hinA_iff : ∀ u : ℕ, inA u ↔
      ∀ ℓ ∈ D.primeFactors,
        let q := ℓ ^ (D.factorization ℓ)
        Nat.Coprime (u % q) ℓ ∧ (u % q) ≡ r_loc ℓ [MOD d_loc ℓ] ∧ u % q ∉ excl ℓ := by
    intro u
    constructor
    · intro hu ℓ hℓ
      obtain ⟨hcop, hmod, hnex⟩ := hu ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hv_pos : 1 ≤ D.factorization ℓ := hℓ_pr.factorization_pos_of_dvd hD_pos.ne'
        (Nat.dvd_of_mem_primeFactors hℓ)
      have hq_pos : 0 < ℓ ^ (D.factorization ℓ) := pow_pos hℓ_pr.pos _
      have hd_dvd : d_loc ℓ ∣ ℓ ^ (D.factorization ℓ) := (hcart_spec ℓ hℓ).1
      have hmod_q : u % (ℓ ^ D.factorization ℓ) ≡ u [MOD ℓ ^ D.factorization ℓ] := Nat.mod_modEq _ _
      have hcop_mod : Nat.Coprime (u % (ℓ ^ D.factorization ℓ)) (ℓ ^ D.factorization ℓ) :=
        Nat.coprime_iff_gcd_eq_one.mpr (hmod_q.gcd_eq.trans hcop.gcd_eq_one)
      have hmod_d : u % (ℓ ^ D.factorization ℓ) ≡ r_loc ℓ [MOD d_loc ℓ] :=
        (hmod_q.of_dvd hd_dvd).trans hmod
      refine ⟨hcop_mod.coprime_dvd_right (dvd_pow_self ℓ (by omega)), hmod_d, fun hmem => hnex ?_⟩
      exact Finset.mem_filter.mpr ⟨hmem, Nat.mod_lt u hq_pos, hcop_mod, hmod_d⟩
    · intro hu ℓ hℓ
      obtain ⟨hcopℓ, hmod, hnex⟩ := hu ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hd_dvd : d_loc ℓ ∣ ℓ ^ (D.factorization ℓ) := (hcart_spec ℓ hℓ).1
      have hmod_q : u % (ℓ ^ D.factorization ℓ) ≡ u [MOD ℓ ^ D.factorization ℓ] := Nat.mod_modEq _ _
      have hcop_q : Nat.Coprime u (ℓ ^ D.factorization ℓ) :=
        Nat.coprime_iff_gcd_eq_one.mpr (hmod_q.symm.gcd_eq.trans (hcopℓ.pow_right _).gcd_eq_one)
      exact ⟨hcop_q, (hmod_q.of_dvd hd_dvd).symm.trans hmod,
        fun hmem => hnex (Finset.mem_filter.mp hmem).1⟩
  -- Show f(a) = lp.g * a + 1 maps A into lp.Ω
  have hmaps : ∀ a ∈ A, lp.g * a + 1 ∈ lp.Ω := by
    intro a ha
    obtain ⟨haD, ha_inA⟩ := Finset.mem_filter.mp ha
    have ha_lt : a < D := Finset.mem_range.mp haD
    have hcop_aD : Nat.Coprime a D := by
      refine Nat.coprime_of_dvd fun p hp hpa hpD => ?_
      have hpm : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hD_pos.ne'⟩
      have hcop_q := (ha_inA p hpm).1
      have hv_pos : 1 ≤ D.factorization p := hp.factorization_pos_of_dvd hD_pos.ne' hpD
      exact hp.not_dvd_one ((Nat.dvd_gcd hpa (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hv_pos))).trans (by rw [hcop_q.gcd_eq_one]))
    -- First show lp.g * a + 1 < lp.B (otherwise g = 1, a = B - 1, forcing 0 ∈ lp.Ω!)
    have hlt_B : lp.g * a + 1 < lp.B := by
      have hle_B : lp.g * a + 1 ≤ lp.B := by
        have h1 : lp.g * (a + 1) ≤ lp.g * D := Nat.mul_le_mul_left lp.g ha_lt
        rw [hgD_eq] at h1
        have := lp.g_pos; nlinarith only [h1, this]
      by_contra hnot; push Not at hnot
      have heq_B : lp.g * a + 1 = lp.B := le_antisymm hle_B hnot
      have hg1 : lp.g = 1 := by
        have h1 : lp.g * (D - a) = 1 := by
          rw [Nat.mul_sub, hgD_eq]; omega
        exact Nat.eq_one_of_mul_eq_one_right h1
      have ha_eq : a = lp.B - 1 := by rw [hg1, one_mul] at heq_B; omega
      have hD_eq_B : D = lp.B := by rw [← hgD_eq, hg1, one_mul]
      have h0_mem : 0 ∈ lp.Ω := by
        rw [hcart_iff 0 lp.B_pos]
        rw [zero_add, ← ha_eq, hg1, Nat.div_one]
        refine ⟨by rw [← hD_eq_B]; exact hcop_aD.gcd_eq_one, ?_⟩
        simpa only [← hD_eq_B, Nat.div_one] using (hinA_iff a).mp ha_inA
      have h0_cop := lp.Ω_coprime 0 h0_mem
      rw [Nat.coprime_zero_left] at h0_cop
      omega
    rw [hcart_iff (lp.g * a + 1) hlt_B]
    have hadd_eq : lp.g * a + 1 + lp.B - 1 = lp.g * (a + D) := by
      rw [← hgD_eq]; ring_nf; omega
    rw [hadd_eq, Nat.mul_div_cancel_left _ lp.g_pos]
    refine ⟨?_, ?_⟩
    · rw [← hgD_eq, Nat.gcd_mul_left, Nat.gcd_comm (a + D) D, Nat.gcd_add_self_right,
        Nat.gcd_comm, hcop_aD.gcd_eq_one, mul_one]
    · intro ℓ hℓ
      have hmod_eq : (a + D) % (ℓ ^ D.factorization ℓ) = a % (ℓ ^ D.factorization ℓ) := by
        set q := ℓ ^ D.factorization ℓ
        obtain ⟨k, hk⟩ := Nat.ordProj_dvd D ℓ
        rw [hk, mul_comm]
        exact Nat.add_mul_mod_self_right a k q
      dsimp only
      change ((a + D) % (ℓ ^ D.factorization ℓ)).Coprime ℓ ∧
        ((a + D) % (ℓ ^ D.factorization ℓ)) ≡ r_loc ℓ [MOD d_loc ℓ] ∧
        (a + D) % (ℓ ^ D.factorization ℓ) ∉ excl ℓ
      rw [hmod_eq]
      exact (hinA_iff a).mp ha_inA ℓ hℓ
  -- Show inverse: every b ∈ lp.Ω has b = lp.g * a + 1 for a unique a ∈ A
  have hsurj : ∀ b ∈ lp.Ω, ∃ a ∈ A, lp.g * a + 1 = b := by
    intro b hb
    have hb_lt := lp.Ω_lt_B b hb
    have hb_cop := lp.Ω_coprime b hb
    have hb_cart := (hcart_iff b hb_lt).mp hb
    have hb_ge2 : 2 ≤ b := by
      by_contra hlt; push Not at hlt
      interval_cases b
      · rw [Nat.coprime_zero_left] at hb_cop; omega
      · have h1 : 1 + lp.B - 1 = lp.B := by omega
        have hgB : lp.g = lp.B := by
          have := hb_cart.1; rw [h1, Nat.gcd_self] at this; exact this.symm
        have hD1 : D = 1 := by dsimp only [D]; rw [hgB, Nat.div_self lp.B_pos]
        have : 2 ∣ 1 := hD1 ▸ h2D
        omega
    have hg_dvd_b1 : lp.g ∣ b - 1 := by
      have h1 : lp.g ∣ b + lp.B - 1 := hb_cart.1 ▸ Nat.gcd_dvd_left _ _
      have h2 : b + lp.B - 1 = (b - 1) + lp.B := by omega
      exact (Nat.dvd_add_left lp.g_dvd_B).mp (h2 ▸ h1)
    let a : ℕ := (b - 1) / lp.g
    have hga : lp.g * a + 1 = b := by rw [Nat.mul_div_cancel' hg_dvd_b1]; omega
    have ha_lt : a < D := by
      by_contra hge; push Not at hge
      have h1 : lp.g * D ≤ lp.g * a := Nat.mul_le_mul_left lp.g hge
      rw [hgD_eq] at h1; omega
    have ha_inA : inA a := by
      rw [hinA_iff]
      intro ℓ hℓ
      have h1 := hb_cart.2 ℓ hℓ
      have hdiv_eq : (b + lp.B - 1) / lp.g = a + D := by
        have h2 : b + lp.B - 1 = lp.g * (a + D) := by rw [mul_add, hgD_eq]; omega
        rw [h2, Nat.mul_div_cancel_left _ lp.g_pos]
      have hmod_eq : (a + D) % (ℓ ^ D.factorization ℓ) = a % (ℓ ^ D.factorization ℓ) := by
        set q := ℓ ^ D.factorization ℓ
        obtain ⟨k, hk⟩ := Nat.ordProj_dvd D ℓ
        rw [hk, mul_comm]
        exact Nat.add_mul_mod_self_right a k q
      dsimp only at h1 ⊢
      change ((b + lp.B - 1) / lp.g % (ℓ ^ D.factorization ℓ)).Coprime ℓ ∧
        ((b + lp.B - 1) / lp.g % (ℓ ^ D.factorization ℓ)) ≡ r_loc ℓ [MOD d_loc ℓ] ∧
        (b + lp.B - 1) / lp.g % (ℓ ^ D.factorization ℓ) ∉ excl ℓ at h1
      rwa [hdiv_eq, hmod_eq] at h1
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_inA⟩, hga⟩
  have hinj : Set.InjOn (fun a => lp.g * a + 1) (A : Set ℕ) := fun a₁ _ a₂ _ hEq => by
    dsimp only at hEq
    exact Nat.eq_of_mul_eq_mul_left lp.g_pos (by omega)
  have himg_eq : A.image (fun a => lp.g * a + 1) = lp.Ω := by
    ext b
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, hEq⟩ => hEq ▸ hmaps a ha, hsurj b⟩
  have hcard : A.card = lp.Ω.card := by
    rw [← himg_eq, Finset.card_image_of_injOn hinj]
  have hAne : A.Nonempty := Finset.card_pos.mp (hcard ▸ lp.Ω_nonempty.card_pos)
  refine ⟨hAne, hcard, fun a ha => ⟨hmaps a ha, ?_⟩⟩
  have hcop_aD : Nat.Coprime a D := by
    refine Nat.coprime_of_dvd fun p hp hpa hpD => ?_
    have hpm : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hD_pos.ne'⟩
    have hcop_q := ((Finset.mem_filter.mp ha).2 p hpm).1
    have hv_pos : 1 ≤ D.factorization p := hp.factorization_pos_of_dvd hD_pos.ne' hpD
    exact hp.not_dvd_one ((Nat.dvd_gcd hpa (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hv_pos))).trans (by rw [hcop_q.gcd_eq_one]))
  exact hcop_aD.mul_left ((lp.Ω_coprime _ (hmaps a ha)).coprime_dvd_right (hgD_eq ▸ dvd_mul_left D lp.g))

/-- Bridge from `LocalPrescription ν k` to `WindowPrimes` in Case (i) (`γ = γ₀`, `H₀ = 40`,
`r = 1`), selecting a single class `b ∈ lp.Ω` and producing `WindowPrimes` with all primes
satisfying `p ≡ b [MOD lp.B]`. Reused in both Section 8 and Section 9(i)! -/
theorem localPrescription_window_i
    (hSmooth : HasSmoothMass) (hHughes : HasHughesComparison) (hPM : HasPNTAndMertens)
    {R₁ κ' : ℝ} (hR₁ : 0 < R₁) (hκ'0 : 0 < κ') (hκ'1 : κ' < 1 / 2) :
    ∃ c_w : ℝ, 0 < c_w ∧ ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ {ν k : ℕ} (lp : LocalPrescription ν k),
          (lp.B : ℝ) ≤ (Real.log x) ^ R₁ →
          (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log x) ^ κ' →
          ∃ b ∈ lp.Ω, ∃ a : ℕ, lp.g * a + 1 = b ∧
            ∃ wp : WindowPrimes x lp.g (lp.B / lp.g) a (gamma0 / 4) gamma0 40 false 0,
              c_w ≤ wp.c_prop ∧ (∀ p ∈ wp.S, p ≡ b [MOD lp.B]) := by
  have hα0 : (0 : ℝ) < gamma0 / 4 := by have := gamma0_pos; linarith
  have hα1 : gamma0 / 4 < (1 : ℝ) := by
    unfold gamma0; rw [zpow_neg]
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
    have : ((10 : ℝ) ^ (100 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  obtain ⟨_, hlow⟩ := single_shift_lower_bound (gamma0 / 4) hα0 hα1 canonicalSmoothWindow
    R₁ κ' hR₁ hκ'0 hκ'1 hSmooth hHughes
  obtain ⟨x₁, _, hlow_eps⟩ := hlow (1 / 100 : ℝ) (by norm_num)
  obtain ⟨c_w, hc_w, x₂, hx₂, hwin⟩ := prop_windows_i hSmooth hPM canonicalSmoothWindow hR₁
  refine ⟨c_w, hc_w, max x₁ x₂, hx₂.trans (le_max_right _ _), fun x hx ν k lp hB_bd hratio => ?_⟩
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : x₂ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hg_pos, hD_pos, hgD_eq, h30D, hg_sub_D, dLoc, rLoc, exclLoc, hlocal, hAne, hAcard, hAprops⟩ :=
    localPrescription_to_sieve_data lp
  have hgD_bd : ((lp.g * (lp.B / lp.g) : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ := by rwa [hgD_eq]
  have hA_ratio : ((lp.g * (lp.B / lp.g) : ℕ) : ℝ) / (((Finset.range (lp.B / lp.g)).filter
      (fun a => ∀ ℓ ∈ (lp.B / lp.g).primeFactors,
        let q := ℓ ^ ((lp.B / lp.g).factorization ℓ)
        Nat.Coprime a q ∧ a ≡ rLoc ℓ [MOD dLoc ℓ] ∧ a % q ∉ exclLoc ℓ)).card : ℝ) ≤
      (Real.log x) ^ κ' := by
    rw [hgD_eq, hAcard]; exact hratio
  obtain ⟨a, haA, hlow_a⟩ := hlow_eps x hx1 lp.g (lp.B / lp.g) dLoc rLoc exclLoc
    hg_pos hD_pos h30D hg_sub_D hgD_bd hlocal hAne hA_ratio (fun u hu => (hAprops u hu).2)
  have hb_mem : lp.g * a + 1 ∈ lp.Ω := (hAprops a haA).1
  have ha_cop : Nat.Coprime a (lp.B / lp.g) := (Nat.coprime_mul_iff_left.mp (hAprops a haA).2).1
  obtain ⟨wp, hcw_wp⟩ := hwin x hx2 lp.g (lp.B / lp.g) a hg_pos hD_pos h30D hg_sub_D hgD_bd ha_cop hlow_a
  refine ⟨lp.g * a + 1, hb_mem, a, rfl, wp, hcw_wp, fun p hp => ?_⟩
  obtain ⟨u, rfl, hua⟩ := (wp.hmem p hp).2.2.2.1
  rw [← hgD_eq]
  exact (hua.mul_left' lp.g).add_right 1

/-- Bridge from `LocalPrescription ν k` to `WindowPrimes` in Case (ii) (`d₀ > 40`, `H₀ = 4 d₀`,
growing prime `r` and root `t_r`), used in Section 9(ii). -/
theorem localPrescription_window_ii
    (hSmooth : HasSmoothMass) (hHughes : HasHughesComparison) (hPM : HasPNTAndMertens)
    {R₁ κ' : ℝ} (hR₁ : 0 < R₁) (hκ'0 : 0 < κ') (hκ'1 : κ' < 1 / 2) {d₀ : ℕ} (hd₀ : 40 < d₀) :
    ∃ (α : ℝ) (_hα0 : 0 < α) (_hα1 : α < 1) (N : ℕ) (γ_scale : Fin N → ℝ),
      0 < N ∧ (∀ i : Fin N, α < γ_scale i / 2 ∧ (4 * (d₀ : ℝ)) * γ_scale i < b0) ∧
      ∃ c_w : ℝ, 0 < c_w ∧ ∃ x₀ : ℝ, 100 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ {ν k : ℕ} (lp : LocalPrescription ν k),
            (lp.B : ℝ) ≤ (Real.log x) ^ R₁ →
            (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log x) ^ κ' →
            ∃ b ∈ lp.Ω, ∃ a : ℕ, lp.g * a + 1 = b ∧
              ∃ i₀ : Fin N, ∃ wp : WindowPrimes x lp.g (lp.B / lp.g) a α (γ_scale i₀) (4 * (d₀ : ℝ)) true d₀,
                c_w ≤ wp.c_prop ∧ (∀ p ∈ wp.S, p ≡ b [MOD lp.B]) := by
  obtain ⟨α, hα0, hα1, N, γ_scale, hN_pos, hscale_ok, c_w, hc_w, x₂, hx₂, hwin⟩ :=
    prop_windows_ii hSmooth hPM canonicalSmoothWindow hR₁ hd₀
  obtain ⟨_, hlow⟩ := single_shift_lower_bound α hα0 hα1 canonicalSmoothWindow
    R₁ κ' hR₁ hκ'0 hκ'1 hSmooth hHughes
  obtain ⟨x₁, _, hlow_eps⟩ := hlow (1 / 100 : ℝ) (by norm_num)
  refine ⟨α, hα0, hα1, N, γ_scale, hN_pos, hscale_ok, c_w, hc_w, max x₁ x₂, hx₂.trans (le_max_right _ _),
    fun x hx ν k lp hB_bd hratio => ?_⟩
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : x₂ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hg_pos, hD_pos, hgD_eq, h30D, hg_sub_D, dLoc, rLoc, exclLoc, hlocal, hAne, hAcard, hAprops⟩ :=
    localPrescription_to_sieve_data lp
  have hgD_bd : ((lp.g * (lp.B / lp.g) : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ := by rwa [hgD_eq]
  have hA_ratio : ((lp.g * (lp.B / lp.g) : ℕ) : ℝ) / (((Finset.range (lp.B / lp.g)).filter
      (fun a => ∀ ℓ ∈ (lp.B / lp.g).primeFactors,
        let q := ℓ ^ ((lp.B / lp.g).factorization ℓ)
        Nat.Coprime a q ∧ a ≡ rLoc ℓ [MOD dLoc ℓ] ∧ a % q ∉ exclLoc ℓ)).card : ℝ) ≤
      (Real.log x) ^ κ' := by
    rw [hgD_eq, hAcard]; exact hratio
  obtain ⟨a, haA, hlow_a⟩ := hlow_eps x hx1 lp.g (lp.B / lp.g) dLoc rLoc exclLoc
    hg_pos hD_pos h30D hg_sub_D hgD_bd hlocal hAne hA_ratio (fun u hu => (hAprops u hu).2)
  have hb_mem : lp.g * a + 1 ∈ lp.Ω := (hAprops a haA).1
  have ha_cop : Nat.Coprime a (lp.B / lp.g) := (Nat.coprime_mul_iff_left.mp (hAprops a haA).2).1
  obtain ⟨i₀, wp, hcw_wp⟩ := hwin x hx2 lp.g (lp.B / lp.g) a hg_pos hD_pos h30D hg_sub_D hgD_bd ha_cop hlow_a
  refine ⟨lp.g * a + 1, hb_mem, a, rfl, i₀, wp, hcw_wp, fun p hp => ?_⟩
  obtain ⟨u, rfl, hua⟩ := (wp.hmem p hp).2.2.2.1
  rw [← hgD_eq]
  exact (hua.mul_left' lp.g).add_right 1

/-! ### Part 1: Section 8.1 — Pre-modulus character group `J` on `D₀` -/

/-- Lift a residue `n` coprime to `M₁` to a natural `n'` with `n' ≡ n [MOD M₁]` and
`Nat.Coprime n' M₂` (for any `M₁, M₂ > 0`). -/
lemma exists_lift_coprime {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (n : ℕ)
    (hn : Nat.Coprime n M₁) :
    ∃ n' : ℕ, n' ≡ n [MOD M₁] ∧ Nat.Coprime n' M₂ := by
  set S := (M₁ * M₂).primeFactors
  have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  let e : ℕ → ℕ := fun ℓ => max (M₁.factorization ℓ) (M₂.factorization ℓ)
  let f : ℕ → ℕ := fun ℓ => if ℓ ∣ M₁ then n else 1
  obtain ⟨n', _, hn'⟩ := crt_exists_unique hS_pr e f
  have hM₁_prod : ∏ ℓ ∈ M₁.primeFactors, ℓ ^ (M₁.factorization ℓ) = M₁ := by
    have h := Nat.prod_factorization_pow_eq_self hM₁.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hM₂_prod : ∏ ℓ ∈ M₂.primeFactors, ℓ ^ (M₂.factorization ℓ) = M₂ := by
    have h := Nat.prod_factorization_pow_eq_self hM₂.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  refine ⟨n', ?_, ?_⟩
  · rw [← hM₁_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓM₁ : ℓ ∣ M₁ := Nat.dvd_of_mem_primeFactors hℓ
    have hℓS : ℓ ∈ S := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hℓ, dvd_mul_of_dvd_left hℓM₁ M₂, (Nat.mul_pos hM₁ hM₂).ne'⟩
    have h1 := (hn' ℓ hℓS).of_dvd (pow_dvd_pow ℓ (le_max_left _ _))
    simpa [f, hℓM₁] using h1
  · rw [← hM₂_prod]
    refine Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => ?_
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    have hℓM₂ : ℓ ∣ M₂ := Nat.dvd_of_mem_primeFactors hℓ
    have hℓS : ℓ ∈ S := Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_mul_of_dvd_right hℓM₂ M₁, (Nat.mul_pos hM₁ hM₂).ne'⟩
    have hv_pos : 1 ≤ M₂.factorization ℓ := hpr.factorization_pos_of_dvd hM₂.ne' hℓM₂
    have h1 := (hn' ℓ hℓS).of_dvd ((dvd_pow_self ℓ (by omega)).trans (pow_dvd_pow ℓ (le_max_right _ _)))
    refine Nat.Coprime.pow_right _ ((coprime_of_modEq hpr h1).mpr ?_)
    dsimp only [f]; split_ifs with hd
    · exact hn.coprime_dvd_right hd
    · exact Nat.coprime_one_left ℓ

/-- Characterization of `CharEquivMod L χ₁ χ₂` via pointwise agreement on all naturals
coprime to ANY common multiple `M_big` of `m₁, m₂, L`. -/
lemma charEquivMod_iff_forall_coprime {L m₁ m₂ M_big : ℕ}
    [NeZero L] [NeZero m₁] [NeZero m₂]
    (hM : 0 < M_big) (h1 : m₁ ∣ M_big) (h2 : m₂ ∣ M_big) (hL : L ∣ M_big)
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) :
    CharEquivMod L χ₁ χ₂ ↔
      ∃ ψ : DirichletCharacter ℂ L, ∀ n : ℕ, Nat.Coprime n M_big →
        χ₁ (n : ZMod m₁) = χ₂ (n : ZMod m₂) * ψ (n : ZMod L) := by
  have hQ_pos : 0 < m₁ * m₂ * L :=
    Nat.mul_pos (Nat.mul_pos (NeZero.pos m₁) (NeZero.pos m₂)) (NeZero.pos L)
  haveI : NeZero (m₁ * m₂ * L) := ⟨hQ_pos.ne'⟩
  have hd1 : m₁ ∣ m₁ * m₂ * L := dvd_mul_of_dvd_left (dvd_mul_right m₁ m₂) L
  have hd2 : m₂ ∣ m₁ * m₂ * L := dvd_mul_of_dvd_left (dvd_mul_left m₂ m₁) L
  have hdL : L ∣ m₁ * m₂ * L := dvd_mul_left L (m₁ * m₂)
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, fun n hn => ?_⟩
    have hnQ : Nat.Coprime n (m₁ * m₂ * L) :=
      ((hn.coprime_dvd_right h1).mul_right (hn.coprime_dvd_right h2)).mul_right (hn.coprime_dvd_right hL)
    have hval := congrArg (fun f : DirichletCharacter ℂ (m₁ * m₂ * L) => f (n : ZMod (m₁ * m₂ * L))) hψ
    rw [MulChar.mul_apply] at hval
    have hnInt : IsCoprime (n : ℤ) (m₁ * m₂ * L) := Nat.isCoprime_iff_coprime.mpr hnQ
    rw [show (χ₁.changeLevel hd1) (n : ZMod (m₁ * m₂ * L)) = χ₁ (n : ZMod m₁) by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ hd1 hnInt,
      show (χ₂.changeLevel hd2) (n : ZMod (m₁ * m₂ * L)) = χ₂ (n : ZMod m₂) by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ hd2 hnInt,
      show (ψ.changeLevel hdL) (n : ZMod (m₁ * m₂ * L)) = ψ (n : ZMod L) by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdL hnInt] at hval
    exact hval
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    ext u
    rw [MulChar.mul_apply]
    let n : ℕ := (u : ZMod (m₁ * m₂ * L)).val
    have hu_eq : (u : ZMod (m₁ * m₂ * L)) = (n : ZMod (m₁ * m₂ * L)) := (ZMod.natCast_zmod_val _).symm
    have hn_cop : Nat.Coprime n (m₁ * m₂ * L) :=
      (ZMod.isUnit_iff_coprime n (m₁ * m₂ * L)).mp (hu_eq ▸ u.isUnit)
    obtain ⟨n', hn'_mod, hn'_M⟩ := exists_lift_coprime hQ_pos hM n hn_cop
    have hcastQ : (n' : ZMod (m₁ * m₂ * L)) = (u : ZMod (m₁ * m₂ * L)) := by
      rw [hu_eq]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn'_mod
    have hcast1 : (n' : ZMod m₁) = (n : ZMod m₁) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn'_mod.of_dvd hd1)
    have hcast2 : (n' : ZMod m₂) = (n : ZMod m₂) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn'_mod.of_dvd hd2)
    have hcastL : (n' : ZMod L) = (n : ZMod L) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn'_mod.of_dvd hdL)
    have hn'Q : IsCoprime (n' : ℤ) (m₁ * m₂ * L) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_iff_gcd_eq_one.mpr (hn'_mod.gcd_eq.trans hn_cop.gcd_eq_one))
    rw [← hcastQ]
    rw [show (χ₁.changeLevel hd1) (n' : ZMod (m₁ * m₂ * L)) = χ₁ (n' : ZMod m₁) by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ hd1 hn'Q,
      show (χ₂.changeLevel hd2) (n' : ZMod (m₁ * m₂ * L)) = χ₂ (n' : ZMod m₂) by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ hd2 hn'Q,
      show (ψ.changeLevel hdL) (n' : ZMod (m₁ * m₂ * L)) = ψ (n' : ZMod L) by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdL hn'Q]
    exact hψ n' hn'_M

lemma charEquivMod_symm {L m₁ m₂ : ℕ} [NeZero L] [NeZero m₁] [NeZero m₂]
    {χ₁ : DirichletCharacter ℂ m₁} {χ₂ : DirichletCharacter ℂ m₂}
    (h : CharEquivMod L χ₁ χ₂) : CharEquivMod L χ₂ χ₁ := by
  have hM : 0 < m₁ * m₂ * L :=
    Nat.mul_pos (Nat.mul_pos (NeZero.pos m₁) (NeZero.pos m₂)) (NeZero.pos L)
  have hd1 : m₁ ∣ m₁ * m₂ * L := dvd_mul_of_dvd_left (dvd_mul_right m₁ m₂) L
  have hd2 : m₂ ∣ m₁ * m₂ * L := dvd_mul_of_dvd_left (dvd_mul_left m₂ m₁) L
  have hdL : L ∣ m₁ * m₂ * L := dvd_mul_left L (m₁ * m₂)
  obtain ⟨ψ, hψ⟩ := (charEquivMod_iff_forall_coprime hM hd1 hd2 hdL χ₁ χ₂).mp h
  refine (charEquivMod_iff_forall_coprime hM hd2 hd1 hdL χ₂ χ₁).mpr ⟨ψ⁻¹, fun n hn => ?_⟩
  have h1 := hψ n hn
  have hcopL : Nat.Coprime n L := hn.coprime_dvd_right hdL
  have hψ_mul : ψ (n : ZMod L) * ψ⁻¹ (n : ZMod L) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ((ZMod.isUnit_iff_coprime n L).mpr hcopL)]
  rw [h1, mul_assoc, hψ_mul, mul_one]

lemma charEquivMod_trans {L m₁ m₂ m₃ : ℕ} [NeZero L] [NeZero m₁] [NeZero m₂] [NeZero m₃]
    {χ₁ : DirichletCharacter ℂ m₁} {χ₂ : DirichletCharacter ℂ m₂} {χ₃ : DirichletCharacter ℂ m₃}
    (h12 : CharEquivMod L χ₁ χ₂) (h23 : CharEquivMod L χ₂ χ₃) : CharEquivMod L χ₁ χ₃ := by
  set M := m₁ * m₂ * m₃ * L
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (NeZero.pos m₁) (NeZero.pos m₂)) (NeZero.pos m₃)) (NeZero.pos L)
  have hd1 : m₁ ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right m₁ m₂) m₃) L
  have hd2 : m₂ ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left m₂ m₁) m₃) L
  have hd3 : m₃ ∣ M := dvd_mul_of_dvd_left (dvd_mul_left m₃ (m₁ * m₂)) L
  have hdL : L ∣ M := dvd_mul_left L (m₁ * m₂ * m₃)
  obtain ⟨ψ₁, hψ₁⟩ := (charEquivMod_iff_forall_coprime hM hd1 hd2 hdL χ₁ χ₂).mp h12
  obtain ⟨ψ₂, hψ₂⟩ := (charEquivMod_iff_forall_coprime hM hd2 hd3 hdL χ₂ χ₃).mp h23
  refine (charEquivMod_iff_forall_coprime hM hd1 hd3 hdL χ₁ χ₃).mpr ⟨ψ₂ * ψ₁, fun n hn => ?_⟩
  rw [MulChar.mul_apply, hψ₁ n hn, hψ₂ n hn]; ring

/-- Almost-constant characters in Section 8.1: modulus `1 ≤ q ≤ Q_max` with `sPart loc q ∣ H`,
taking a single unit value `z` on at least `(1 - x^(-τ)) |P_rem|` primes of `P_rem`. -/
def IsPreChar (P_rem loc : Finset ℕ) (H Q_max : ℕ) (x τ : ℝ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) : Prop :=
  1 ≤ q ∧ q ≤ Q_max ∧ sPart loc q ∣ H ∧
  ∃ z : ℂ, ‖z‖ = 1 ∧
    (1 - x ^ (-τ)) * (P_rem.card : ℝ) ≤
      ((P_rem.filter (fun (p : ℕ) => χ (p : ZMod q) = z)).card : ℝ)

lemma charMean_ge_half_of_isPreChar {P_rem loc : Finset ℕ} {H Q_max q : ℕ} {x τ : ℝ}
    [NeZero q] {χ : DirichletCharacter ℂ q}
    (hPne : P_rem.Nonempty) (hxτ : x ^ (-τ) ≤ 1 / 4)
    (hpre : IsPreChar P_rem loc H Q_max x τ q χ) :
    (1 / 2 : ℝ) ≤ ‖charMean P_rem χ‖ := by
  obtain ⟨_, _, _, z, hz_norm, hG_card⟩ := hpre
  set G_set : Finset ℕ := P_rem.filter (fun (p : ℕ) => χ (p : ZMod q) = z)
  have hG_sub : G_set ⊆ P_rem := Finset.filter_subset _ _
  have hP_pos : (0 : ℝ) < (P_rem.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
  have hsplit : (∑ p ∈ P_rem, χ (p : ZMod q)) =
      (G_set.card : ℂ) * z + ∑ p ∈ P_rem \ G_set, χ (p : ZMod q) := by
    rw [← Finset.sum_sdiff hG_sub, add_comm]
    congr 1
    calc ∑ p ∈ G_set, χ (p : ZMod q) = ∑ _p ∈ G_set, z := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
      _ = (G_set.card : ℂ) * z := by rw [Finset.sum_const, nsmul_eq_mul]
  have hrest_le : ‖∑ p ∈ P_rem \ G_set, χ (p : ZMod q)‖ ≤ ((P_rem \ G_set).card : ℝ) := by
    calc ‖∑ p ∈ P_rem \ G_set, χ (p : ZMod q)‖
        ≤ ∑ p ∈ P_rem \ G_set, ‖χ (p : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_rem \ G_set, (1 : ℝ) := Finset.sum_le_sum fun p _ => dirichlet_norm_le_one χ _
      _ = ((P_rem \ G_set).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hGz_norm : ‖(G_set.card : ℂ) * z‖ = (G_set.card : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, hz_norm, mul_one]
  have htri : (G_set.card : ℝ) - ((P_rem \ G_set).card : ℝ) ≤ ‖∑ p ∈ P_rem, χ (p : ZMod q)‖ := by
    have h1 := norm_sub_norm_le ((G_set.card : ℂ) * z) (-(∑ p ∈ P_rem \ G_set, χ (p : ZMod q)))
    rw [sub_neg_eq_add, norm_neg, hGz_norm, ← hsplit] at h1
    linarith only [h1, hrest_le]
  have hcard_sum : (G_set.card : ℝ) + ((P_rem \ G_set).card : ℝ) = (P_rem.card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hG_sub
    have hcast : ((P_rem \ G_set).card : ℝ) + (G_set.card : ℝ) = (P_rem.card : ℝ) := by exact_mod_cast this
    linarith only [hcast]
  have hsum_ge : (1 / 2 : ℝ) * (P_rem.card : ℝ) ≤ ‖∑ p ∈ P_rem, χ (p : ZMod q)‖ := by
    nlinarith only [htri, hcard_sum, hG_card, hxτ, hP_pos]
  dsimp only [charMean]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
    inv_mul_eq_div, le_div_iff₀ hP_pos]
  linarith only [hsum_ge]

/-- Target unit `Y_D ∈ (ZMod D)ˣ` from eq. (8.3) for any modulus `D` with `sPart loc D = H`,
`loc = H.primeFactors`, `d.primeFactors ⊆ loc`, `Nat.Coprime U H`, `Nat.Coprime c₀ H`:
`Y_D ≡ U * c₀⁻¹ [MOD H]` and `Y_D ≡ d⁻¹ [MOD D / H]`. -/
def targetUnit {loc : Finset ℕ} {H D d U c₀ : ℕ}
    (hH : 0 < H) (hD : 0 < D) (hloc_H : loc = H.primeFactors)
    (hsp : sPart loc D = H) (hd_sub : d.primeFactors ⊆ loc) (hd_pos : 0 < d)
    (hU : Nat.Coprime U H) (hc₀ : Nat.Coprime c₀ H) : (ZMod D)ˣ := by
  have hHD : H ∣ D := hsp ▸ sPart_dvd loc hD.ne'
  have hcop_H_DH : Nat.Coprime H (D / H) := by
    refine Nat.coprime_of_dvd fun p hp hpH hpDH => ?_
    have hp_loc : p ∈ loc := hloc_H ▸ Nat.mem_primeFactors.mpr ⟨hp, hpH, hH.ne'⟩
    have hmul : H * (D / H) = D := Nat.mul_div_cancel' hHD
    have hfac := congrArg (fun n => n.factorization p) hmul
    rw [Nat.factorization_mul hH.ne' (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne',
      Finsupp.add_apply] at hfac
    have hsp_p : D.factorization p = H.factorization p := by
      rw [← sPart_factorization_eq hp_loc hp, hsp]
    have hpos_DH : 0 < (D / H).factorization p :=
      hp.factorization_pos_of_dvd (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne' hpDH
    omega
  have hcop_d_DH : Nat.Coprime d (D / H) := by
    refine Nat.coprime_of_dvd fun p hp hpd hpDH => ?_
    have hp_loc : p ∈ loc := hd_sub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_pos.ne'⟩)
    have hpH : p ∣ H := Nat.dvd_of_mem_primeFactors (hloc_H ▸ hp_loc)
    exact hp.not_dvd_one ((Nat.dvd_gcd hpH hpDH).trans (by rw [hcop_H_DH.gcd_eq_one]))
  haveI : NeZero H := ⟨hH.ne'⟩
  haveI : NeZero (D / H) := ⟨(Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne'⟩
  haveI : NeZero D := ⟨hD.ne'⟩
  let uH : (ZMod H)ˣ := ZMod.unitOfCoprime U hU * (ZMod.unitOfCoprime c₀ hc₀)⁻¹
  let uDH : (ZMod (D / H))ˣ := (ZMod.unitOfCoprime d hcop_d_DH)⁻¹
  let e : (ZMod D)ˣ ≃* (ZMod H)ˣ × (ZMod (D / H))ˣ :=
    (Units.mapEquiv (ZMod.ringEquivCongr (Nat.mul_div_cancel' hHD).symm).toMulEquiv).trans
      ((Units.mapEquiv (ZMod.chineseRemainder hcop_H_DH).toMulEquiv).trans MulEquiv.prodUnits)
  exact e.symm (uH, uDH)

lemma targetUnit_mod_H {loc : Finset ℕ} {H D d U c₀ : ℕ}
    (hH : 0 < H) (hD : 0 < D) (hloc_H : loc = H.primeFactors)
    (hsp : sPart loc D = H) (hd_sub : d.primeFactors ⊆ loc) (hd_pos : 0 < d)
    (hU : Nat.Coprime U H) (hc₀ : Nat.Coprime c₀ H) :
    have hHD : H ∣ D := hsp ▸ sPart_dvd loc hD.ne'
    ZMod.castHom hHD (ZMod H) (targetUnit hH hD hloc_H hsp hd_sub hd_pos hU hc₀ : ZMod D) *
      (c₀ : ZMod H) = (U : ZMod H) := by
  intro hHD
  haveI : NeZero H := ⟨hH.ne'⟩
  haveI : NeZero D := ⟨hD.ne'⟩
  have hcop_H_DH : Nat.Coprime H (D / H) := by
    refine Nat.coprime_of_dvd fun p hp hpH hpDH => ?_
    have hp_loc : p ∈ loc := hloc_H ▸ Nat.mem_primeFactors.mpr ⟨hp, hpH, hH.ne'⟩
    have hfac := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hHD)
    rw [Nat.factorization_mul hH.ne' (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne',
      Finsupp.add_apply] at hfac
    have hsp_p : D.factorization p = H.factorization p := by rw [← sPart_factorization_eq hp_loc hp, hsp]
    have hpos_DH : 0 < (D / H).factorization p :=
      hp.factorization_pos_of_dvd (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne' hpDH
    omega
  have hcop_d_DH : Nat.Coprime d (D / H) := by
    refine Nat.coprime_of_dvd fun p hp hpd hpDH => ?_
    have hp_loc : p ∈ loc := hd_sub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_pos.ne'⟩)
    have hpH : p ∣ H := Nat.dvd_of_mem_primeFactors (hloc_H ▸ hp_loc)
    exact hp.not_dvd_one ((Nat.dvd_gcd hpH hpDH).trans (by rw [hcop_H_DH.gcd_eq_one]))
  haveI : NeZero (D / H) := ⟨(Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne'⟩
  have h1 : ZMod.castHom hHD (ZMod H)
      (targetUnit hH hD hloc_H hsp hd_sub hd_pos hU hc₀ : ZMod D) =
      ((ZMod.unitOfCoprime U hU * (ZMod.unitOfCoprime c₀ hc₀)⁻¹ : (ZMod H)ˣ) : ZMod H) := by
    unfold targetUnit
    dsimp only
    set uH : (ZMod H)ˣ := ZMod.unitOfCoprime U hU * (ZMod.unitOfCoprime c₀ hc₀)⁻¹
    set uDH : (ZMod (D / H))ˣ := (ZMod.unitOfCoprime d hcop_d_DH)⁻¹
    set eR : ZMod D ≃+* ZMod H × ZMod (D / H) :=
      (ZMod.ringEquivCongr (Nat.mul_div_cancel' hHD).symm).trans (ZMod.chineseRemainder hcop_H_DH)
    have hfst : ∀ z : ZMod D, (eR z).1 = ZMod.castHom hHD (ZMod H) z := fun z => by
      have hcomp : (RingHom.fst (ZMod H) (ZMod (D / H))).comp eR.toRingHom =
          ZMod.castHom hHD (ZMod H) := Subsingleton.elim _ _
      exact congrArg (fun φ : ZMod D →+* ZMod H => φ z) hcomp
    rw [← hfst]
    have hval : (((Units.mapEquiv (ZMod.ringEquivCongr (Nat.mul_div_cancel' hHD).symm).toMulEquiv).trans
        ((Units.mapEquiv (ZMod.chineseRemainder hcop_H_DH).toMulEquiv).trans MulEquiv.prodUnits)).symm
        (uH, uDH) : ZMod D) = eR.symm ((uH : ZMod H), (uDH : ZMod (D / H))) := rfl
    rw [hval, eR.apply_symm_apply]
  rw [h1, Units.val_mul, mul_assoc]
  have hc₀_val : (c₀ : ZMod H) = (ZMod.unitOfCoprime c₀ hc₀ : ZMod H) := (ZMod.coe_unitOfCoprime _ _).symm
  rw [hc₀_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, ZMod.coe_unitOfCoprime]

lemma targetUnit_mod_DH {loc : Finset ℕ} {H D d U c₀ : ℕ}
    (hH : 0 < H) (hD : 0 < D) (hloc_H : loc = H.primeFactors)
    (hsp : sPart loc D = H) (hd_sub : d.primeFactors ⊆ loc) (hd_pos : 0 < d)
    (hU : Nat.Coprime U H) (hc₀ : Nat.Coprime c₀ H) :
    have hHD : H ∣ D := hsp ▸ sPart_dvd loc hD.ne'
    have hDHD : D / H ∣ D := ⟨H, (Nat.mul_div_cancel' hHD).symm.trans (mul_comm _ _)⟩
    ZMod.castHom hDHD (ZMod (D / H)) (targetUnit hH hD hloc_H hsp hd_sub hd_pos hU hc₀ : ZMod D) *
      (d : ZMod (D / H)) = 1 := by
  intro hHD hDHD
  haveI : NeZero (D / H) := ⟨(Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne'⟩
  haveI : NeZero D := ⟨hD.ne'⟩
  have hcop_H_DH : Nat.Coprime H (D / H) := by
    refine Nat.coprime_of_dvd fun p hp hpH hpDH => ?_
    have hp_loc : p ∈ loc := hloc_H ▸ Nat.mem_primeFactors.mpr ⟨hp, hpH, hH.ne'⟩
    have hmul : H * (D / H) = D := Nat.mul_div_cancel' hHD
    have hfac := congrArg (fun n => n.factorization p) hmul
    rw [Nat.factorization_mul hH.ne' (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne',
      Finsupp.add_apply] at hfac
    have hsp_p : D.factorization p = H.factorization p := by
      rw [← sPart_factorization_eq hp_loc hp, hsp]
    have hpos_DH : 0 < (D / H).factorization p :=
      hp.factorization_pos_of_dvd (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne' hpDH
    omega
  have hcop_d_DH : Nat.Coprime d (D / H) := by
    refine Nat.coprime_of_dvd fun p hp hpd hpDH => ?_
    have hp_loc : p ∈ loc := hd_sub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_pos.ne'⟩)
    have hpH : p ∣ H := Nat.dvd_of_mem_primeFactors (hloc_H ▸ hp_loc)
    exact hp.not_dvd_one ((Nat.dvd_gcd hpH hpDH).trans (by rw [hcop_H_DH.gcd_eq_one]))
  haveI : NeZero H := ⟨hH.ne'⟩
  have h1 : ZMod.castHom hDHD (ZMod (D / H))
      (targetUnit hH hD hloc_H hsp hd_sub hd_pos hU hc₀ : ZMod D) =
      (((ZMod.unitOfCoprime d hcop_d_DH)⁻¹ : (ZMod (D / H))ˣ) : ZMod (D / H)) := by
    unfold targetUnit
    dsimp only
    set uH : (ZMod H)ˣ := ZMod.unitOfCoprime U hU * (ZMod.unitOfCoprime c₀ hc₀)⁻¹
    set uDH : (ZMod (D / H))ˣ := (ZMod.unitOfCoprime d hcop_d_DH)⁻¹
    set eR : ZMod D ≃+* ZMod H × ZMod (D / H) :=
      (ZMod.ringEquivCongr (Nat.mul_div_cancel' hHD).symm).trans (ZMod.chineseRemainder hcop_H_DH)
    have hsnd : ∀ z : ZMod D, (eR z).2 = ZMod.castHom hDHD (ZMod (D / H)) z := fun z => by
      have hcomp : (RingHom.snd (ZMod H) (ZMod (D / H))).comp eR.toRingHom =
          ZMod.castHom hDHD (ZMod (D / H)) := Subsingleton.elim _ _
      exact congrArg (fun φ : ZMod D →+* ZMod (D / H) => φ z) hcomp
    rw [← hsnd]
    have hval : (((Units.mapEquiv (ZMod.ringEquivCongr (Nat.mul_div_cancel' hHD).symm).toMulEquiv).trans
        ((Units.mapEquiv (ZMod.chineseRemainder hcop_H_DH).toMulEquiv).trans MulEquiv.prodUnits)).symm
        (uH, uDH) : ZMod D) =
        eR.symm ((uH : ZMod H), (uDH : ZMod (D / H))) := rfl
    rw [hval, eR.apply_symm_apply]
  rw [h1]
  have hd_val : (d : ZMod (D / H)) = (ZMod.unitOfCoprime d hcop_d_DH : ZMod (D / H)) :=
    (ZMod.coe_unitOfCoprime _ _).symm
  rw [hd_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Natural integer `Y_all` coprime to `Nat.lcm M D₀` agreeing with `targetUnit` modulo BOTH
`M` and `D₀` simultaneously (used for coset transfer in Section 8.3). -/
lemma exists_common_target_lift {loc : Finset ℕ} {H M D₀ d U c₀ : ℕ}
    (hH : 0 < H) (hM : 0 < M) (hD₀ : 0 < D₀) (hloc_H : loc = H.primeFactors)
    (hsp_M : sPart loc M = H) (hsp_D₀ : sPart loc D₀ = H)
    (hd_sub : d.primeFactors ⊆ loc) (hd_pos : 0 < d)
    (hU : Nat.Coprime U H) (hc₀ : Nat.Coprime c₀ H) :
    ∃ Y_all : ℕ, Nat.Coprime Y_all (Nat.lcm M D₀) ∧
      (Y_all : ZMod M) = (targetUnit hH hM hloc_H hsp_M hd_sub hd_pos hU hc₀ : ZMod M) ∧
      (Y_all : ZMod D₀) = (targetUnit hH hD₀ hloc_H hsp_D₀ hd_sub hd_pos hU hc₀ : ZMod D₀) := by
  set K := Nat.lcm M D₀
  have hK : 0 < K := Nat.lcm_pos hM hD₀
  have hsp_K : sPart loc K = H := by
    have hHM : H ∣ M := hsp_M ▸ sPart_dvd loc hM.ne'
    have hHD₀ : H ∣ D₀ := hsp_D₀ ▸ sPart_dvd loc hD₀.ne'
    have hHK : H ∣ K := hHM.trans (Nat.dvd_lcm_left M D₀)
    apply Nat.eq_of_factorization_eq (sPart_pos loc K).ne' hH.ne'
    intro ℓ
    by_cases hℓ : ℓ ∈ loc
    · have hpr : ℓ.Prime := Nat.prime_of_mem_primeFactors (hloc_H ▸ hℓ)
      rw [sPart_factorization_eq hℓ hpr, Nat.factorization_lcm hM.ne' hD₀.ne', Finsupp.sup_apply]
      have h1 : M.factorization ℓ = H.factorization ℓ := by rw [← sPart_factorization_eq hℓ hpr, hsp_M]
      have h2 : D₀.factorization ℓ = H.factorization ℓ := by rw [← sPart_factorization_eq hℓ hpr, hsp_D₀]
      rw [h1, h2, max_self]
    · rw [sPart_factorization_eq_zero hℓ]
      by_cases hpr : ℓ.Prime
      · exact (Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hℓ (hloc_H ▸ Nat.mem_primeFactors.mpr ⟨hpr, hd, hH.ne'⟩)).symm
      · exact (Nat.factorization_eq_zero_of_not_prime H hpr).symm
  haveI : NeZero K := ⟨hK.ne'⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : NeZero D₀ := ⟨hD₀.ne'⟩
  haveI : NeZero H := ⟨hH.ne'⟩
  let uK := targetUnit hH hK hloc_H hsp_K hd_sub hd_pos hU hc₀
  let Y_all : ℕ := (uK : ZMod K).val
  have hY_cast : (Y_all : ZMod K) = (uK : ZMod K) := ZMod.natCast_zmod_val _
  have hY_cop : Nat.Coprime Y_all K := (ZMod.isUnit_iff_coprime Y_all K).mp (hY_cast ▸ uK.isUnit)
  -- Helper: any divisor D of K with sPart loc D = H receives uK ↦ targetUnit D
  have hred : ∀ {D : ℕ} (hD : 0 < D) (hsp_D : sPart loc D = H) (hDK : D ∣ K),
      (Y_all : ZMod D) = (targetUnit hH hD hloc_H hsp_D hd_sub hd_pos hU hc₀ : ZMod D) := by
    intro D hD hsp_D hDK
    have hHD : H ∣ D := hsp_D ▸ sPart_dvd loc hD.ne'
    have hDHD : D / H ∣ D := ⟨H, (Nat.mul_div_cancel' hHD).symm.trans (mul_comm _ _)⟩
    have hHK : H ∣ K := hHD.trans hDK
    have hKHK : K / H ∣ K := ⟨H, (Nat.mul_div_cancel' hHK).symm.trans (mul_comm _ _)⟩
    have hDH_KH : D / H ∣ K / H := Nat.div_dvd_div hHD hDK
    have hcop_H_DH : Nat.Coprime H (D / H) := by
      refine Nat.coprime_of_dvd fun p hp hpH hpDH => ?_
      have hp_loc : p ∈ loc := hloc_H ▸ Nat.mem_primeFactors.mpr ⟨hp, hpH, hH.ne'⟩
      have hfac := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hHD)
      rw [Nat.factorization_mul hH.ne' (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne',
        Finsupp.add_apply] at hfac
      have hsp_p : D.factorization p = H.factorization p := by rw [← sPart_factorization_eq hp_loc hp, hsp_D]
      have hpos_DH : 0 < (D / H).factorization p :=
        hp.factorization_pos_of_dvd (Nat.div_pos (Nat.le_of_dvd hD hHD) hH).ne' hpDH
      omega
    have hcop_d_DH : Nat.Coprime d (D / H) := by
      refine Nat.coprime_of_dvd fun p hp hpd hpDH => ?_
      have hp_loc : p ∈ loc := hd_sub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_pos.ne'⟩)
      have hpH : p ∣ H := Nat.dvd_of_mem_primeFactors (hloc_H ▸ hp_loc)
      exact hp.not_dvd_one ((Nat.dvd_gcd hpH hpDH).trans (by rw [hcop_H_DH.gcd_eq_one]))
    let eR : ZMod D ≃+* ZMod H × ZMod (D / H) :=
      (ZMod.ringEquivCongr (Nat.mul_div_cancel' hHD).symm).trans (ZMod.chineseRemainder hcop_H_DH)
    apply eR.injective
    apply Prod.ext
    · -- First component: mod H
      have hfst : ∀ z : ZMod D, (eR z).1 = ZMod.castHom hHD (ZMod H) z := fun z => by
        have hcomp : (RingHom.fst (ZMod H) (ZMod (D / H))).comp eR.toRingHom =
            ZMod.castHom hHD (ZMod H) := Subsingleton.elim _ _
        exact congrArg (fun φ : ZMod D →+* ZMod H => φ z) hcomp
      rw [hfst, hfst]
      have hc₀_u : IsUnit (c₀ : ZMod H) := (ZMod.isUnit_iff_coprime c₀ H).mpr hc₀
      apply hc₀_u.mul_right_cancel
      rw [targetUnit_mod_H hH hD hloc_H hsp_D hd_sub hd_pos hU hc₀]
      have hcast1 : ZMod.castHom hHD (ZMod H) (Y_all : ZMod D) =
          ZMod.castHom hHK (ZMod H) (uK : ZMod K) := by
        rw [← hY_cast, map_natCast, map_natCast]
      rw [hcast1]
      exact targetUnit_mod_H hH hK hloc_H hsp_K hd_sub hd_pos hU hc₀
    · -- Second component: mod D / H
      have hsnd : ∀ z : ZMod D, (eR z).2 = ZMod.castHom hDHD (ZMod (D / H)) z := fun z => by
        have hcomp : (RingHom.snd (ZMod H) (ZMod (D / H))).comp eR.toRingHom =
            ZMod.castHom hDHD (ZMod (D / H)) := Subsingleton.elim _ _
        exact congrArg (fun φ : ZMod D →+* ZMod (D / H) => φ z) hcomp
      rw [hsnd, hsnd]
      have hd_u : IsUnit (d : ZMod (D / H)) := (ZMod.isUnit_iff_coprime d (D / H)).mpr hcop_d_DH
      apply hd_u.mul_right_cancel
      rw [targetUnit_mod_DH hH hD hloc_H hsp_D hd_sub hd_pos hU hc₀]
      have hcast2 : ZMod.castHom hDHD (ZMod (D / H)) (Y_all : ZMod D) =
          ZMod.castHom hDH_KH (ZMod (D / H)) (ZMod.castHom hKHK (ZMod (K / H)) (uK : ZMod K)) := by
        rw [← hY_cast, map_natCast, map_natCast, map_natCast]
      rw [hcast2, ← map_natCast (ZMod.castHom hDH_KH (ZMod (D / H))) d, ← map_mul,
        targetUnit_mod_DH hH hK hloc_H hsp_K hd_sub hd_pos hU hc₀, map_one]
  exact ⟨Y_all, hY_cop, hred hM hsp_M (Nat.dvd_lcm_left M D₀), hred hD₀ hsp_D₀ (Nat.dvd_lcm_right M D₀)⟩

/-- Packaged output of Section 8.1 (`preModulus_group`): pre-modulus `D₀`, small character
subgroup `J ≤ DirichletCharacter ℂ D₀` containing all twists mod `L` and mod `B`, and
anchor prime `p_* ∈ P_rem` coprime to `D₀` carrying the coset transfer to ANY permissible `M`. -/
structure PreModulusData (x γ τ : ℝ) (L B H Q_max : ℕ) (P_rem : Finset ℕ) where
  D₀ : ℕ
  l_max : ℕ
  hD₀_pos : 0 < D₀
  hL_dvd : L ∣ D₀
  hB_dvd : B ∣ D₀
  hH_dvd : H ∣ D₀
  hsPart_eq : sPart B.primeFactors D₀ = H
  hD₀_log : Real.log (D₀ : ℝ) ≤ Real.log (L : ℝ) + Real.log (H : ℝ) + (l_max : ℝ) * x ^ (5 * γ / 4)
  J : Subgroup (DirichletCharacter ℂ D₀)
  hJ_L : ∀ ψ : DirichletCharacter ℂ L, ψ.changeLevel hL_dvd ∈ J
  hJ_B : ∀ η : DirichletCharacter ℂ B, η.changeLevel hB_dvd ∈ J
  hJ_card : Fintype.card J ≤ L.totient * B.totient * (max 1 l_max) ^ l_max
  p_star : ℕ
  hp_star_mem : p_star ∈ P_rem
  hp_star_cop : Nat.Coprime p_star D₀
  /-- Coset-transfer property: for ANY permissible modulus `M ≤ Q_max` with `L ∣ M`,
  `sPart loc M = H`, and ANY `χ` mod `M` constant on `S ⊆ P_rem` of size `≥ (1 - x^(-τ)) |P_rem|`
  with `p_circ ∈ S`, there exists `ξ ∈ J` such that `ξ(p_star) = χ(p_circ)` and
  `χ(n) = ξ(n)` for all `n` coprime to `Nat.lcm M D₀`! -/
  htransfer : ∀ (M : ℕ) [NeZero M], 1 ≤ M → M ≤ Q_max → L ∣ M →
    sPart B.primeFactors M = H →
    ∀ (S : Finset ℕ), S ⊆ P_rem → (1 - x ^ (-τ)) * (P_rem.card : ℝ) ≤ (S.card : ℝ) →
    ∀ p_circ ∈ S, Nat.Coprime p_circ M →
    ∀ χ : DirichletCharacter ℂ M, (∀ p ∈ S, χ (p : ZMod M) = χ (p_circ : ZMod M)) →
      ∃ ξ : DirichletCharacter ℂ D₀, ξ ∈ J ∧
        ξ (p_star : ZMod D₀) = χ (p_circ : ZMod M) ∧
        ∀ n : ℕ, Nat.Coprime n (Nat.lcm M D₀) → χ (n : ZMod M) = ξ (n : ZMod D₀)

/-- Helper: given a maximal pairwise-inequivalent family `(q_rep, χ_rep)` in `IsPreChar`,
builds the generated subgroup `J ≤ DirichletCharacter ℂ D₀` and bounds its cardinality by
`φ(L) * φ(B) * (max 1 l_max) ^ l_max`. -/
private lemma build_preModulus_subgroup
    {P_rem loc : Finset ℕ} {L B H Q_max l_max D₀ : ℕ} {x τ : ℝ}
    [NeZero L] [NeZero B] [NeZero D₀]
    (hL_dvd : L ∣ D₀) (hB_dvd : B ∣ D₀)
    (q_rep : Fin l_max → ℕ) [∀ i, NeZero (q_rep i)]
    (hq_dvd : ∀ i, q_rep i ∣ D₀)
    (χ_rep : ∀ i, DirichletCharacter ℂ (q_rep i))
    (hrep_pre : ∀ i, IsPreChar P_rem loc H Q_max x τ (q_rep i) (χ_rep i))
    (hmax : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      IsPreChar P_rem loc H Q_max x τ q χ → ∃ i : Fin l_max, CharEquivMod L χ (χ_rep i)) :
    let J_L : Set (DirichletCharacter ℂ D₀) := Set.range (DirichletCharacter.changeLevel hL_dvd)
    let J_B : Set (DirichletCharacter ℂ D₀) := Set.range (DirichletCharacter.changeLevel hB_dvd)
    let gens : Set (DirichletCharacter ℂ D₀) :=
      J_L ∪ J_B ∪ Set.range (fun i : Fin l_max => (χ_rep i).changeLevel (hq_dvd i))
    let J : Subgroup (DirichletCharacter ℂ D₀) := Subgroup.closure gens
    (∀ ψ : DirichletCharacter ℂ L, ψ.changeLevel hL_dvd ∈ J) ∧
    (∀ η : DirichletCharacter ℂ B, η.changeLevel hB_dvd ∈ J) ∧
    (∀ i : Fin l_max, (χ_rep i).changeLevel (hq_dvd i) ∈ J) ∧
    Fintype.card J ≤ L.totient * B.totient * (max 1 l_max) ^ l_max := by
  intro J_L J_B gens J
  have hJL : ∀ ψ : DirichletCharacter ℂ L, ψ.changeLevel hL_dvd ∈ J := fun ψ =>
    Subgroup.subset_closure (Or.inl (Or.inl ⟨ψ, rfl⟩))
  have hJB : ∀ η : DirichletCharacter ℂ B, η.changeLevel hB_dvd ∈ J := fun η =>
    Subgroup.subset_closure (Or.inl (Or.inr ⟨η, rfl⟩))
  have hgi : ∀ i : Fin l_max, (χ_rep i).changeLevel (hq_dvd i) ∈ J := fun i =>
    Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  refine ⟨hJL, hJB, hgi, ?_⟩
  -- For each i : Fin l_max, show ((χ_rep i).changeLevel)^(d i) ∈ J_L for some 1 ≤ d i ≤ l_max!
  have hord : ∀ i : Fin l_max, ∃ d : ℕ, 1 ≤ d ∧ d ≤ l_max ∧
      ∃ ψ : DirichletCharacter ℂ L, ((χ_rep i).changeLevel (hq_dvd i)) ^ d = ψ.changeLevel hL_dvd := by
    intro i
    have hl_pos : 0 < l_max := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at i; exact i.elim0)
    -- Every positive power (χ_rep i)^(r + 1) lies in IsPreChar!
    have hpow_pre : ∀ r : Fin (l_max + 1), IsPreChar P_rem loc H Q_max x τ (q_rep i) ((χ_rep i) ^ (r.1 + 1)) := by
      intro r
      obtain ⟨hq1, hq2, hq3, z, hz_norm, hcard⟩ := hrep_pre i
      refine ⟨hq1, hq2, hq3, z ^ (r.1 + 1), by rw [norm_pow, hz_norm, one_pow], hcard.trans ?_⟩
      refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
      obtain ⟨hpP, hpz⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
      have hu : IsUnit (p : ZMod (q_rep i)) := by
        by_contra hnu
        rw [MulChar.map_nonunit (χ_rep i) hnu] at hpz
        rw [← hpz, norm_zero] at hz_norm; norm_num at hz_norm
      rw [dirichlet_pow_apply (χ_rep i) (r.1 + 1) hu, hpz]
    let cls : Fin (l_max + 1) → Fin l_max := fun r => (hmax (q_rep i) ((χ_rep i) ^ (r.1 + 1)) (hpow_pre r)).choose
    have hcls : ∀ r, CharEquivMod L ((χ_rep i) ^ (r.1 + 1)) (χ_rep (cls r)) :=
      fun r => (hmax (q_rep i) ((χ_rep i) ^ (r.1 + 1)) (hpow_pre r)).choose_spec
    have hnot_inj : ¬ Function.Injective cls := fun hinj => by
      have := Fintype.card_le_of_injective cls hinj
      simp at this
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨r₁, r₂, hEq, hne⟩ := hnot_inj
    -- WLOG r₁ < r₂
    have hex_pair : ∃ a b : Fin (l_max + 1), a.1 < b.1 ∧ cls a = cls b := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨r₁, r₂, hlt, hEq⟩
      · exact ⟨r₂, r₁, hgt, hEq.symm⟩
    obtain ⟨a, b, hab, hcab⟩ := hex_pair
    have heq_ab : CharEquivMod L ((χ_rep i) ^ (b.1 + 1)) ((χ_rep i) ^ (a.1 + 1)) :=
      charEquivMod_trans (hcab ▸ hcls b) (charEquivMod_symm (hcls a))
    have hD₀_pos : 0 < D₀ := NeZero.pos D₀
    obtain ⟨ψ, hψ⟩ := (charEquivMod_iff_forall_coprime hD₀_pos (hq_dvd i) (hq_dvd i) hL_dvd _ _).mp heq_ab
    refine ⟨b.1 - a.1, by omega, by omega, ψ, ?_⟩
    ext u
    let n : ℕ := (u : ZMod D₀).val
    have hu_eq : (u : ZMod D₀) = (n : ZMod D₀) := (ZMod.natCast_zmod_val _).symm
    have hn_cop : Nat.Coprime n D₀ := (ZMod.isUnit_iff_coprime n D₀).mp (hu_eq ▸ u.isUnit)
    have hn_int : IsCoprime (n : ℤ) D₀ := Nat.isCoprime_iff_coprime.mpr hn_cop
    rw [hu_eq, dirichlet_pow_apply _ _ (hu_eq ▸ u.isUnit)]
    have hch1 : ((χ_rep i).changeLevel (hq_dvd i)) (n : ZMod D₀) = χ_rep i (n : ZMod (q_rep i)) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ_rep i) (hq_dvd i) hn_int
    have hchL : (ψ.changeLevel hL_dvd) (n : ZMod D₀) = ψ (n : ZMod L) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hL_dvd hn_int
    rw [hch1, hchL]
    have hn_q : IsUnit (n : ZMod (q_rep i)) := (ZMod.isUnit_iff_coprime n (q_rep i)).mpr (hn_cop.coprime_dvd_right (hq_dvd i))
    have hrel := hψ n hn_cop
    rw [dirichlet_pow_apply _ _ hn_q, dirichlet_pow_apply _ _ hn_q] at hrel
    have hne0 : (χ_rep i (n : ZMod (q_rep i))) ^ (a.1 + 1) ≠ 0 := by
      apply pow_ne_zero
      intro h0
      have h1 := dirichlet_norm_eq_one_of_isUnit (χ_rep i) hn_q
      rw [h0, norm_zero] at h1; norm_num at h1
    apply mul_right_cancel₀ hne0
    rw [← pow_add, show b.1 - a.1 + (a.1 + 1) = b.1 + 1 by omega, hrel, mul_comm]
  -- Parametrize every element of J by (ψ mod L, η mod B, e : Fin l_max → Fin (max 1 l_max))
  let d_ord : Fin l_max → ℕ := fun i => (hord i).choose
  have hd_spec : ∀ i, 1 ≤ d_ord i ∧ d_ord i ≤ l_max ∧
      ∃ ψ : DirichletCharacter ℂ L, ((χ_rep i).changeLevel (hq_dvd i)) ^ (d_ord i) = ψ.changeLevel hL_dvd :=
    fun i => (hord i).choose_spec
  let ψ_ord : Fin l_max → DirichletCharacter ℂ L := fun i => (hd_spec i).2.2.choose
  have hψ_ord : ∀ i, ((χ_rep i).changeLevel (hq_dvd i)) ^ (d_ord i) = (ψ_ord i).changeLevel hL_dvd :=
    fun i => (hd_spec i).2.2.choose_spec
  let Param := DirichletCharacter ℂ L × DirichletCharacter ℂ B × (Fin l_max → Fin (max 1 l_max))
  let evalP : Param → DirichletCharacter ℂ D₀ := fun ⟨ψ, η, e⟩ =>
    ψ.changeLevel hL_dvd * η.changeLevel hB_dvd *
      ∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (e i).1
  -- Show Set.range evalP is closed under 1 and multiplication, hence forms a subgroup containing gens!
  have h1_mem : (1 : DirichletCharacter ℂ D₀) ∈ Set.range evalP := by
    refine ⟨⟨1, 1, fun _ => ⟨0, by omega⟩⟩, ?_⟩
    simp [evalP]
  have hmul_mem : ∀ x y : DirichletCharacter ℂ D₀, x ∈ Set.range evalP → y ∈ Set.range evalP →
      x * y ∈ Set.range evalP := by
    rintro _ _ ⟨⟨ψ₁, η₁, e₁⟩, rfl⟩ ⟨⟨ψ₂, η₂, e₂⟩, rfl⟩
    let q_fn : Fin l_max → ℕ := fun i => ((e₁ i).1 + (e₂ i).1) / d_ord i
    let r_fn : Fin l_max → Fin (max 1 l_max) := fun i =>
      ⟨((e₁ i).1 + (e₂ i).1) % d_ord i,
        lt_of_lt_of_le (Nat.mod_lt _ (by have := (hd_spec i).1; omega))
          ((hd_spec i).2.1.trans (le_max_right _ _))⟩
    refine ⟨⟨ψ₁ * ψ₂ * ∏ i : Fin l_max, (ψ_ord i) ^ (q_fn i), η₁ * η₂, r_fn⟩, ?_⟩
    dsimp only [evalP]
    rw [map_mul, map_mul, map_mul, map_prod]
    have hprod_split :
        (∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (e₁ i).1) *
          (∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (e₂ i).1) =
        (∏ i : Fin l_max, ((ψ_ord i) ^ (q_fn i)).changeLevel hL_dvd) *
          (∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (r_fn i).1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, map_pow, ← hψ_ord i, ← pow_mul, ← pow_add,
        show d_ord i * q_fn i + (r_fn i).1 = (e₁ i).1 + (e₂ i).1 from Nat.div_add_mod _ _]
    calc (ψ₁.changeLevel hL_dvd * ψ₂.changeLevel hL_dvd *
            ∏ i : Fin l_max, ((ψ_ord i) ^ q_fn i).changeLevel hL_dvd) *
          (η₁.changeLevel hB_dvd * η₂.changeLevel hB_dvd) *
          ∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (r_fn i).1
        = (ψ₁.changeLevel hL_dvd * ψ₂.changeLevel hL_dvd) *
          (η₁.changeLevel hB_dvd * η₂.changeLevel hB_dvd) *
          ((∏ i : Fin l_max, ((ψ_ord i) ^ q_fn i).changeLevel hL_dvd) *
            ∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (r_fn i).1) := by ac_rfl
      _ = (ψ₁.changeLevel hL_dvd * ψ₂.changeLevel hL_dvd) *
          (η₁.changeLevel hB_dvd * η₂.changeLevel hB_dvd) *
          ((∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (e₁ i).1) *
            ∏ i : Fin l_max, ((χ_rep i).changeLevel (hq_dvd i)) ^ (e₂ i).1) := by rw [← hprod_split]
      _ = _ := by ac_rfl
  let S_sub : Submonoid (DirichletCharacter ℂ D₀) :=
    { carrier := Set.range evalP
      mul_mem' := fun hx hy => hmul_mem _ _ hx hy
      one_mem' := h1_mem }
  let K_sub : Subgroup (DirichletCharacter ℂ D₀) :=
    { S_sub with
      inv_mem' := fun {x} hx => by
        -- In a finite group, x⁻¹ = x^(orderOf x - 1) ∈ S_sub!
        have hord_pos : 0 < orderOf x := orderOf_pos x
        have hpow_eq : x⁻¹ = x ^ (orderOf x - 1) := by
          apply mul_left_cancel (a := x)
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
        rw [hpow_eq]
        exact S_sub.pow_mem hx _ }
  have hJ_le_K : J ≤ K_sub := by
    refine (Subgroup.closure_le K_sub).mpr ?_
    rintro x ((⟨ψ, rfl⟩ | ⟨η, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨⟨ψ, 1, fun _ => ⟨0, by omega⟩⟩, ?_⟩; simp [evalP]
    · refine ⟨⟨1, η, fun _ => ⟨0, by omega⟩⟩, ?_⟩; simp [evalP]
    · by_cases hl1 : l_max = 1
      · -- d_ord i = 1, so (χ_rep i).changeLevel = (ψ_ord i).changeLevel!
        have hd1 : d_ord i = 1 := by have := (hd_spec i).1; have := (hd_spec i).2.1; omega
        have heq : (χ_rep i).changeLevel (hq_dvd i) = (ψ_ord i).changeLevel hL_dvd := by
          simpa [hd1] using hψ_ord i
        refine ⟨⟨ψ_ord i, 1, fun _ => ⟨0, by omega⟩⟩, ?_⟩; simp [evalP, heq]
      · have hl2 : 2 ≤ l_max := by have := i.2; omega
        refine ⟨⟨1, 1, fun j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩⟩, ?_⟩
        simp only [evalP, map_one, one_mul]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
  have hcard_J_le : Fintype.card J ≤ Fintype.card Param := by
    have hsub : (Finset.univ.filter (fun χ : DirichletCharacter ℂ D₀ => χ ∈ J)) ⊆
        Finset.univ.image evalP := fun χ hχ => by
      obtain ⟨p, hp⟩ := hJ_le_K (Finset.mem_filter.mp hχ).2
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩
    calc Fintype.card J
        = (Finset.univ.filter (fun χ : DirichletCharacter ℂ D₀ => χ ∈ J)).card := by
            rw [Fintype.card_subtype]
      _ ≤ (Finset.univ.image evalP).card := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card Param := Finset.card_univ
  have hcard_Param : Fintype.card Param = L.totient * B.totient * (max 1 l_max) ^ l_max := by
    have hcard_dir : ∀ (m : ℕ) [NeZero m], Fintype.card (DirichletCharacter ℂ m) = m.totient := fun m _ => by
      simpa [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
    dsimp only [Param]
    rw [Fintype.card_prod, Fintype.card_prod, hcard_dir L, hcard_dir B, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, mul_assoc]
  exact hcard_J_le.trans_eq hcard_Param

/-- **Section 8.1 (`preModulus_group`)**: given `P_rem` with `|P_rem| ≥ x^(1 - δ) / L`
(`δ = γ / 100`, `τ = γ / 20`, `γ < 1 / 400000`), constructs `PreModulusData` with
`l_max ≤ ⌊32 x^δ⌋₊`, `D₀`, subgroup `J`, and anchor prime `p_* ∈ P_rem` satisfying
coset transfer to ANY permissible modulus `M ≤ ⌊exp(x^(5γ/4))⌋₊` with `sPart loc M = H`. -/
theorem preModulus_group
    (hChar : HasDirichletCharBound)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 400000) :
    let δ : ℝ := γ / 100
    let τ : ℝ := γ / 20
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let Q_max := ⌊Real.exp (x ^ (5 * γ / 4))⌋₊
        ∀ L t B H : ℕ, 0 < L → (L : ℝ) ≤ x ^ (1 / 7 : ℝ) → Nat.Coprime t L →
          0 < B → 0 < H → B ∣ H → B.primeFactors = H.primeFactors →
          Nat.Coprime L B → Real.log (H : ℝ) ≤ 2 * x ^ γ →
          ∀ P_rem : Finset ℕ,
            (∀ p ∈ P_rem, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L]) →
            x ^ (1 - δ) / (L : ℝ) ≤ (P_rem.card : ℝ) →
            ∃ pm : PreModulusData x γ τ L B H Q_max P_rem,
              pm.l_max ≤ ⌊32 * x ^ δ⌋₊ := by
  intro δ τ
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [hγ0]
  have hτ0 : 0 < τ := by dsimp only [τ]; linarith only [hγ0]
  obtain ⟨x₁, hx₁, hlem51⟩ := lem_means_second_moment hChar hγ0 hγ_small hδ0 (by dsimp only [δ]; linarith only [hγ_small])
  -- Choose x₀ so that x^(-τ) ≤ 1/16, 32 x^δ * x^(-τ) ≤ 1/4, and 200 x^(5γ/4 + δ) ≤ x^(1 - δ - 1/7) / 4
  let x₀ : ℝ := max (max x₁ 100) (max ((2000 : ℝ) ^ (1 / (τ - δ))) ((2000 : ℝ) ^ (1 / (1 / 2 : ℝ))))
  refine ⟨x₀, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro x hx Q_max L t B H hL hL_le htL hB hH hBH hloc_eq hLB hH_log P_rem hP_mem hP_card
  have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  haveI : NeZero L := ⟨hL.ne'⟩
  haveI : NeZero B := ⟨hB.ne'⟩
  haveI : NeZero H := ⟨hH.ne'⟩
  have hτδ_pos : 0 < τ - δ := by dsimp only [τ, δ]; linarith only [hγ0]
  have hx_τδ : (2000 : ℝ) ≤ x ^ (τ - δ) := by
    have h1 : (2000 : ℝ) ^ (1 / (τ - δ)) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    calc (2000 : ℝ) = ((2000 : ℝ) ^ (1 / (τ - δ))) ^ (τ - δ) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτδ_pos.ne', Real.rpow_one]
      _ ≤ x ^ (τ - δ) := Real.rpow_le_rpow (by positivity) h1 hτδ_pos.le
  have hxτ_le : x ^ (-τ) ≤ 1 / 2000 := by
    rw [Real.rpow_neg hxpos.le]
    have h1 : (2000 : ℝ) ≤ x ^ τ := hx_τδ.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hδ0]))
    exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hP_pos : (0 : ℝ) < (P_rem.card : ℝ) :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hxpos _) (Nat.cast_pos.mpr hL)) hP_card
  have hP_ne : P_rem.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hP_pos)
  set loc := B.primeFactors
  -- Every pairwise inequivalent tuple in IsPreChar has length ≤ ⌊32 x^δ⌋₊!
  have hbd_l : ∀ (l : ℕ) (q : Fin l → ℕ) (χ : ∀ i, DirichletCharacter ℂ (q i)),
      (∀ i, IsPreChar P_rem loc H Q_max x τ (q i) (χ i)) →
      (∀ i j : Fin l, i ≠ j → ¬ CharEquivMod L (χ i) (χ j)) →
      l ≤ ⌊32 * x ^ δ⌋₊ := by
    intro l q χ hpre hineq
    have hq_pos : ∀ i, 0 < q i := fun i => (hpre i).1
    haveI : ∀ i, NeZero (q i) := fun i => ⟨(hq_pos i).ne'⟩
    have hq_log : ∀ i, Real.log (q i : ℝ) ≤ x ^ (5 * γ / 4) := fun i => by
      have h1 : (q i : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast (hpre i).2.1
      have h2 : (Q_max : ℝ) ≤ Real.exp (x ^ (5 * γ / 4)) := Nat.floor_le (Real.exp_pos _).le
      calc Real.log (q i : ℝ) ≤ Real.log (Real.exp (x ^ (5 * γ / 4))) :=
            Real.log_le_log (Nat.cast_pos.mpr (hq_pos i)) (h1.trans h2)
        _ = x ^ (5 * γ / 4) := Real.log_exp _
    have hP_half : x ^ (1 - δ) / (2 * (L : ℝ)) ≤ (P_rem.card : ℝ) := by
      have h1 : x ^ (1 - δ) / (2 * (L : ℝ)) = (x ^ (1 - δ) / (L : ℝ)) / 2 := by ring
      have h2 : (0 : ℝ) ≤ x ^ (1 - δ) / (L : ℝ) := by positivity
      linarith only [hP_card, h1, h2]
    have hl_real := hlem51 x hx1 L t hL hL_le htL P_rem hP_mem hP_half l q hq_pos hq_log χ hineq
      (fun i => charMean_ge_half_of_isPreChar hP_ne (hxτ_le.trans (by norm_num)) (hpre i))
    exact Nat.le_floor hl_real
  -- Choose a MAXIMAL pairwise-inequivalent tuple (q_rep, χ_rep) in IsPreChar!
  let HasTuple : ℕ → Prop := fun l =>
    ∃ (q : Fin l → ℕ) (χ : ∀ i, DirichletCharacter ℂ (q i)),
      (∀ i, IsPreChar P_rem loc H Q_max x τ (q i) (χ i)) ∧
      (∀ i j : Fin l, i ≠ j → ¬ CharEquivMod L (χ i) (χ j))
  let validLs : Finset ℕ := (Finset.range (⌊32 * x ^ δ⌋₊ + 1)).filter HasTuple
  have h0_mem : 0 ∈ validLs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨l_max, hl_mem, hl_max⟩ := validLs.exists_max_image id ⟨0, h0_mem⟩
  have hl_le : l_max ≤ ⌊32 * x ^ δ⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
  obtain ⟨q_rep, χ_rep, hrep_pre, hrep_ineq⟩ := (Finset.mem_filter.mp hl_mem).2
  have hq_pos : ∀ i, 0 < q_rep i := fun i => (hrep_pre i).1
  haveI : ∀ i, NeZero (q_rep i) := fun i => ⟨(hq_pos i).ne'⟩
  -- Maximality: every IsPreChar character is CharEquivMod L to some χ_rep i!
  have hmax : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      IsPreChar P_rem loc H Q_max x τ q χ → ∃ i : Fin l_max, CharEquivMod L χ (χ_rep i) := by
    intro q _ χ hpre
    by_contra hnone; push Not at hnone
    -- Append (q, χ) via a sigma-pair to avoid dependent-type casts!
    let pair' : Fin (l_max + 1) → Σ m : ℕ, DirichletCharacter ℂ m :=
      Fin.lastCases ⟨q, χ⟩ (fun i => ⟨q_rep i, χ_rep i⟩)
    let q' : Fin (l_max + 1) → ℕ := fun i => (pair' i).1
    let χ' : ∀ i : Fin (l_max + 1), DirichletCharacter ℂ (q' i) := fun i => (pair' i).2
    have hpre' : ∀ i : Fin (l_max + 1), IsPreChar P_rem loc H Q_max x τ (q' i) (χ' i) :=
      Fin.lastCases
        (by dsimp only [q', χ', pair']; rw [Fin.lastCases_last]; exact hpre)
        (fun i => by dsimp only [q', χ', pair']; rw [Fin.lastCases_castSucc]; exact hrep_pre i)
    have hineq' : ∀ i j : Fin (l_max + 1), i ≠ j → ¬ CharEquivMod L (χ' i) (χ' j) := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j
        refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        dsimp only [q', χ', pair']; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hnone j'
      · intro i' j
        refine Fin.lastCases (fun _ heq => ?_) (fun j' hij' => ?_) j
        · dsimp only [q', χ', pair'] at heq; rw [Fin.lastCases_castSucc, Fin.lastCases_last] at heq
          exact hnone i' (charEquivMod_symm heq)
        · have hne' : i' ≠ j' := fun h => hij' (by rw [h])
          dsimp only [q', χ', pair']; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact hrep_ineq i' j' hne'
    have hle_succ : l_max + 1 ≤ ⌊32 * x ^ δ⌋₊ := hbd_l (l_max + 1) q' χ' hpre' hineq'
    have hmem_succ : l_max + 1 ∈ validLs :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨q', χ', hpre', hineq'⟩⟩
    have hcontra := hl_max (l_max + 1) hmem_succ
    dsimp only [id] at hcontra; omega
  -- Define D₀ = lcm(L, lcm(H, lcm_i q_rep i))
  set Q_lcm : ℕ := Finset.univ.lcm q_rep
  have hQlcm_pos : 0 < Q_lcm := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨i, _, hi0⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (hq_pos i).ne' hi0
  set D₀ : ℕ := Nat.lcm L (Nat.lcm H Q_lcm)
  have hD₀_pos : 0 < D₀ := Nat.lcm_pos hL (Nat.lcm_pos hH hQlcm_pos)
  haveI : NeZero D₀ := ⟨hD₀_pos.ne'⟩
  have hL_dvd : L ∣ D₀ := Nat.dvd_lcm_left _ _
  have hH_dvd : H ∣ D₀ := (Nat.dvd_lcm_left H Q_lcm).trans (Nat.dvd_lcm_right L _)
  have hB_dvd : B ∣ D₀ := hBH.trans hH_dvd
  have hq_dvd : ∀ i : Fin l_max, q_rep i ∣ D₀ := fun i =>
    ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right H Q_lcm)).trans (Nat.dvd_lcm_right L _)
  -- Verify sPart loc D₀ = H
  have hsPart_D₀ : sPart loc D₀ = H := by
    apply Nat.eq_of_factorization_eq (sPart_pos loc D₀).ne' hH.ne'
    intro ℓ
    by_cases hℓ : ℓ ∈ loc
    · have hpr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      rw [sPart_factorization_eq hℓ hpr]
      have hL_0 : L.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hpr.not_dvd_one ((Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hℓ)).trans (by rw [hLB.gcd_eq_one]))
      have hQ_le : Q_lcm.factorization ℓ ≤ H.factorization ℓ := by
        -- Prove by finset induction: Q_lcm ∣ ∏ or lcm_dvd! Actually:
        by_contra hgt; push Not at hgt
        have hpow : ℓ ^ (H.factorization ℓ + 1) ∣ Q_lcm :=
          (hpr.pow_dvd_iff_le_factorization hQlcm_pos.ne').mpr hgt
        -- For every i, q_rep i has factorization ≤ H.factorization ℓ, so Q_lcm does too:
        have hnot : ¬ ℓ ^ (H.factorization ℓ + 1) ∣ Q_lcm := by
          -- Compute Q_lcm.factorization ℓ ≤ sup_i (q_rep i).factorization ℓ via Finset.lcm_dvd!
          have hle_i : ∀ i : Fin l_max, (q_rep i).factorization ℓ ≤ H.factorization ℓ := fun i =>
            ((sPart_dvd_iff hH.ne').mp (hrep_pre i).2.2.1) ℓ hℓ hpr
          have hcop_pow : ∀ (s : Finset (Fin l_max)),
              (s.lcm q_rep).factorization ℓ ≤ H.factorization ℓ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.lcm_insert]
              have hs_ne : s.lcm q_rep ≠ 0 := fun h0 => by
                obtain ⟨j, _, hj0⟩ := Finset.lcm_eq_zero_iff.mp h0
                exact (hq_pos j).ne' hj0
              change (Nat.lcm (q_rep a) (s.lcm q_rep)).factorization ℓ ≤ H.factorization ℓ
              rw [Nat.factorization_lcm (hq_pos a).ne' hs_ne, Finsupp.sup_apply]
              exact max_le (hle_i a) ih
          have hfin : Q_lcm.factorization ℓ ≤ H.factorization ℓ := hcop_pow Finset.univ
          omega
        exact hnot hpow
      rw [Nat.factorization_lcm hL.ne' (Nat.lcm_pos hH hQlcm_pos).ne', Finsupp.sup_apply, hL_0,
        Nat.factorization_lcm hH.ne' hQlcm_pos.ne', Finsupp.sup_apply, max_eq_left hQ_le, max_eq_right (Nat.zero_le _)]
    · rw [sPart_factorization_eq_zero hℓ]
      by_cases hpr : ℓ.Prime
      · exact (Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hℓ (hloc_eq.symm ▸ Nat.mem_primeFactors.mpr ⟨hpr, hd, hH.ne'⟩)).symm
      · exact (Nat.factorization_eq_zero_of_not_prime H hpr).symm
  -- Bound log D₀
  have hD₀_log : Real.log (D₀ : ℝ) ≤ Real.log (L : ℝ) + Real.log (H : ℝ) + (l_max : ℝ) * x ^ (5 * γ / 4) := by
    have hD₀_dvd_prod : D₀ ∣ L * H * ∏ i : Fin l_max, q_rep i := by
      refine Nat.lcm_dvd (dvd_mul_of_dvd_left (dvd_mul_right L H) _)
        (Nat.lcm_dvd (dvd_mul_of_dvd_left (dvd_mul_left H L) _) ?_)
      refine dvd_mul_of_dvd_right (Finset.lcm_dvd fun i _ => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    have hprod_pos : 0 < ∏ i : Fin l_max, q_rep i := Finset.prod_pos fun i _ => hq_pos i
    have hle : (D₀ : ℝ) ≤ (L : ℝ) * (H : ℝ) * ((∏ i : Fin l_max, q_rep i : ℕ) : ℝ) := by
      have := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hL hH) hprod_pos) hD₀_dvd_prod
      exact_mod_cast this
    have hlog_prod : Real.log ((∏ i : Fin l_max, q_rep i : ℕ) : ℝ) ≤ (l_max : ℝ) * x ^ (5 * γ / 4) := by
      rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.mpr (hq_pos i).ne']
      calc ∑ i : Fin l_max, Real.log (q_rep i : ℝ)
          ≤ ∑ _i : Fin l_max, x ^ (5 * γ / 4) := Finset.sum_le_sum fun i _ => by
            have h1 : (q_rep i : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast (hrep_pre i).2.1
            have h2 : (Q_max : ℝ) ≤ Real.exp (x ^ (5 * γ / 4)) := Nat.floor_le (Real.exp_pos _).le
            calc Real.log (q_rep i : ℝ) ≤ Real.log (Real.exp (x ^ (5 * γ / 4))) :=
                  Real.log_le_log (Nat.cast_pos.mpr (hq_pos i)) (h1.trans h2)
              _ = x ^ (5 * γ / 4) := Real.log_exp _
        _ = (l_max : ℝ) * x ^ (5 * γ / 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.log (D₀ : ℝ)
        ≤ Real.log ((L : ℝ) * (H : ℝ) * ((∏ i : Fin l_max, q_rep i : ℕ) : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr hD₀_pos) hle
      _ = Real.log (L : ℝ) + Real.log (H : ℝ) + Real.log ((∏ i : Fin l_max, q_rep i : ℕ) : ℝ) := by
          rw [Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne') (Nat.cast_ne_zero.mpr hH.ne'))
            (Nat.cast_ne_zero.mpr hprod_pos.ne'),
            Real.log_mul (Nat.cast_ne_zero.mpr hL.ne') (Nat.cast_ne_zero.mpr hH.ne')]
      _ ≤ _ := by linarith only [hlog_prod]
  -- Build J via helper `build_preModulus_subgroup`
  obtain ⟨hJ_L, hJ_B, hJ_gi, hJ_card⟩ :=
    build_preModulus_subgroup hL_dvd hB_dvd q_rep hq_dvd χ_rep hrep_pre hmax
  set J : Subgroup (DirichletCharacter ℂ D₀) := Subgroup.closure
    (Set.range (DirichletCharacter.changeLevel hL_dvd) ∪
     Set.range (DirichletCharacter.changeLevel hB_dvd) ∪
     Set.range (fun i : Fin l_max => (χ_rep i).changeLevel (hq_dvd i)))
  -- Pick frequent value z_rep i for each i : Fin l_max
  let z_rep : Fin l_max → ℂ := fun i => (hrep_pre i).2.2.2.choose
  have hz_rep : ∀ i, ‖z_rep i‖ = 1 ∧
      (1 - x ^ (-τ)) * (P_rem.card : ℝ) ≤
        ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) = z_rep i)).card : ℝ) :=
    fun i => (hrep_pre i).2.2.2.choose_spec
  -- Bound 2 log (lcm M D₀) ≤ (1/4) |P_rem| for any 1 ≤ M ≤ Q_max!
  have hlog_small_lcm : ∀ M : ℕ, 1 ≤ M → M ≤ Q_max →
      2 * Real.log ((Nat.lcm M D₀ : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (P_rem.card : ℝ) := by
    intro M hM1 hMQ
    have hM_pos : 0 < M := hM1
    have hl_leR : (l_max : ℝ) ≤ 32 * x ^ δ :=
      (Nat.cast_le.mpr hl_le).trans (Nat.floor_le (by positivity))
    have hlogM : Real.log (M : ℝ) ≤ x ^ (5 * γ / 4) := by
      have h1 : (M : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hMQ
      have h2 : (Q_max : ℝ) ≤ Real.exp (x ^ (5 * γ / 4)) := Nat.floor_le (Real.exp_pos _).le
      calc Real.log (M : ℝ) ≤ Real.log (Real.exp (x ^ (5 * γ / 4))) :=
            Real.log_le_log (Nat.cast_pos.mpr hM_pos) (h1.trans h2)
        _ = x ^ (5 * γ / 4) := Real.log_exp _
    have hlogL : Real.log (L : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
      have h1 : Real.log (L : ℝ) ≤ (1 / 7 : ℝ) * Real.log x := by
        calc Real.log (L : ℝ) ≤ Real.log (x ^ (1 / 7 : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr hL) hL_le
          _ = (1 / 7 : ℝ) * Real.log x := Real.log_rpow hxpos _
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 5 : ℝ))
      rw [Real.log_rpow hxpos] at h2
      have hpos5 : (0 : ℝ) < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hxpos _
      linarith only [h1, h2, hpos5]
    have hlog_lcm : Real.log ((Nat.lcm M D₀ : ℕ) : ℝ) ≤ Real.log (M : ℝ) + Real.log (D₀ : ℝ) := by
      have hdvd : Nat.lcm M D₀ ∣ M * D₀ := Nat.lcm_dvd (dvd_mul_right M D₀) (dvd_mul_left D₀ M)
      have hle : ((Nat.lcm M D₀ : ℕ) : ℝ) ≤ (M : ℝ) * (D₀ : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hM_pos hD₀_pos) hdvd
      calc Real.log ((Nat.lcm M D₀ : ℕ) : ℝ)
          ≤ Real.log ((M : ℝ) * (D₀ : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr (Nat.lcm_pos hM_pos hD₀_pos)) hle
        _ = Real.log (M : ℝ) + Real.log (D₀ : ℝ) :=
            Real.log_mul (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr hD₀_pos.ne')
    have h2log_le : 2 * Real.log ((Nat.lcm M D₀ : ℕ) : ℝ) ≤ 100 * x ^ (1 / 5 : ℝ) := by
      have h1 : x ^ γ ≤ x ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_small])
      have h2 : x ^ (5 * γ / 4) ≤ x ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_small])
      have h3 : (l_max : ℝ) * x ^ (5 * γ / 4) ≤ 32 * x ^ (1 / 5 : ℝ) := by
        calc (l_max : ℝ) * x ^ (5 * γ / 4)
            ≤ (32 * x ^ δ) * x ^ (5 * γ / 4) := mul_le_mul_of_nonneg_right hl_leR (by positivity)
          _ = 32 * x ^ (δ + 5 * γ / 4) := by rw [mul_assoc, ← Real.rpow_add hxpos]
          _ ≤ 32 * x ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by dsimp only [δ]; linarith only [hγ_small])) (by norm_num)
      have hpos5 : (0 : ℝ) < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hxpos _
      linarith only [hlog_lcm, hlogM, hD₀_log, hlogL, hH_log, h1, h2, h3, hpos5]
    have hx_half : (2000 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h1 : (2000 : ℝ) ^ (1 / (1 / 2 : ℝ)) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      calc (2000 : ℝ) = ((2000 : ℝ) ^ (1 / (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h100_le : 100 * x ^ (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) * (x ^ (1 - δ) / (L : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr hL)]
      calc 100 * x ^ (1 / 5 : ℝ) * (L : ℝ)
          = (1 / 4 : ℝ) * (400 * x ^ (1 / 5 : ℝ) * (L : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 5 : ℝ) * x ^ (1 / 7 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hx_half]) (by positivity))
              hL_le (Nat.cast_nonneg L) (by positivity)
        _ = (1 / 4 : ℝ) * x ^ (1 / 2 + 1 / 5 + 1 / 7 : ℝ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        _ ≤ (1 / 4 : ℝ) * x ^ (1 - δ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by dsimp only [δ]; linarith only [hγ_small])) (by norm_num)
    exact h2log_le.trans (h100_le.trans (mul_le_mul_of_nonneg_left hP_card (by norm_num)))
  -- Pick p_star ∈ P_rem coprime to D₀ attaining z_rep i for all i : Fin l_max!
  have hQ_max_ge1 : 1 ≤ Q_max := Nat.le_floor (by simpa using Real.one_le_exp (by positivity : (0 : ℝ) ≤ x ^ (5 * γ / 4)))
  have hbad_pstar :
      (((P_rem.filter (fun p => ¬ Nat.Coprime p D₀)) ∪
        Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))).card : ℝ) <
      (P_rem.card : ℝ) := by
    have hcop_card : ((P_rem.filter (fun p => ¬ Nat.Coprime p D₀)).card : ℝ) ≤ (1 / 4 : ℝ) * (P_rem.card : ℝ) := by
      have hsub : P_rem.filter (fun p => ¬ Nat.Coprime p D₀) ⊆ D₀.primeFactors := fun p hp => by
        obtain ⟨hpP, hnc⟩ := Finset.mem_filter.mp hp
        have hpr := (hP_mem p hpP).1
        exact Nat.mem_primeFactors.mpr ⟨hpr, by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), hD₀_pos.ne'⟩
      have h1 : ((P_rem.filter (fun p => ¬ Nat.Coprime p D₀)).card : ℝ) ≤ 2 * Real.log (D₀ : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (primeFactors_card_le_two_log hD₀_pos)
      have h2 := hlog_small_lcm 1 le_rfl hQ_max_ge1
      rw [Nat.lcm_one_left] at h2
      exact h1.trans h2
    have hbi_card :
        ((Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))).card : ℝ) ≤
        (1 / 4 : ℝ) * (P_rem.card : ℝ) := by
      have h1 : (Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))).card ≤
          ∑ i : Fin l_max, (P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card :=
        Finset.card_biUnion_le
      have h2 : ∀ i : Fin l_max,
          ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℝ) ≤
            x ^ (-τ) * (P_rem.card : ℝ) := by
        intro i
        have hsum := Finset.card_filter_add_card_filter_not (s := P_rem)
          (p := fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) = z_rep i)
        have hcast : ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) = z_rep i)).card : ℝ) +
            ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℝ) = (P_rem.card : ℝ) := by
          exact_mod_cast hsum
        linarith only [hcast, (hz_rep i).2]
      have hl_leR : (l_max : ℝ) ≤ 32 * x ^ δ :=
        (Nat.cast_le.mpr hl_le).trans (Nat.floor_le (by positivity))
      have hl_xτ : (l_max : ℝ) * x ^ (-τ) ≤ 1 / 4 := by
        have h1' : x ^ δ * x ^ (-τ) ≤ 1 / 2000 := by
          rw [← Real.rpow_add hxpos, show δ + -τ = -(τ - δ) by ring, Real.rpow_neg hxpos.le]
          exact (inv_anti₀ (by norm_num) hx_τδ).trans (by norm_num)
        calc (l_max : ℝ) * x ^ (-τ)
            ≤ (32 * x ^ δ) * x ^ (-τ) := mul_le_mul_of_nonneg_right hl_leR (by positivity)
          _ = 32 * (x ^ δ * x ^ (-τ)) := by ring
          _ ≤ 32 * (1 / 2000) := mul_le_mul_of_nonneg_left h1' (by norm_num)
          _ ≤ 1 / 4 := by norm_num
      calc ((Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))).card : ℝ)
          ≤ ((∑ i : Fin l_max, (P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr h1
        _ = ∑ i : Fin l_max, ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℝ) := by
            push_cast; rfl
        _ ≤ ∑ _i : Fin l_max, (x ^ (-τ) * (P_rem.card : ℝ)) := Finset.sum_le_sum fun i _ => h2 i
        _ = ((l_max : ℝ) * x ^ (-τ)) * (P_rem.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ ≤ (1 / 4 : ℝ) * (P_rem.card : ℝ) := mul_le_mul_of_nonneg_right hl_xτ hP_pos.le
    have hun : (((P_rem.filter (fun p => ¬ Nat.Coprime p D₀)) ∪
        Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))).card : ℝ) ≤
        ((P_rem.filter (fun p => ¬ Nat.Coprime p D₀)).card : ℝ) +
        ((Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))).card : ℝ) := by
      have := Finset.card_union_le (P_rem.filter (fun p => ¬ Nat.Coprime p D₀))
        (Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)))
      exact (Nat.cast_le.mpr this).trans_eq (Nat.cast_add _ _)
    linarith only [hun, hcop_card, hbi_card, hP_pos]
  set Bad_pstar := (P_rem.filter (fun p => ¬ Nat.Coprime p D₀)) ∪
    Finset.univ.biUnion (fun i : Fin l_max => P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i))
  have hex_pstar : (P_rem \ Bad_pstar).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hlt : Bad_pstar.card < P_rem.card := Nat.cast_lt.mp hbad_pstar
    have := Finset.card_sdiff_add_card_inter P_rem Bad_pstar
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := P_rem) (s₂ := Bad_pstar))
    omega
  obtain ⟨p_star, hp_star⟩ := hex_pstar
  obtain ⟨hp_star_mem, hp_star_good⟩ := Finset.mem_sdiff.mp hp_star
  have hp_star_cop : Nat.Coprime p_star D₀ := by
    by_contra hnc
    exact hp_star_good (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_star_mem, hnc⟩))
  have hp_star_val : ∀ i : Fin l_max, χ_rep i (p_star : ZMod (q_rep i)) = z_rep i := fun i => by
    by_contra hne
    exact hp_star_good (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp_star_mem, hne⟩⟩))
  -- Assemble PreModulusData and prove htransfer!
  refine ⟨{
    D₀ := D₀
    l_max := l_max
    hD₀_pos := hD₀_pos
    hL_dvd := hL_dvd
    hB_dvd := hB_dvd
    hH_dvd := hH_dvd
    hsPart_eq := hsPart_D₀
    hD₀_log := hD₀_log
    J := J
    hJ_L := hJ_L
    hJ_B := hJ_B
    hJ_card := hJ_card
    p_star := p_star
    hp_star_mem := hp_star_mem
    hp_star_cop := hp_star_cop
    htransfer := fun M _ hM1 hMQ hLM hspM S hS_sub hS_card p_circ hp_circ hp_circ_cop χ hχ_const => by
      have hpre_M : IsPreChar P_rem loc H Q_max x τ M χ := by
        refine ⟨hM1, hMQ, hspM ▸ dvd_rfl, χ (p_circ : ZMod M),
          dirichlet_norm_eq_one_of_isUnit χ ((ZMod.isUnit_iff_coprime p_circ M).mpr hp_circ_cop),
          hS_card.trans (Nat.cast_le.mpr (Finset.card_le_card fun p hp =>
            Finset.mem_filter.mpr ⟨hS_sub hp, hχ_const p hp⟩))⟩
      obtain ⟨i, hi_eq⟩ := hmax M χ hpre_M
      have hK_pos : 0 < Nat.lcm M D₀ := Nat.lcm_pos hM1 hD₀_pos
      obtain ⟨ψ, hψ⟩ := (charEquivMod_iff_forall_coprime hK_pos (Nat.dvd_lcm_left M D₀)
        ((hq_dvd i).trans (Nat.dvd_lcm_right M D₀)) (hL_dvd.trans (Nat.dvd_lcm_right M D₀)) χ (χ_rep i)).mp hi_eq
      let ξ : DirichletCharacter ℂ D₀ := (χ_rep i).changeLevel (hq_dvd i) * ψ.changeLevel hL_dvd
      have hξ_J : ξ ∈ J := J.mul_mem (hJ_gi i) (hJ_L ψ)
      have hξ_eq : ∀ n : ℕ, Nat.Coprime n (Nat.lcm M D₀) → χ (n : ZMod M) = ξ (n : ZMod D₀) := by
        intro n hn
        have hnD₀ : IsCoprime (n : ℤ) D₀ := Nat.isCoprime_iff_coprime.mpr (hn.coprime_dvd_right (Nat.dvd_lcm_right M D₀))
        dsimp only [ξ]
        rw [MulChar.mul_apply,
          show ((χ_rep i).changeLevel (hq_dvd i)) (n : ZMod D₀) = χ_rep i (n : ZMod (q_rep i)) by
            simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ_rep i) (hq_dvd i) hnD₀,
          show (ψ.changeLevel hL_dvd) (n : ZMod D₀) = ψ (n : ZMod L) by
            simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hL_dvd hnD₀]
        exact hψ n hn
      -- Pick overlap prime p_ov ∈ S with χ_rep i (p_ov) = z_rep i and Coprime p_ov (lcm M D₀)!
      set Bad_ov := (P_rem \ S) ∪ (P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)) ∪
        (P_rem.filter (fun p => ¬ Nat.Coprime p (Nat.lcm M D₀)))
      have hBad_ov_lt : (Bad_ov.card : ℝ) < (P_rem.card : ℝ) := by
        have h1 : ((P_rem \ S).card : ℝ) ≤ x ^ (-τ) * (P_rem.card : ℝ) := by
          have := Finset.card_sdiff_add_card_eq_card hS_sub
          have hcast : ((P_rem \ S).card : ℝ) + (S.card : ℝ) = (P_rem.card : ℝ) := by exact_mod_cast this
          linarith only [hcast, hS_card]
        have h2 : ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℝ) ≤
            x ^ (-τ) * (P_rem.card : ℝ) := by
          have := Finset.card_filter_add_card_filter_not (s := P_rem)
            (p := fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) = z_rep i)
          have hcast : ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) = z_rep i)).card : ℝ) +
              ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℝ) = (P_rem.card : ℝ) := by
            exact_mod_cast this
          linarith only [hcast, (hz_rep i).2]
        have h3 : ((P_rem.filter (fun p => ¬ Nat.Coprime p (Nat.lcm M D₀))).card : ℝ) ≤
            (1 / 4 : ℝ) * (P_rem.card : ℝ) := by
          have hsub : P_rem.filter (fun p => ¬ Nat.Coprime p (Nat.lcm M D₀)) ⊆ (Nat.lcm M D₀).primeFactors := by
            intro p hp
            obtain ⟨hpP, hnc⟩ := Finset.mem_filter.mp hp
            have hpr := (hP_mem p hpP).1
            exact Nat.mem_primeFactors.mpr ⟨hpr, by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), hK_pos.ne'⟩
          exact ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
            (primeFactors_card_le_two_log hK_pos)).trans (hlog_small_lcm M hM1 hMQ)
        have hun : Bad_ov.card ≤ (P_rem \ S).card +
            (P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card +
            (P_rem.filter (fun p => ¬ Nat.Coprime p (Nat.lcm M D₀))).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hunR : (Bad_ov.card : ℝ) ≤ ((P_rem \ S).card : ℝ) +
            ((P_rem.filter (fun (p : ℕ) => χ_rep i (p : ZMod (q_rep i)) ≠ z_rep i)).card : ℝ) +
            ((P_rem.filter (fun p => ¬ Nat.Coprime p (Nat.lcm M D₀))).card : ℝ) := by
          exact (Nat.cast_le.mpr hun).trans_eq (by rw [Nat.cast_add, Nat.cast_add])
        nlinarith only [hunR, h1, h2, h3, hxτ_le, hP_pos]
      have hex_ov : (P_rem \ Bad_ov).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hlt : Bad_ov.card < P_rem.card := Nat.cast_lt.mp hBad_ov_lt
        have := Finset.card_sdiff_add_card_inter P_rem Bad_ov
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := P_rem) (s₂ := Bad_ov))
        omega
      obtain ⟨p_ov, hp_ov⟩ := hex_ov
      obtain ⟨hp_ov_P, hp_ov_good⟩ := Finset.mem_sdiff.mp hp_ov
      have hp_ov_S : p_ov ∈ S := by
        by_contra hns
        exact hp_ov_good (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp_ov_P, hns⟩)))
      have hp_ov_z : χ_rep i (p_ov : ZMod (q_rep i)) = z_rep i := by
        by_contra hne
        exact hp_ov_good (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_ov_P, hne⟩)))
      have hp_ov_cop : Nat.Coprime p_ov (Nat.lcm M D₀) := by
        by_contra hnc
        exact hp_ov_good (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_ov_P, hnc⟩))
      have hψ_eq : ψ (p_star : ZMod L) = ψ (p_ov : ZMod L) := by
        have hmod : p_star ≡ p_ov [MOD L] := (hP_mem p_star hp_star_mem).2.2.2.trans (hP_mem p_ov hp_ov_P).2.2.2.symm
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod]
      have hξ_pstar : ξ (p_star : ZMod D₀) = χ (p_circ : ZMod M) := by
        have hp_star_int : IsCoprime (p_star : ℤ) D₀ := Nat.isCoprime_iff_coprime.mpr hp_star_cop
        calc ξ (p_star : ZMod D₀)
            = ((χ_rep i).changeLevel (hq_dvd i)) (p_star : ZMod D₀) * (ψ.changeLevel hL_dvd) (p_star : ZMod D₀) :=
              MulChar.mul_apply _ _ _
          _ = χ_rep i (p_star : ZMod (q_rep i)) * ψ (p_star : ZMod L) := by
              rw [show ((χ_rep i).changeLevel (hq_dvd i)) (p_star : ZMod D₀) = χ_rep i (p_star : ZMod (q_rep i)) by
                  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ_rep i) (hq_dvd i) hp_star_int,
                show (ψ.changeLevel hL_dvd) (p_star : ZMod D₀) = ψ (p_star : ZMod L) by
                  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hL_dvd hp_star_int]
          _ = z_rep i * ψ (p_ov : ZMod L) := by rw [hp_star_val i, hψ_eq]
          _ = χ_rep i (p_ov : ZMod (q_rep i)) * ψ (p_ov : ZMod L) := by rw [hp_ov_z]
          _ = χ (p_ov : ZMod M) := (hψ p_ov hp_ov_cop).symm
          _ = χ (p_circ : ZMod M) := hχ_const p_ov hp_ov_S
      exact ⟨ξ, hξ_J, hξ_pstar, hξ_eq⟩
  }, hl_le⟩

/-- **Coset transfer from `D₀` to `M` (eq. (8.6))**:
if `r₁, r₂` satisfy `∀ χ ∈ pm.J, χ(r₁ * r₂) = χ(y_*)` where `y_* = Y_{D₀} / (v₀ * p_*^s)`,
and `r₁, r₂`, all primes in `v₀` are coprime to both `D₀` and `M`, then for any pruned pool
`pp` mod `M` (`M ≤ Q_max`, `L ∣ M`, `sPart loc M = H`) and `p_circ ∈ pp.S`, we have
`Y_M / (r₁ * r₂) ∈ (∏ v₀) * p_circ^s * ratioSubgroup M pp.S pp.hS_cop`! -/
theorem coset_of_preModulus
    {x γ H₀ τ : ℝ} {L B H Q_max M t d U c₀ r₁ r₂ s : ℕ}
    {P_rem v₀ : Finset ℕ}
    (_hB : 0 < B) (hH : 0 < H) (hM : 0 < M) (hMQ : M ≤ Q_max) (hLM : L ∣ M)
    (htL : Nat.Coprime t L) (hloc_eq : B.primeFactors = H.primeFactors)
    (hsp_M : sPart B.primeFactors M = H)
    (hd_sub : d.primeFactors ⊆ B.primeFactors) (hd_pos : 0 < d)
    (hU : Nat.Coprime U H) (hc₀ : Nat.Coprime c₀ H)
    (pm : PreModulusData x γ τ L B H Q_max P_rem)
    (pp : PrunedPool x γ H₀ L M t hLM htL P_rem)
    (hτ_eq : τ = γ / 20)
    (p_circ : ℕ) (hp_circ : p_circ ∈ pp.S)
    (hr₁_D₀ : Nat.Coprime r₁ pm.D₀) (hr₂_D₀ : Nat.Coprime r₂ pm.D₀)
    (hr₁_M : Nat.Coprime r₁ M) (hr₂_M : Nat.Coprime r₂ M)
    (hv₀_D₀ : ∀ f ∈ v₀, Nat.Coprime f pm.D₀) (hv₀_M : ∀ f ∈ v₀, Nat.Coprime f M)
    (hpredict :
      letI : NeZero pm.D₀ := ⟨pm.hD₀_pos.ne'⟩
      let Y_D₀ := targetUnit hH pm.hD₀_pos hloc_eq pm.hsPart_eq hd_sub hd_pos hU hc₀
      let v₀_D₀ : (ZMod pm.D₀)ˣ := ZMod.unitOfCoprime (∏ f ∈ v₀, f) (Nat.Coprime.prod_left hv₀_D₀)
      let p_star_u : (ZMod pm.D₀)ˣ := ZMod.unitOfCoprime pm.p_star pm.hp_star_cop
      let y_star : (ZMod pm.D₀)ˣ := Y_D₀ * (v₀_D₀ * p_star_u ^ s)⁻¹
      ∀ χ ∈ pm.J, χ ((r₁ * r₂ : ℕ) : ZMod pm.D₀) = χ (y_star : ZMod pm.D₀)) :
    letI : NeZero M := ⟨hM.ne'⟩
    let Y_M := targetUnit hH hM hloc_eq hsp_M hd_sub hd_pos hU hc₀
    let r₁₂_M : (ZMod M)ˣ := ZMod.unitOfCoprime (r₁ * r₂) (hr₁_M.mul_left hr₂_M)
    ∃ d_r ∈ ratioSubgroup M pp.S pp.hS_cop,
      ((Y_M * r₁₂_M⁻¹ : (ZMod M)ˣ) : ZMod M) =
        (∏ f ∈ v₀, (f : ZMod M)) * ((p_circ : ZMod M) ^ s) * (d_r : ZMod M) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : NeZero pm.D₀ := ⟨pm.hD₀_pos.ne'⟩
  dsimp only
  set Y_M := targetUnit hH hM hloc_eq hsp_M hd_sub hd_pos hU hc₀
  set Y_D₀ := targetUnit hH pm.hD₀_pos hloc_eq pm.hsPart_eq hd_sub hd_pos hU hc₀
  set r₁₂_M : (ZMod M)ˣ := ZMod.unitOfCoprime (r₁ * r₂) (hr₁_M.mul_left hr₂_M)
  set v₀_M : (ZMod M)ˣ := ZMod.unitOfCoprime (∏ f ∈ v₀, f) (Nat.Coprime.prod_left hv₀_M)
  set p_circ_u : (ZMod M)ˣ := ZMod.unitOfCoprime p_circ (pp.hS_cop p_circ hp_circ)
  set D_rat := ratioSubgroup M pp.S pp.hS_cop
  set g : (ZMod M)ˣ := Y_M * r₁₂_M⁻¹ * (v₀_M * p_circ_u ^ s)⁻¹
  -- Show g ∈ D_rat by character separation on (ZMod M)ˣ ⧸ D_rat!
  have hg_D : g ∈ D_rat := by
    by_contra hg_not
    -- Construct a character of (ZMod M)ˣ trivial on D_rat with χ(g) ≠ 1
    letI : Fintype ((ZMod M)ˣ ⧸ D_rat) := Fintype.ofFinite _
    let qg : (ZMod M)ˣ ⧸ D_rat := QuotientGroup.mk g
    have hqg_ne1 : qg ≠ 1 := fun h1 => hg_not ((QuotientGroup.eq_one_iff g).mp h1)
    let m : ℕ := orderOf qg
    have hm_gt1 : 1 < m := by
      have hpos : 0 < m := orderOf_pos qg
      by_contra hle; push Not at hle
      have hm1 : m = 1 := by omega
      have hpow1 := pow_orderOf_eq_one qg
      rw [show orderOf qg = 1 from hm1, pow_one] at hpow1
      exact hqg_ne1 hpow1
    let θ : ℝ := 2 * Real.pi / (m : ℝ)
    let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hω_m : ω ^ m = 1 := by
      dsimp only [ω, θ]
      rw [← Complex.exp_nat_mul]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (m : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
        push_cast; field_simp [hm_ne]
      rw [h1, Complex.exp_two_pi_mul_I]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      dsimp only [ω] at hre
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hlt1 : Real.cos θ < 1 := by
        have hpos : 0 < θ := div_pos (by positivity) (by positivity)
        have hlt2pi : θ < 2 * Real.pi := by
          dsimp only [θ]; rw [div_lt_iff₀ (by positivity)]
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt1
          nlinarith [Real.pi_pos]
        exact lt_of_le_of_ne (Real.cos_le_one _) (fun hcos => by
          rw [Real.cos_eq_one_iff] at hcos
          obtain ⟨k, hk⟩ := hcos
          have hk0 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have hk1 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
          have hk_lt : k < 1 := by exact_mod_cast hk0
          have hk_gt : 0 < k := by exact_mod_cast hk1
          omega)
      linarith only [hre, hlt1]
    -- Define AddChar on Subgroup.zpowers qg ⊆ (ZMod M)ˣ ⧸ D_rat sending qg ↦ ω, then extend!
    let φ_sub : AddChar (Additive (Subgroup.zpowers qg)) ℂ :=
      { toFun := fun x =>
          let k : ℤ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul x).2).choose
          ω ^ k
        map_zero_eq_one' := by
          dsimp only
          have hk : qg ^ (Subgroup.mem_zpowers_iff.mp (Additive.toMul (0 : Additive (Subgroup.zpowers qg))).2).choose = 1 :=
            (Subgroup.mem_zpowers_iff.mp (Additive.toMul (0 : Additive (Subgroup.zpowers qg))).2).choose_spec
          have hm_dvd : (m : ℤ) ∣ (Subgroup.mem_zpowers_iff.mp (Additive.toMul (0 : Additive (Subgroup.zpowers qg))).2).choose :=
            orderOf_dvd_iff_zpow_eq_one.mpr hk
          obtain ⟨c, hc⟩ := hm_dvd
          rw [hc, zpow_mul, zpow_natCast, hω_m, one_zpow]
        map_add_eq_mul' := fun x y => by
          dsimp only
          set k₁ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul x).2).choose
          set k₂ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul y).2).choose
          set k₃ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul (x + y)).2).choose
          have hk₁ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul x).2).choose_spec
          have hk₂ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul y).2).choose_spec
          have hk₃ := (Subgroup.mem_zpowers_iff.mp (Additive.toMul (x + y)).2).choose_spec
          have hpow_eq : qg ^ (k₃ - (k₁ + k₂)) = 1 := by
            rw [zpow_sub, zpow_add, hk₁, hk₂, hk₃]
            exact mul_inv_cancel _
          obtain ⟨c, hc⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hpow_eq
          have hk3_eq : k₃ = (k₁ + k₂) + (m : ℤ) * c := by dsimp only [m]; omega
          rw [hk3_eq, zpow_add₀ hω_ne0, zpow_add₀ hω_ne0, zpow_mul, zpow_natCast, hω_m, one_zpow, mul_one] }
    obtain ⟨ψ_quot, hψ_ext⟩ := exists_addChar_extension (Subgroup.zpowers qg) φ_sub
    have hψ_qg : ψ_quot (Additive.ofMul qg) = ω := by
      have h1 := hψ_ext ⟨qg, Subgroup.mem_zpowers qg⟩
      change ψ_quot (Additive.ofMul qg) = φ_sub (Additive.ofMul ⟨qg, Subgroup.mem_zpowers qg⟩) at h1
      rw [h1]
      set k := (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers qg)).choose
      have hk : qg ^ k = qg := (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers qg)).choose_spec
      have hpow1 : qg ^ (k - 1) = 1 := by rw [zpow_sub, zpow_one, hk, mul_inv_cancel]
      obtain ⟨c, hc⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
      have hk_eq : k = 1 + (m : ℤ) * c := by dsimp only [m]; omega
      change ω ^ k = ω
      rw [hk_eq, zpow_add₀ hω_ne0, zpow_one, zpow_mul, zpow_natCast, hω_m, one_zpow, mul_one]
    let χ_add : AddChar (Additive (ZMod M)ˣ) ℂ :=
      { toFun := fun x => ψ_quot (Additive.ofMul (QuotientGroup.mk (Additive.toMul x)))
        map_zero_eq_one' := by
          change ψ_quot (Additive.ofMul (QuotientGroup.mk (1 : (ZMod M)ˣ))) = 1
          rw [QuotientGroup.mk_one, ofMul_one, ψ_quot.map_zero_eq_one]
        map_add_eq_mul' := fun x y => by
          change ψ_quot (Additive.ofMul (QuotientGroup.mk (Additive.toMul x * Additive.toMul y))) = _
          rw [QuotientGroup.mk_mul, ofMul_mul, ψ_quot.map_add_eq_mul] }
    let χ : DirichletCharacter ℂ M := addCharToDirichlet χ_add
    have hχ_g : χ (g : ZMod M) = ω := by
      dsimp only [χ]; rw [addCharToDirichlet_apply_unit]; exact hψ_qg
    have hχ_const : ∀ p ∈ pp.S, χ (p : ZMod M) = χ (p_circ : ZMod M) := by
      intro p hp
      let up := ZMod.unitOfCoprime p (pp.hS_cop p hp)
      have hrat : up * p_circ_u⁻¹ ∈ D_rat := Subgroup.subset_closure ⟨p, hp, p_circ, hp_circ, rfl⟩
      have h1 : χ ((up * p_circ_u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        dsimp only [χ]; rw [addCharToDirichlet_apply_unit]
        change ψ_quot (Additive.ofMul (QuotientGroup.mk (up * p_circ_u⁻¹))) = 1
        rw [(QuotientGroup.eq_one_iff _).mpr hrat, ofMul_one, ψ_quot.map_zero_eq_one]
      have h2 : (up : ZMod M) = ((up * p_circ_u⁻¹ : (ZMod M)ˣ) : ZMod M) * (p_circ_u : ZMod M) := by
        rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
      have hp_u : (p : ZMod M) = (up : ZMod M) := (ZMod.coe_unitOfCoprime _ _).symm
      have hpc_u : (p_circ : ZMod M) = (p_circ_u : ZMod M) := (ZMod.coe_unitOfCoprime _ _).symm
      rw [hp_u, hpc_u, h2, map_mul, h1, one_mul]
    -- Apply pm.htransfer!
    have hS_card' : (1 - x ^ (-τ)) * (P_rem.card : ℝ) ≤ (pp.S.card : ℝ) := hτ_eq ▸ pp.hS_card
    obtain ⟨ξ, hξ_J, hξ_pstar, hξ_eq⟩ :=
      pm.htransfer M hM hMQ hLM hsp_M pp.S pp.hS_sub hS_card' p_circ hp_circ (pp.hS_cop p_circ hp_circ) χ hχ_const
    -- Use exists_common_target_lift to equate χ(Y_M) = ξ(Y_D₀)!
    obtain ⟨Y_all, hY_cop, hY_M_eq, hY_D₀_eq⟩ :=
      exists_common_target_lift hH hM pm.hD₀_pos hloc_eq hsp_M pm.hsPart_eq hd_sub hd_pos hU hc₀
    have hχ_Y : χ (Y_M : ZMod M) = ξ (Y_D₀ : ZMod pm.D₀) := by
      rw [← hY_M_eq, ← hY_D₀_eq]; exact hξ_eq Y_all hY_cop
    have hr12_copK : Nat.Coprime (r₁ * r₂) (Nat.lcm M pm.D₀) := by
      refine Nat.coprime_of_dvd fun q hq hq1 hqK => ?_
      have hqMD : q ∣ M * pm.D₀ := hqK.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rcases hq.dvd_mul.mp hqMD with hqM | hqD
      · exact hq.not_dvd_one ((Nat.dvd_gcd hq1 hqM).trans (by rw [(hr₁_M.mul_left hr₂_M).gcd_eq_one]))
      · exact hq.not_dvd_one ((Nat.dvd_gcd hq1 hqD).trans (by rw [(hr₁_D₀.mul_left hr₂_D₀).gcd_eq_one]))
    have hv0_copK : Nat.Coprime (∏ f ∈ v₀, f) (Nat.lcm M pm.D₀) := by
      refine Nat.coprime_of_dvd fun q hq hq1 hqK => ?_
      have hqMD : q ∣ M * pm.D₀ := hqK.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rcases hq.dvd_mul.mp hqMD with hqM | hqD
      · exact hq.not_dvd_one ((Nat.dvd_gcd hq1 hqM).trans (by rw [(Nat.Coprime.prod_left hv₀_M).gcd_eq_one]))
      · exact hq.not_dvd_one ((Nat.dvd_gcd hq1 hqD).trans (by rw [(Nat.Coprime.prod_left hv₀_D₀).gcd_eq_one]))
    have hχ_r12 : χ (r₁₂_M : ZMod M) = ξ ((r₁ * r₂ : ℕ) : ZMod pm.D₀) := by
      rw [ZMod.coe_unitOfCoprime]; exact hξ_eq (r₁ * r₂) hr12_copK
    have hχ_v0 : χ (v₀_M : ZMod M) = ξ ((∏ f ∈ v₀, f : ℕ) : ZMod pm.D₀) := by
      rw [ZMod.coe_unitOfCoprime]; exact hξ_eq (∏ f ∈ v₀, f) hv0_copK
    -- Compute χ(g) = 1 from hpredict, contradicting χ(g) = ω ≠ 1!
    have hχ_u_inv : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ),
        ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = (ψ (u : ZMod q))⁻¹ := fun q _ ψ u => by
      have h1 : ψ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u : ZMod q) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      exact eq_inv_of_mul_eq_one_left h1
    have hχ_g1 : χ (g : ZMod M) = 1 := by
      dsimp only [g]
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hχ_u_inv M χ r₁₂_M,
        hχ_u_inv M χ (v₀_M * p_circ_u ^ s), Units.val_mul, map_mul, Units.val_pow_eq_pow_val,
        map_pow, hχ_Y, hχ_r12, hχ_v0, ZMod.coe_unitOfCoprime, ← hξ_pstar]
      have hpred := hpredict ξ hξ_J
      rw [hpred, Units.val_mul, map_mul, hχ_u_inv pm.D₀ ξ, Units.val_mul, map_mul,
        Units.val_pow_eq_pow_val, map_pow, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
      have hne_Y : ξ (Y_D₀ : ZMod pm.D₀) ≠ 0 := by
        intro h0; have := dirichlet_norm_eq_one_of_isUnit ξ Y_D₀.isUnit; rw [h0, norm_zero] at this; norm_num at this
      have hne_v : ξ ((∏ f ∈ v₀, f : ℕ) : ZMod pm.D₀) ≠ 0 := by
        intro h0; have := dirichlet_norm_eq_one_of_isUnit ξ ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.prod_left hv₀_D₀))
        rw [h0, norm_zero] at this; norm_num at this
      have hne_p : ξ (pm.p_star : ZMod pm.D₀) ≠ 0 := by
        intro h0; have := dirichlet_norm_eq_one_of_isUnit ξ ((ZMod.isUnit_iff_coprime _ _).mpr pm.hp_star_cop)
        rw [h0, norm_zero] at this; norm_num at this
      field_simp [hne_Y, hne_v, hne_p]
    exact hω_ne1 (hχ_g.symm.trans hχ_g1)
  refine ⟨g, hg_D, ?_⟩
  have hv0_eq : (∏ f ∈ v₀, (f : ZMod M)) = (v₀_M : ZMod M) := by
    rw [ZMod.coe_unitOfCoprime, Nat.cast_prod]
  have hpc_eq : (p_circ : ZMod M) ^ s = ((p_circ_u ^ s : (ZMod M)ˣ) : ZMod M) := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  rw [hv0_eq, hpc_eq, ← Units.val_mul, ← Units.val_mul]
  congr 1
  dsimp only [g]
  calc Y_M * r₁₂_M⁻¹
      = (v₀_M * p_circ_u ^ s) * ((Y_M * r₁₂_M⁻¹) * (v₀_M * p_circ_u ^ s)⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel, mul_one]
    _ = v₀_M * p_circ_u ^ s * (Y_M * r₁₂_M⁻¹ * (v₀_M * p_circ_u ^ s)⁻¹) := by rw [mul_assoc]

/-! ### Part 2: Section 8.2 — Two primes subject to the character conditions (Lemma 8.1) -/

/-- Multinomial subset-sum inequality: for nonnegative weights `w` on `S`,
`m! * ∑_{A ⊆ S, |A| = m} ∏_{ℓ ∈ A} w ℓ ≤ (∑_{ℓ ∈ S} w ℓ)^m`. -/
private lemma multinomial_subset_sum_le (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ ℓ ∈ S, 0 ≤ w ℓ) (m : ℕ) :
    (m.factorial : ℝ) * (∑ A ∈ S.powersetCard m, ∏ ℓ ∈ A, w ℓ) ≤ (∑ ℓ ∈ S, w ℓ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (m + 1), ∏ ℓ ∈ A, w ℓ) ≤
        (∑ a ∈ S, w a) * (∑ B ∈ S.powersetCard m, ∏ ℓ ∈ B, w ℓ) := by
      -- Double-count pairs (A, a) with A ∈ S.powersetCard (m + 1), a ∈ A
      have hlhs : ((m + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (m + 1), ∏ ℓ ∈ A, w ℓ) =
          ∑ A ∈ S.powersetCard (m + 1), ∑ a ∈ A, w a * ∏ ℓ ∈ A.erase a, w ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hcard : A.card = m + 1 := (Finset.mem_powersetCard.mp hA).2
        have hterm : ∀ a ∈ A, w a * ∏ ℓ ∈ A.erase a, w ℓ = ∏ ℓ ∈ A, w ℓ :=
          fun a ha => Finset.mul_prod_erase A w ha
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      have hbi :
          (∑ A ∈ S.powersetCard (m + 1), ∑ a ∈ A, w a * ∏ ℓ ∈ A.erase a, w ℓ) =
          ∑ a ∈ S, ∑ B ∈ (S.erase a).powersetCard m, w a * ∏ ℓ ∈ B, w ℓ := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨A, a⟩ hp
          obtain ⟨hA, ha⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hA
          refine Finset.mem_sigma.mpr ⟨hAS ha, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
          · intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hAS (Finset.mem_erase.mp hx).2⟩
          · rw [Finset.card_erase_of_mem ha, hAcard]; omega
        · intro ⟨A₁, a₁⟩ hp₁ ⟨A₂, a₂⟩ hp₂ hEq
          have ha : a₁ = a₂ := congrArg Sigma.fst hEq
          subst ha
          have hB : A₁.erase a₁ = A₂.erase a₁ := by simpa using hEq
          have ha₁ : a₁ ∈ A₁ := (Finset.mem_sigma.mp hp₁).2
          have ha₂ : a₁ ∈ A₂ := (Finset.mem_sigma.mp hp₂).2
          have hA : A₁ = A₂ := by
            rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, hB]
          subst hA; rfl
        · intro ⟨a, B⟩ hq
          obtain ⟨haS, hB⟩ := Finset.mem_sigma.mp hq
          obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
          have ha_notB : a ∉ B := fun haB => (Finset.mem_erase.mp (hBsub haB)).1 rfl
          refine ⟨⟨insert a B, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self a B⟩, ?_⟩
          · exact Finset.insert_subset haS (hBsub.trans (Finset.erase_subset a S))
          · rw [Finset.card_insert_of_notMem ha_notB, hBcard]
          · simp [Finset.erase_insert ha_notB]
        · intro ⟨A, a⟩ _; rfl
      rw [hlhs, hbi, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hw a ha)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (Finset.erase_subset a S)) ?_
      intro B hB _
      exact Finset.prod_nonneg fun ℓ hℓ => hw ℓ ((Finset.mem_powersetCard.mp hB).1 hℓ)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ), mul_assoc, pow_succ']
    calc (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (m + 1), ∏ ℓ ∈ A, w ℓ)
        ≤ (m.factorial : ℝ) * ((∑ a ∈ S, w a) * ∑ B ∈ S.powersetCard m, ∏ ℓ ∈ B, w ℓ) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ a ∈ S, w a) * ((m.factorial : ℝ) * ∑ B ∈ S.powersetCard m, ∏ ℓ ∈ B, w ℓ) := by ring
      _ ≤ (∑ a ∈ S, w a) * (∑ ℓ ∈ S, w ℓ) ^ m :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hw)

/-- Stirling-free lower bound `T^m / m! ≤ (e * T / m)^m` from the Taylor series of `exp(m)`. -/
private lemma div_factorial_le_exp_div_pow {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    T ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * T / (m : ℝ)) ^ m := by
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hinv : (m.factorial : ℝ)⁻¹ ≤ (Real.exp 1) ^ m / (m : ℝ) ^ m := by
    rw [le_div_iff₀ (pow_pos hm_pos m), inv_mul_eq_div]
    exact h1
  rw [div_eq_mul_inv, div_pow, mul_pow]
  calc T ^ m * (m.factorial : ℝ)⁻¹
      ≤ T ^ m * ((Real.exp 1) ^ m / (m : ℝ) ^ m) := mul_le_mul_of_nonneg_left hinv (pow_nonneg hT m)
    _ = (Real.exp 1) ^ m * T ^ m / (m : ℝ) ^ m := by ring

/-- Telescoping tail bound `∑_{a < ℓ ≤ b} 1 / ℓ^2 ≤ 1 / a` for `a ≥ 1`. -/
private lemma sum_inv_sq_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ ℓ ∈ Finset.Ioc a b, (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  · have hstep : ∀ ℓ ∈ Finset.Ioc a b,
        (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / ((ℓ - 1 : ℕ) : ℝ) - 1 / (ℓ : ℝ) := by
      intro ℓ hℓ
      have hℓ_gt : a < ℓ := (Finset.mem_Ioc.mp hℓ).1
      have hℓ1 : 1 ≤ ℓ := by omega
      have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa using Nat.cast_sub hℓ1
      rw [hcast]
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have hℓm1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
        linarith
      rw [div_sub_div _ _ hℓm1_pos.ne' hℓ_pos.ne', one_mul, mul_one,
        show (ℓ : ℝ) - ((ℓ : ℝ) - 1) = 1 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hℓm1_pos hℓ_pos) (by nlinarith)
    have htele : ∑ ℓ ∈ Finset.Ioc a b, (1 / ((ℓ - 1 : ℕ) : ℝ) - 1 / (ℓ : ℝ)) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      have hlt : a < b := Nat.lt_of_not_ge hab
      clear hab hstep
      induction b with
      | zero => omega
      | succ k ih =>
        by_cases hak : a < k
        · rw [Finset.sum_Ioc_succ_top (by omega : a ≤ k), ih hak, Nat.add_sub_cancel]
          ring
        · have hkeq : k = a := by omega
          subst k
          have hsing : Finset.Ioc a (a + 1) = {a + 1} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [hsing, Finset.sum_singleton, Nat.add_sub_cancel]
    have hb_nn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    calc ∑ ℓ ∈ Finset.Ioc a b, (1 : ℝ) / (ℓ : ℝ) ^ 2
        ≤ ∑ ℓ ∈ Finset.Ioc a b, (1 / ((ℓ - 1 : ℕ) : ℝ) - 1 / (ℓ : ℝ)) := Finset.sum_le_sum hstep
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htele
      _ ≤ 1 / (a : ℝ) := by linarith only [hb_nn]

/-- Elementary exponential lower bound: for `0 ≤ t ≤ 1/2`, `exp(-2 t) ≤ 1 - t`. -/
private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-(2 * t)) ≤ 1 - t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hinv : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ h1t_pos]; nlinarith
  have hexp : 1 / (1 - t) ≤ Real.exp (2 * t) := hinv.trans (by linarith [Real.add_one_le_exp (2 * t)])
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1t_pos]
  simpa [one_div] using hexp

/-- Surjectivity of `ZMod.unitsMap hmn` implies every subset `S ⊆ (ZMod m)ˣ` has preimage of
exact uniform cardinality `|S| * φ(n) / φ(m)`. -/
private lemma surj_unitsMap_fiber_card {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m ∣ n) (S : Finset (ZMod m)ˣ) :
    (Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u ∈ S)).card *
        Fintype.card (ZMod m)ˣ =
      S.card * Fintype.card (ZMod n)ˣ := by
  have hm_pos : 0 < m := NeZero.pos m
  have hn_pos : 0 < n := NeZero.pos n
  have hsurj : Function.Surjective (ZMod.unitsMap hmn) := fun y => by
    let a : ℕ := (y : ZMod m).val
    have ha_cop : Nat.Coprime a m :=
      (ZMod.isUnit_iff_coprime a m).mp ((ZMod.natCast_zmod_val (y : ZMod m)).symm ▸ y.isUnit)
    obtain ⟨a', ha'_mod, ha'_n⟩ := exists_lift_coprime hm_pos hn_pos a ha_cop
    refine ⟨ZMod.unitOfCoprime a' ha'_n, Units.ext ?_⟩
    change ZMod.castHom hmn (ZMod m) ((ZMod.unitOfCoprime a' ha'_n : (ZMod n)ˣ) : ZMod n) = (y : ZMod m)
    rw [ZMod.coe_unitOfCoprime, map_natCast, (ZMod.natCast_eq_natCast_iff a' a m).mpr ha'_mod]
    exact ZMod.natCast_zmod_val (y : ZMod m)
  set K := (ZMod.unitsMap hmn).ker
  -- Each single fiber {u | unitsMap u = y} has card = Fintype.card K
  have hfib : ∀ y : (ZMod m)ˣ,
      (Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u = y)).card = Fintype.card K := by
    intro y
    obtain ⟨u₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun u hu => (⟨u * u₀⁻¹, by
        change ZMod.unitsMap hmn (u * u₀⁻¹) = 1
        rw [map_mul, map_inv, (Finset.mem_filter.mp hu).2, mul_inv_cancel]⟩ : K)) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ hEq
      have h1 : u₁ * u₀⁻¹ = u₂ * u₀⁻¹ := congrArg Subtype.val hEq
      exact mul_right_cancel h1
    · intro ⟨k, hk⟩ _
      have hk1 : ZMod.unitsMap hmn k = 1 := hk
      refine ⟨k * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, hk1, one_mul]
      · exact Subtype.ext (show k * u₀ * u₀⁻¹ = k by rw [mul_assoc, mul_inv_cancel, mul_one])
  have hK_mul : Fintype.card K * Fintype.card (ZMod m)ˣ = Fintype.card (ZMod n)ˣ := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := ZMod.unitsMap hmn) (s := (Finset.univ : Finset (ZMod n)ˣ))
      (t := (Finset.univ : Finset (ZMod m)ˣ)) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [Finset.sum_congr rfl fun y _ => hfib y, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
    exact h1.symm
  have hS_fib : (Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u ∈ S)).card =
      S.card * Fintype.card K := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := ZMod.unitsMap hmn)
      (s := Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u ∈ S))
      (t := S) (fun u hu => (Finset.mem_filter.mp hu).2)
    rw [h1]
    have hcongr : ∀ y ∈ S,
        ((Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u ∈ S)).filter
          (fun u => ZMod.unitsMap hmn u = y)).card = Fintype.card K := by
      intro y hy
      have heq : (Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u ∈ S)).filter
          (fun u => ZMod.unitsMap hmn u = y) =
          Finset.univ.filter (fun u : (ZMod n)ˣ => ZMod.unitsMap hmn u = y) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      rw [heq, hfib y]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [hS_fib, mul_assoc, hK_mul]

/-- Character orthogonality over a subgroup `J ≤ DirichletCharacter ℂ D₀`:
`∑ χ : J, χ(g) = |J|` if `∀ χ ∈ J, χ(g) = 1`, and `0` otherwise. -/
private lemma sum_subgroup_char_eq {D₀ : ℕ} [NeZero D₀]
    (J : Subgroup (DirichletCharacter ℂ D₀)) (g : (ZMod D₀)ˣ) :
    (∑ χ : J, χ.1 (g : ZMod D₀)) =
      if ∀ χ ∈ J, χ (g : ZMod D₀) = 1 then (Fintype.card J : ℂ) else 0 := by
  by_cases hall : ∀ χ ∈ J, χ (g : ZMod D₀) = 1
  · rw [if_pos hall]
    rw [Finset.sum_congr rfl fun χ _ => hall χ.1 χ.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨χ₀, hχ₀_J, hχ₀_ne⟩ := hall
    let c : J := ⟨χ₀, hχ₀_J⟩
    have hshift : χ₀ (g : ZMod D₀) * (∑ χ : J, χ.1 (g : ZMod D₀)) = ∑ χ : J, χ.1 (g : ZMod D₀) := by
      rw [Finset.mul_sum]
      calc ∑ χ : J, χ₀ (g : ZMod D₀) * χ.1 (g : ZMod D₀)
          = ∑ χ : J, (c * χ).1 (g : ZMod D₀) :=
            Finset.sum_congr rfl fun χ _ => (MulChar.mul_apply χ₀ χ.1 _).symm
        _ = ∑ χ : J, χ.1 (g : ZMod D₀) :=
            Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun _ => rfl)
    have hsub : (χ₀ (g : ZMod D₀) - 1) * (∑ χ : J, χ.1 (g : ZMod D₀)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hχ₀_ne)

/-- If `D ∣ M` (`0 < D, 0 < M`) and `χ : DirichletCharacter ℂ D` is nonprincipal, then its
sum over `(ZMod M)ˣ` vanishes. -/
private lemma sum_changeLevel_units_eq_zero {D M : ℕ} [NeZero D] [NeZero M]
    (hDM : D ∣ M) {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) :
    (∑ u : (ZMod M)ˣ, χ ((u : ZMod M).val : ZMod D)) = 0 := by
  -- Find a unit u₀ ∈ (ZMod M)ˣ with χ(u₀.val) ≠ 1 via surjectivity of unitsMap hDM
  have hex : ∃ u₀ : (ZMod M)ˣ, χ ((u₀ : ZMod M).val : ZMod D) ≠ 1 := by
    have hexD : ∃ v : (ZMod D)ˣ, χ (v : ZMod D) ≠ 1 := by
      by_contra hall; push Not at hall
      apply hχ; ext v
      rw [hall v, MulChar.one_apply v.isUnit]
    obtain ⟨v, hv⟩ := hexD
    let a : ℕ := (v : ZMod D).val
    have ha_cop : Nat.Coprime a D :=
      (ZMod.isUnit_iff_coprime a D).mp ((ZMod.natCast_zmod_val (v : ZMod D)).symm ▸ v.isUnit)
    obtain ⟨a', ha'_mod, ha'_M⟩ := exists_lift_coprime (NeZero.pos D) (NeZero.pos M) a ha_cop
    let u₀ : (ZMod M)ˣ := ZMod.unitOfCoprime a' ha'_M
    refine ⟨u₀, ?_⟩
    have hcast : ((u₀ : ZMod M).val : ZMod D) = (v : ZMod D) := by
      have h1 : (u₀ : ZMod M).val ≡ a' [MOD M] :=
        (ZMod.natCast_eq_natCast_iff _ _ M).mp (by rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime])
      rw [(ZMod.natCast_eq_natCast_iff _ a D).mpr ((h1.of_dvd hDM).trans ha'_mod)]
      exact ZMod.natCast_zmod_val _
    rw [hcast]; exact hv
  obtain ⟨u₀, hu₀⟩ := hex
  have hhom : ∀ u₁ u₂ : (ZMod M)ˣ,
      χ (((u₁ * u₂ : (ZMod M)ˣ) : ZMod M).val : ZMod D) =
        χ ((u₁ : ZMod M).val : ZMod D) * χ ((u₂ : ZMod M).val : ZMod D) := by
    intro u₁ u₂
    have hcast : (((u₁ * u₂ : (ZMod M)ˣ) : ZMod M).val : ZMod D) =
        ((u₁ : ZMod M).val : ZMod D) * ((u₂ : ZMod M).val : ZMod D) := by
      have hmod : ((u₁ * u₂ : (ZMod M)ˣ) : ZMod M).val ≡ (u₁ : ZMod M).val * (u₂ : ZMod M).val [MOD M] :=
        (ZMod.natCast_eq_natCast_iff _ _ M).mp (by
          rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul])
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ D).mpr (hmod.of_dvd hDM)
    rw [hcast, map_mul]
  have hshift : χ ((u₀ : ZMod M).val : ZMod D) * (∑ u : (ZMod M)ˣ, χ ((u : ZMod M).val : ZMod D)) =
      ∑ u : (ZMod M)ˣ, χ ((u : ZMod M).val : ZMod D) := by
    rw [Finset.mul_sum]
    calc ∑ u : (ZMod M)ˣ, χ ((u₀ : ZMod M).val : ZMod D) * χ ((u : ZMod M).val : ZMod D)
        = ∑ u : (ZMod M)ˣ, χ (((u₀ * u : (ZMod M)ˣ) : ZMod M).val : ZMod D) :=
          Finset.sum_congr rfl fun u _ => (hhom u₀ u).symm
      _ = ∑ u : (ZMod M)ˣ, χ ((u : ZMod M).val : ZMod D) :=
          Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ (fun _ => rfl)
  have hsub : (χ ((u₀ : ZMod M).val : ZMod D) - 1) * (∑ u : (ZMod M)ˣ, χ ((u : ZMod M).val : ZMod D)) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu₀)

/-- Local entry predicate for Lemma 8.1: `n ≡ a [MOD B]` and `n % ℓ ∉ Forb ℓ` for all `ℓ ∈ P_sm`. -/
private def goodEntry (B : ℕ) (P_sm : Finset ℕ) (Forb : ℕ → Finset ℕ) (a n : ℕ) : Prop :=
  n ≡ a [MOD B] ∧ ∀ ℓ ∈ P_sm, n % ℓ ∉ Forb ℓ

/-- CRT lower bound for avoiding `Forb ℓ` at both `u` and `u⁻¹ * w` across primes `ℓ ∈ S`
dividing `M`. Proved by peeling off one prime power `q_ℓ = ℓ^(v_ℓ(M))` at a time. -/
private lemma crt_avoid_forb_card
    (Forb : ℕ → Finset ℕ) (S : Finset ℕ) :
    ∀ {M : ℕ} [NeZero M] (w : (ZMod M)ˣ),
      (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ∣ M ∧ 2 * (Forb ℓ).card ≤ ℓ - 1) →
      (Fintype.card (ZMod M)ˣ : ℝ) *
          (∏ ℓ ∈ S, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) ≤
        ((Finset.univ.filter (fun u : (ZMod M)ˣ =>
          ∀ ℓ ∈ S, (u : ZMod M).val % ℓ ∉ Forb ℓ ∧
            ((u⁻¹ * w : (ZMod M)ˣ) : ZMod M).val % ℓ ∉ Forb ℓ)).card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro M _ w _
    simp
  | @insert ℓ t hℓt ih =>
    intro M _ w hS
    have hM_pos : 0 < M := NeZero.pos M
    have hℓ_spec := hS ℓ (Finset.mem_insert_self ℓ t)
    have hℓ_pr : ℓ.Prime := hℓ_spec.1
    have hℓ_dvd : ℓ ∣ M := hℓ_spec.2.1
    have hℓ_forb : 2 * (Forb ℓ).card ≤ ℓ - 1 := hℓ_spec.2.2
    set q := ℓ ^ (M.factorization ℓ)
    have hq_pos : 0 < q := pow_pos hℓ_pr.pos _
    have hq_dvd : q ∣ M := Nat.ordProj_dvd M ℓ
    set M' := M / q
    have hqM'_eq : q * M' = M := Nat.mul_div_cancel' hq_dvd
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM_pos hq_dvd) hq_pos
    haveI : NeZero q := ⟨hq_pos.ne'⟩
    haveI : NeZero M' := ⟨hM'_pos.ne'⟩
    haveI : NeZero ℓ := ⟨hℓ_pr.pos.ne'⟩
    have hcop_qM' : Nat.Coprime q M' := (Nat.coprime_ordCompl hℓ_pr hM_pos.ne').pow_left _
    have hM'_dvd : M' ∣ M := ⟨q, hqM'_eq.symm.trans (mul_comm _ _)⟩
    -- CRT isomorphism (ZMod M)ˣ ≃* (ZMod q)ˣ × (ZMod M')ˣ
    let eR : ZMod M ≃+* ZMod q × ZMod M' :=
      (ZMod.ringEquivCongr hqM'_eq.symm).trans (ZMod.chineseRemainder hcop_qM')
    let eU : (ZMod M)ˣ ≃* (ZMod q)ˣ × (ZMod M')ˣ :=
      (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
    have heU_fst : ∀ u : (ZMod M)ˣ, (eU u).1 = ZMod.unitsMap hq_dvd u := fun u => Units.ext <| by
      have hcomp : (RingHom.fst (ZMod q) (ZMod M')).comp eR.toRingHom = ZMod.castHom hq_dvd (ZMod q) :=
        Subsingleton.elim _ _
      exact congrArg (fun φ : ZMod M →+* ZMod q => φ (u : ZMod M)) hcomp
    have heU_snd : ∀ u : (ZMod M)ˣ, (eU u).2 = ZMod.unitsMap hM'_dvd u := fun u => Units.ext <| by
      have hcomp : (RingHom.snd (ZMod q) (ZMod M')).comp eR.toRingHom = ZMod.castHom hM'_dvd (ZMod M') :=
        Subsingleton.elim _ _
      exact congrArg (fun φ : ZMod M →+* ZMod M' => φ (u : ZMod M)) hcomp
    -- Reduction of u.val % p through unitsMap for any p ∣ D ∣ M
    have hmod_map : ∀ {D p : ℕ} [NeZero D] (hDM : D ∣ M) (hpD : p ∣ D) (u : (ZMod M)ˣ),
        ((ZMod.unitsMap hDM u : (ZMod D)ˣ) : ZMod D).val % p = (u : ZMod M).val % p := by
      intro D p _ hDM hpD u
      have hcast : (ZMod.castHom hDM (ZMod D) (u : ZMod M)) = (((u : ZMod M).val : ℕ) : ZMod D) := by
        rw [← map_natCast (ZMod.castHom hDM (ZMod D)), ZMod.natCast_zmod_val]
      have hmodD : ((ZMod.unitsMap hDM u : (ZMod D)ˣ) : ZMod D).val ≡ (u : ZMod M).val [MOD D] :=
        (ZMod.natCast_eq_natCast_iff _ _ D).mp (by
          rw [ZMod.natCast_zmod_val]; exact hcast)
      exact hmodD.of_dvd hpD
    -- Split the filtered set via eU into a Cartesian product!
    let w1 : (ZMod q)ˣ := (eU w).1
    let w2 : (ZMod M')ˣ := (eU w).2
    let A1 : Finset (ZMod q)ˣ := Finset.univ.filter (fun u1 : (ZMod q)ˣ =>
      (u1 : ZMod q).val % ℓ ∉ Forb ℓ ∧ ((u1⁻¹ * w1 : (ZMod q)ˣ) : ZMod q).val % ℓ ∉ Forb ℓ)
    let A2 : Finset (ZMod M')ˣ := Finset.univ.filter (fun u2 : (ZMod M')ˣ =>
      ∀ p ∈ t, (u2 : ZMod M').val % p ∉ Forb p ∧ ((u2⁻¹ * w2 : (ZMod M')ˣ) : ZMod M').val % p ∉ Forb p)
    have hℓ_dvd_q : ℓ ∣ q := dvd_pow_self ℓ (Nat.pos_iff_ne_zero.mp
      (hℓ_pr.factorization_pos_of_dvd hM_pos.ne' hℓ_dvd))
    have ht_dvd_M' : ∀ p ∈ t, p.Prime ∧ p ∣ M' ∧ 2 * (Forb p).card ≤ p - 1 := by
      intro p hp
      have hps := hS p (Finset.mem_insert_of_mem hp)
      have hne : p ≠ ℓ := fun hEq => hℓt (hEq ▸ hp)
      have hcop_pq : Nat.Coprime p q := ((Nat.coprime_primes hps.1 hℓ_pr).mpr hne).pow_right _
      exact ⟨hps.1, hcop_pq.dvd_of_dvd_mul_left (hqM'_eq.symm ▸ hps.2.1), hps.2.2⟩
    have hcard_prod :
        (Finset.univ.filter (fun u : (ZMod M)ˣ =>
          ∀ p ∈ insert ℓ t, (u : ZMod M).val % p ∉ Forb p ∧
            ((u⁻¹ * w : (ZMod M)ˣ) : ZMod M).val % p ∉ Forb p)).card = A1.card * A2.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun u _ => eU u) ?_ ?_ ?_
      · intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · have h1 := hu' ℓ (Finset.mem_insert_self ℓ t)
          have hmul_fst : (eU u).1⁻¹ * w1 = ZMod.unitsMap hq_dvd (u⁻¹ * w) := by
            rw [heU_fst, show w1 = ZMod.unitsMap hq_dvd w from heU_fst w, map_mul, map_inv]
          rw [hmul_fst, heU_fst u, hmod_map hq_dvd hℓ_dvd_q u, hmod_map hq_dvd hℓ_dvd_q (u⁻¹ * w)]
          exact h1
        · intro p hp
          have h1 := hu' p (Finset.mem_insert_of_mem hp)
          have hmul_snd : (eU u).2⁻¹ * w2 = ZMod.unitsMap hM'_dvd (u⁻¹ * w) := by
            rw [heU_snd, show w2 = ZMod.unitsMap hM'_dvd w from heU_snd w, map_mul, map_inv]
          rw [hmul_snd, heU_snd u, hmod_map hM'_dvd (ht_dvd_M' p hp).2.1 u,
            hmod_map hM'_dvd (ht_dvd_M' p hp).2.1 (u⁻¹ * w)]
          exact h1
      · intro u₁ _ u₂ _ hEq; exact eU.injective hEq
      · intro ⟨u1, u2⟩ hmem
        obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hmem
        refine ⟨eU.symm (u1, u2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eU.apply_symm_apply _⟩
        intro p hp
        set u := eU.symm (u1, u2)
        have heq1 : ZMod.unitsMap hq_dvd u = u1 := by rw [← heU_fst, eU.apply_symm_apply]
        have heq2 : ZMod.unitsMap hM'_dvd u = u2 := by rw [← heU_snd, eU.apply_symm_apply]
        rcases Finset.mem_insert.mp hp with rfl | hpt
        · have hmul1 : ZMod.unitsMap hq_dvd (u⁻¹ * w) = u1⁻¹ * w1 := by
            rw [map_mul, map_inv, heq1, ← heU_fst]
          rw [← hmod_map hq_dvd hℓ_dvd_q u, ← hmod_map hq_dvd hℓ_dvd_q (u⁻¹ * w), heq1, hmul1]
          exact (Finset.mem_filter.mp hu1).2
        · have hmul2 : ZMod.unitsMap hM'_dvd (u⁻¹ * w) = u2⁻¹ * w2 := by
            rw [map_mul, map_inv, heq2, ← heU_snd]
          rw [← hmod_map hM'_dvd (ht_dvd_M' p hpt).2.1 u,
            ← hmod_map hM'_dvd (ht_dvd_M' p hpt).2.1 (u⁻¹ * w), heq2, hmul2]
          exact (Finset.mem_filter.mp hu2).2 p hpt
    -- Lower bound |A1| via surj_unitsMap_fiber_card on (ZMod q)ˣ → (ZMod ℓ)ˣ
    have hA1_bd : (Fintype.card (ZMod q)ˣ : ℝ) * (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) ≤
        (A1.card : ℝ) := by
      let w_ℓ : (ZMod ℓ)ˣ := ZMod.unitsMap hℓ_dvd_q w1
      let S_ℓ : Finset (ZMod ℓ)ˣ := Finset.univ.filter (fun z : (ZMod ℓ)ˣ =>
        (z : ZMod ℓ).val ∉ Forb ℓ ∧ ((z⁻¹ * w_ℓ : (ZMod ℓ)ˣ) : ZMod ℓ).val ∉ Forb ℓ)
      have hA1_eq : A1 = Finset.univ.filter (fun u1 : (ZMod q)ˣ => ZMod.unitsMap hℓ_dvd_q u1 ∈ S_ℓ) := by
        ext u1
        simp only [A1, S_ℓ, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod1 : ((ZMod.unitsMap hℓ_dvd_q u1 : (ZMod ℓ)ˣ) : ZMod ℓ).val = (u1 : ZMod q).val % ℓ := by
          have h1 : ((ZMod.unitsMap hℓ_dvd_q u1 : (ZMod ℓ)ˣ) : ZMod ℓ) = ((u1 : ZMod q).val : ZMod ℓ) := by
            change ZMod.castHom hℓ_dvd_q (ZMod ℓ) (u1 : ZMod q) = _
            rw [← map_natCast (ZMod.castHom hℓ_dvd_q (ZMod ℓ)), ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_natCast]
        have hmod2 : (((ZMod.unitsMap hℓ_dvd_q u1)⁻¹ * w_ℓ : (ZMod ℓ)ˣ) : ZMod ℓ).val =
            ((u1⁻¹ * w1 : (ZMod q)ˣ) : ZMod q).val % ℓ := by
          have h1 : (ZMod.unitsMap hℓ_dvd_q u1)⁻¹ * w_ℓ = ZMod.unitsMap hℓ_dvd_q (u1⁻¹ * w1) := by
            dsimp only [w_ℓ]; rw [map_mul, map_inv]
          rw [h1]
          have h2 : ((ZMod.unitsMap hℓ_dvd_q (u1⁻¹ * w1) : (ZMod ℓ)ˣ) : ZMod ℓ) =
              (((u1⁻¹ * w1 : (ZMod q)ˣ) : ZMod q).val : ZMod ℓ) := by
            change ZMod.castHom hℓ_dvd_q (ZMod ℓ) ((u1⁻¹ * w1 : (ZMod q)ˣ) : ZMod q) = _
            rw [← map_natCast (ZMod.castHom hℓ_dvd_q (ZMod ℓ)), ZMod.natCast_zmod_val]
          rw [h2, ZMod.val_natCast]
        rw [hmod1, hmod2]
      have hfib := surj_unitsMap_fiber_card hℓ_dvd_q S_ℓ
      rw [← hA1_eq] at hfib
      have hcard_ℓ : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ_pr]
      -- Bound |S_ℓ| ≥ (ℓ - 1) - 2 * |Forb ℓ|
      have hS_ℓ_ge : (ℓ - 1) - 2 * (Forb ℓ).card ≤ S_ℓ.card := by
        let B1 := Finset.univ.filter (fun z : (ZMod ℓ)ˣ => (z : ZMod ℓ).val ∈ Forb ℓ)
        let B2 := Finset.univ.filter (fun z : (ZMod ℓ)ˣ => ((z⁻¹ * w_ℓ : (ZMod ℓ)ˣ) : ZMod ℓ).val ∈ Forb ℓ)
        have hB1_le : B1.card ≤ (Forb ℓ).card := by
          have hinj : Set.InjOn (fun z : (ZMod ℓ)ˣ => (z : ZMod ℓ).val) (B1 : Set (ZMod ℓ)ˣ) :=
            fun z₁ _ z₂ _ hEq => Units.ext (ZMod.val_injective ℓ hEq)
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card fun r hr => by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr; exact (Finset.mem_filter.mp hz).2
        have hB2_le : B2.card ≤ (Forb ℓ).card := by
          have hinj : Set.InjOn (fun z : (ZMod ℓ)ˣ => ((z⁻¹ * w_ℓ : (ZMod ℓ)ˣ) : ZMod ℓ).val)
              (B2 : Set (ZMod ℓ)ˣ) := fun z₁ _ z₂ _ hEq => by
            have h1 : z₁⁻¹ * w_ℓ = z₂⁻¹ * w_ℓ := Units.ext (ZMod.val_injective ℓ hEq)
            exact inv_injective (mul_right_cancel h1)
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card fun r hr => by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr; exact (Finset.mem_filter.mp hz).2
        have hcov : (Finset.univ : Finset (ZMod ℓ)ˣ) ⊆ S_ℓ ∪ (B1 ∪ B2) := by
          intro z _
          by_cases h1 : (z : ZMod ℓ).val ∈ Forb ℓ
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
          · by_cases h2 : ((z⁻¹ * w_ℓ : (ZMod ℓ)ˣ) : ZMod ℓ).val ∈ Forb ℓ
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
        have htot : Fintype.card (ZMod ℓ)ˣ ≤ S_ℓ.card + B1.card + B2.card := by
          have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          have := Finset.card_union_le B1 B2
          simp only [Finset.card_univ] at *
          omega
        omega
      have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pr.two_le
        linarith
      have hfibR : (A1.card : ℝ) * ((ℓ : ℝ) - 1) = (S_ℓ.card : ℝ) * (Fintype.card (ZMod q)ˣ : ℝ) := by
        have hcast : (A1.card : ℝ) * (Fintype.card (ZMod ℓ)ˣ : ℝ) =
            (S_ℓ.card : ℝ) * (Fintype.card (ZMod q)ˣ : ℝ) := by exact_mod_cast hfib
        rwa [hcard_ℓ, Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one] at hcast
      have hS_ℓ_R : ((ℓ : ℝ) - 1) - 2 * ((Forb ℓ).card : ℝ) ≤ (S_ℓ.card : ℝ) := by
        have h1 : (((ℓ - 1) - 2 * (Forb ℓ).card : ℕ) : ℝ) ≤ (S_ℓ.card : ℝ) := by exact_mod_cast hS_ℓ_ge
        rwa [Nat.cast_sub hℓ_forb, Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1
      have hmul : (Fintype.card (ZMod q)ˣ : ℝ) * (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) * ((ℓ : ℝ) - 1) ≤
          (A1.card : ℝ) * ((ℓ : ℝ) - 1) := by
        rw [hfibR]
        have hrew : (Fintype.card (ZMod q)ˣ : ℝ) * (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) * ((ℓ : ℝ) - 1) =
            (((ℓ : ℝ) - 1) - 2 * ((Forb ℓ).card : ℝ)) * (Fintype.card (ZMod q)ˣ : ℝ) := by
          field_simp [hℓ1_pos.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hS_ℓ_R (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right hmul hℓ1_pos
    -- Combine hA1_bd with IH on (t, M', w2)!
    have hA2_bd := ih w2 ht_dvd_M'
    have hcard_M : (Fintype.card (ZMod M)ˣ : ℝ) =
        (Fintype.card (ZMod q)ˣ : ℝ) * (Fintype.card (ZMod M')ˣ : ℝ) := by
      have h1 : Fintype.card (ZMod M)ˣ = Fintype.card (ZMod q)ˣ * Fintype.card (ZMod M')ˣ := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eU.toEquiv
      exact_mod_cast h1
    have h1_nn : 0 ≤ 1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1) := by
      have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pr.two_le
        linarith
      rw [sub_nonneg, div_le_one hℓ1_pos]
      have : 2 * ((Forb ℓ).card : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hℓ_forb
      rwa [Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one] at this
    have ht_nn : 0 ≤ ∏ p ∈ t, (1 - 2 * ((Forb p).card : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have hps := ht_dvd_M' p hp
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hps.1.two_le
          linarith
        rw [sub_nonneg, div_le_one hp1_pos]
        have : 2 * ((Forb p).card : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hps.2.2
        rwa [Nat.cast_sub hps.1.one_lt.le, Nat.cast_one] at this
    rw [hcard_prod, Nat.cast_mul, Finset.prod_insert hℓt, hcard_M]
    calc (Fintype.card (ZMod q)ˣ : ℝ) * (Fintype.card (ZMod M')ˣ : ℝ) *
          ((1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) *
            ∏ p ∈ t, (1 - 2 * ((Forb p).card : ℝ) / ((p : ℝ) - 1)))
        = ((Fintype.card (ZMod q)ˣ : ℝ) * (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) *
          ((Fintype.card (ZMod M')ˣ : ℝ) * ∏ p ∈ t, (1 - 2 * ((Forb p).card : ℝ) / ((p : ℝ) - 1))) := by ring
      _ ≤ (A1.card : ℝ) * (A2.card : ℝ) :=
          mul_le_mul hA1_bd hA2_bd (mul_nonneg (Nat.cast_nonneg _) ht_nn) (Nat.cast_nonneg _)

/-- **Unit-model probability identity and lower bound (eq. (8.4))**:
For `M_mod = lcm(D₀, ∏_{ℓ ∈ P_sm} ℓ)`, proves BOTH:
1. the exact character-average identity `Prob_mod = |J|⁻¹ ∑_{χ ∈ J} (χ y_*)⁻¹ μ_mod(χ, a₁) μ_mod(χ, a₂)`,
2. the lower bound `(|J| φ(B))⁻¹ ∏_{ℓ ∈ P_sm} (1 - 2 |Forb ℓ| / (ℓ - 1)) ≤ Prob_mod`. -/
private lemma unit_model_lower_bound
    {B D₀ : ℕ} [NeZero B] [NeZero D₀] (hB_D₀ : B ∣ D₀)
    (P_sm : Finset ℕ) (Forb : ℕ → Finset ℕ)
    (hP_sm : ∀ ℓ ∈ P_sm, ℓ.Prime ∧ ℓ ∉ B.primeFactors ∧ 2 * (Forb ℓ).card ≤ ℓ - 1)
    (J : Subgroup (DirichletCharacter ℂ D₀))
    (hJ_B : ∀ η : DirichletCharacter ℂ B, η.changeLevel hB_D₀ ∈ J)
    (a₁ a₂ : ℕ) (ha₁ : Nat.Coprime a₁ B) (_ha₂ : Nat.Coprime a₂ B)
    (y_star : (ZMod D₀)ˣ)
    (hy_B : ZMod.castHom hB_D₀ (ZMod B) (y_star : ZMod D₀) = (a₁ : ZMod B) * (a₂ : ZMod B)) :
    let M_mod := Nat.lcm D₀ (∏ ℓ ∈ P_sm, ℓ)
    haveI : NeZero M_mod := ⟨(Nat.lcm_pos (NeZero.pos D₀)
      (Finset.prod_pos fun ℓ hℓ => (hP_sm ℓ hℓ).1.pos)).ne'⟩
    let μ_mod (χ : DirichletCharacter ℂ D₀) (a : ℕ) : ℂ :=
      ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
        ∑ u : (ZMod M_mod)ˣ, if goodEntry B P_sm Forb a (u : ZMod M_mod).val
          then χ ((u : ZMod M_mod).val : ZMod D₀) else 0
    let Prob_mod : ℝ :=
      ((Fintype.card (ZMod M_mod)ˣ : ℝ) ^ 2)⁻¹ *
        ((Finset.univ.filter (fun uv : (ZMod M_mod)ˣ × (ZMod M_mod)ˣ =>
          (∀ χ ∈ J, χ ((((uv.1 * uv.2 : (ZMod M_mod)ˣ) : ZMod M_mod).val : ZMod D₀)) =
            χ (y_star : ZMod D₀)) ∧
          goodEntry B P_sm Forb a₁ (uv.1 : ZMod M_mod).val ∧
          goodEntry B P_sm Forb a₂ (uv.2 : ZMod M_mod).val)).card : ℝ)
    (Prob_mod : ℂ) = ((Fintype.card J : ℝ) : ℂ)⁻¹ *
        ∑ χ : J, (χ.1 (y_star : ZMod D₀))⁻¹ * μ_mod χ.1 a₁ * μ_mod χ.1 a₂ ∧
    ((Fintype.card J : ℝ) * (B.totient : ℝ))⁻¹ *
        (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) ≤ Prob_mod := by
  intro M_mod μ_mod Prob_mod
  haveI : NeZero M_mod := ⟨(Nat.lcm_pos (NeZero.pos D₀)
    (Finset.prod_pos fun ℓ hℓ => (hP_sm ℓ hℓ).1.pos)).ne'⟩
  have hB_pos : 0 < B := NeZero.pos B
  have hD₀_pos : 0 < D₀ := NeZero.pos D₀
  have hM_pos : 0 < M_mod := NeZero.pos M_mod
  have hD₀_M : D₀ ∣ M_mod := Nat.dvd_lcm_left _ _
  have hB_M : B ∣ M_mod := hB_D₀.trans hD₀_M
  have hφM_pos : (0 : ℝ) < (Fintype.card (ZMod M_mod)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hφM_ne : ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφM_pos.ne'
  have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_ne : ((Fintype.card J : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ_pos.ne'
  -- Helper: χ(u.val) = χ(unitsMap u) for u : (ZMod M_mod)ˣ
  have hχ_map : ∀ (χ : DirichletCharacter ℂ D₀) (u : (ZMod M_mod)ˣ),
      χ ((u : ZMod M_mod).val : ZMod D₀) = χ ((ZMod.unitsMap hD₀_M u : (ZMod D₀)ˣ) : ZMod D₀) := by
    intro χ u; congr 1
    change (((u : ZMod M_mod).val : ℕ) : ZMod D₀) = ZMod.castHom hD₀_M (ZMod D₀) (u : ZMod M_mod)
    rw [← map_natCast (ZMod.castHom hD₀_M (ZMod D₀)), ZMod.natCast_zmod_val]
  -- Helper: (χ y_*)⁻¹ * χ(u1) * χ(u2) = χ(unitsMap(u1 * u2) * y_*⁻¹)
  have hχ_ratio : ∀ (χ : DirichletCharacter ℂ D₀) (u1 u2 : (ZMod M_mod)ˣ),
      (χ (y_star : ZMod D₀))⁻¹ * χ ((u1 : ZMod M_mod).val : ZMod D₀) * χ ((u2 : ZMod M_mod).val : ZMod D₀) =
        χ (((ZMod.unitsMap hD₀_M (u1 * u2) * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) := by
    intro χ u1 u2
    rw [hχ_map, hχ_map, Units.val_mul, map_mul, map_mul, Units.val_mul, map_mul]
    have hinv : χ ((y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀) = (χ (y_star : ZMod D₀))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    rw [hinv]; ring
  -- Part 1: Character-average identity
  have hchar_id : (Prob_mod : ℂ) = ((Fintype.card J : ℝ) : ℂ)⁻¹ *
      ∑ χ : J, (χ.1 (y_star : ZMod D₀))⁻¹ * μ_mod χ.1 a₁ * μ_mod χ.1 a₂ := by
    have hprod_sum : ∀ χ : J,
        (χ.1 (y_star : ZMod D₀))⁻¹ * μ_mod χ.1 a₁ * μ_mod χ.1 a₂ =
        (((Fintype.card (ZMod M_mod)ˣ : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ uv : (ZMod M_mod)ˣ × (ZMod M_mod)ˣ,
            if goodEntry B P_sm Forb a₁ (uv.1 : ZMod M_mod).val ∧
               goodEntry B P_sm Forb a₂ (uv.2 : ZMod M_mod).val
            then χ.1 (((ZMod.unitsMap hD₀_M (uv.1 * uv.2) * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀))
            else 0 := by
      intro χ
      dsimp only [μ_mod]
      rw [show (χ.1 (y_star : ZMod D₀))⁻¹ *
            (((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ * _) *
            (((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ * _) =
          (((Fintype.card (ZMod M_mod)ˣ : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
            ((χ.1 (y_star : ZMod D₀))⁻¹ *
              ((∑ u1 : (ZMod M_mod)ˣ, if goodEntry B P_sm Forb a₁ (u1 : ZMod M_mod).val
                  then χ.1 ((u1 : ZMod M_mod).val : ZMod D₀) else 0) *
               (∑ u2 : (ZMod M_mod)ˣ, if goodEntry B P_sm Forb a₂ (u2 : ZMod M_mod).val
                  then χ.1 ((u2 : ZMod M_mod).val : ZMod D₀) else 0))) by push_cast; ring]
      congr 1
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun uv _ => ?_
      split_ifs with h1 h2 h12 <;> try simp_all
      · rw [← mul_assoc]; exact hχ_ratio χ.1 uv.1 uv.2
    simp_rw [hprod_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc, mul_comm (((Fintype.card J : ℝ) : ℂ)⁻¹), mul_assoc]
    dsimp only [Prob_mod]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    by_cases hgood : goodEntry B P_sm Forb a₁ (uv.1 : ZMod M_mod).val ∧
        goodEntry B P_sm Forb a₂ (uv.2 : ZMod M_mod).val
    · simp only [hgood, ↓reduceIte, and_true]
      rw [sum_subgroup_char_eq J (ZMod.unitsMap hD₀_M (uv.1 * uv.2) * y_star⁻¹)]
      have hiff : (∀ χ ∈ J, χ ((((uv.1 * uv.2 : (ZMod M_mod)ˣ) : ZMod M_mod).val : ZMod D₀)) =
            χ (y_star : ZMod D₀)) ↔
          (∀ χ ∈ J, χ (((ZMod.unitsMap hD₀_M (uv.1 * uv.2) * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) = 1) := by
        refine forall₂_congr fun χ _ => ?_
        rw [hχ_map χ (uv.1 * uv.2), Units.val_mul, map_mul χ]
        have hinv : χ ((y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀) = (χ (y_star : ZMod D₀))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        have hne : χ (y_star : ZMod D₀) ≠ 0 := by
          intro h0; have := dirichlet_norm_eq_one_of_isUnit χ y_star.isUnit; rw [h0, norm_zero] at this; norm_num at this
        rw [hinv, mul_inv_eq_one₀ hne]
      by_cases hall : ∀ χ ∈ J, χ ((((uv.1 * uv.2 : (ZMod M_mod)ˣ) : ZMod M_mod).val : ZMod D₀)) =
          χ (y_star : ZMod D₀)
      · rw [if_pos hall, if_pos (hiff.mp hall), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Nat.cast_one]
      · rw [if_neg hall, if_neg (mt hiff.mpr hall), mul_zero, Nat.cast_zero]
    · simp only [hgood, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, Nat.cast_zero]
  -- Part 2: Exact lower bound on Prob_mod by conditioning on w = uv.1 * uv.2
  refine ⟨hchar_id, ?_⟩
  let W_good : Finset (ZMod M_mod)ˣ := Finset.univ.filter (fun w : (ZMod M_mod)ˣ =>
    ∀ χ ∈ J, χ ((w : ZMod M_mod).val : ZMod D₀) = χ (y_star : ZMod D₀))
  -- Exact count |W_good| * |J| = φ(M_mod)
  have hW_card : (W_good.card : ℝ) * (Fintype.card J : ℝ) = (Fintype.card (ZMod M_mod)ˣ : ℝ) := by
    have hC : ((W_good.card : ℝ) : ℂ) * ((Fintype.card J : ℝ) : ℂ) =
        ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ) := by
      have h1 : ((W_good.card : ℝ) : ℂ) * ((Fintype.card J : ℝ) : ℂ) =
          ∑ w : (ZMod M_mod)ˣ, ∑ χ : J,
            χ.1 (((ZMod.unitsMap hD₀_M w * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) := by
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [sum_subgroup_char_eq J (ZMod.unitsMap hD₀_M w * y_star⁻¹)]
        have hiff : (∀ χ ∈ J, χ ((w : ZMod M_mod).val : ZMod D₀) = χ (y_star : ZMod D₀)) ↔
            (∀ χ ∈ J, χ (((ZMod.unitsMap hD₀_M w * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) = 1) := by
          refine forall₂_congr fun χ _ => ?_
          rw [hχ_map χ w, Units.val_mul, map_mul]
          have hinv : χ ((y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀) = (χ (y_star : ZMod D₀))⁻¹ :=
            eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
          have hne : χ (y_star : ZMod D₀) ≠ 0 := by
            intro h0; have := dirichlet_norm_eq_one_of_isUnit χ y_star.isUnit; rw [h0, norm_zero] at this; norm_num at this
          rw [hinv, mul_inv_eq_one₀ hne]
        by_cases hw : ∀ χ ∈ J, χ ((w : ZMod M_mod).val : ZMod D₀) = χ (y_star : ZMod D₀)
        · rw [if_pos hw, if_pos (hiff.mp hw)]; simp
        · rw [if_neg hw, if_neg (mt hiff.mpr hw)]; simp
      rw [h1, Finset.sum_comm]
      rw [Finset.sum_eq_single (1 : J)]
      · refine (Finset.sum_congr rfl fun w _ =>
          MulChar.one_apply (ZMod.unitsMap hD₀_M w * y_star⁻¹).isUnit).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
      · intro χ _ hχ1
        have hχ_ne : χ.1 ≠ 1 := fun h => hχ1 (Subtype.ext h)
        have hfactor : ∀ w : (ZMod M_mod)ˣ,
            χ.1 (((ZMod.unitsMap hD₀_M w * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) =
              χ.1 ((y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀) * χ.1 ((w : ZMod M_mod).val : ZMod D₀) := fun w => by
          rw [Units.val_mul, map_mul, ← hχ_map, mul_comm]
        rw [Finset.sum_congr rfl fun w _ => hfactor w, ← Finset.mul_sum,
          sum_changeLevel_units_eq_zero hD₀_M hχ_ne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hC)
  -- Every w ∈ W_good satisfies w ≡ a₁ * a₂ [MOD B]
  have hW_modB : ∀ w ∈ W_good, ZMod.castHom hB_M (ZMod B) (w : ZMod M_mod) = (a₁ : ZMod B) * (a₂ : ZMod B) := by
    intro w hw
    have hwJ := (Finset.mem_filter.mp hw).2
    let uB : (ZMod B)ˣ := ZMod.unitsMap hB_M w
    let yB : (ZMod B)ˣ := ZMod.unitsMap hB_D₀ y_star
    have hyB_val : (yB : ZMod B) = (a₁ : ZMod B) * (a₂ : ZMod B) := hy_B
    suffices hEq : uB = yB by
      change (uB : ZMod B) = _; rw [hEq, hyB_val]
    by_contra hne
    -- Separate uB ≠ yB by characters mod B using unit_class_char_expansion
    let a0 : ℕ := (yB : ZMod B).val
    have ha0_cop : Nat.Coprime a0 B := (ZMod.isUnit_iff_coprime a0 B).mp ((ZMod.natCast_zmod_val (yB : ZMod B)).symm ▸ yB.isUnit)
    obtain ⟨c, _, hc_eval⟩ := unit_class_char_expansion (q := B) a0 ha0_cop
    have hη_eq : ∀ η : DirichletCharacter ℂ B, η ((uB : ZMod B).val : ZMod B) = η (a0 : ZMod B) := by
      intro η
      have h1 := hwJ (η.changeLevel hB_D₀) (hJ_B η)
      have hL : (η.changeLevel hB_D₀) ((w : ZMod M_mod).val : ZMod D₀) = η ((uB : ZMod B).val : ZMod B) := by
        rw [hχ_map]
        have hcop_D : IsCoprime (((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀).val : ℤ) D₀ :=
          Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ D₀).mp
            ((ZMod.natCast_zmod_val ((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀)).symm ▸ (ZMod.unitsMap hD₀_M w).isUnit))
        rw [← ZMod.natCast_zmod_val ((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀)]
        have hch := DirichletCharacter.changeLevel_eq_cast_of_dvd' η hB_D₀ hcop_D
        rw [show ((((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀).val : ℤ) : ZMod D₀) =
            (((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀).val : ZMod D₀) by simp,
          show ((((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀).val : ℤ) : ZMod B) =
            (((ZMod.unitsMap hD₀_M w : (ZMod D₀)ˣ) : ZMod D₀).val : ZMod B) by simp] at hch
        rw [hch]; congr 1
        rw [← map_natCast (ZMod.castHom hB_D₀ (ZMod B)), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        change ZMod.castHom hB_D₀ (ZMod B) (ZMod.castHom hD₀_M (ZMod D₀) (w : ZMod M_mod)) = (uB : ZMod B)
        have hcomp : (ZMod.castHom hB_D₀ (ZMod B)).comp (ZMod.castHom hD₀_M (ZMod D₀)) =
            ZMod.castHom hB_M (ZMod B) := Subsingleton.elim _ _
        exact congrArg (fun φ : ZMod M_mod →+* ZMod B => φ (w : ZMod M_mod)) hcomp
      have hR : (η.changeLevel hB_D₀) (y_star : ZMod D₀) = η (a0 : ZMod B) := by
        have hcop_y : IsCoprime ((y_star : ZMod D₀).val : ℤ) D₀ :=
          Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ D₀).mp
            ((ZMod.natCast_zmod_val (y_star : ZMod D₀)).symm ▸ y_star.isUnit))
        rw [← ZMod.natCast_zmod_val (y_star : ZMod D₀)]
        have hch := DirichletCharacter.changeLevel_eq_cast_of_dvd' η hB_D₀ hcop_y
        rw [show (((y_star : ZMod D₀).val : ℤ) : ZMod D₀) = ((y_star : ZMod D₀).val : ZMod D₀) by simp,
          show (((y_star : ZMod D₀).val : ℤ) : ZMod B) = ((y_star : ZMod D₀).val : ZMod B) by simp] at hch
        rw [hch]; congr 1
        rw [← map_natCast (ZMod.castHom hB_D₀ (ZMod B)), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rfl
      rw [← hL, ← hR]; exact h1
    have hsum_eq : (if (uB : ZMod B).val ≡ a0 [MOD B] then (1 : ℂ) else 0) =
        (if a0 ≡ a0 [MOD B] then (1 : ℂ) else 0) := by
      rw [hc_eval, hc_eval]
      exact Finset.sum_congr rfl fun η _ => by rw [hη_eq η]
    rw [if_pos Nat.ModEq.rfl] at hsum_eq
    have hmod : (uB : ZMod B).val ≡ a0 [MOD B] := by
      by_contra hnot; rw [if_neg hnot] at hsum_eq; exact zero_ne_one hsum_eq
    apply hne; apply Units.ext
    rw [← ZMod.natCast_zmod_val (uB : ZMod B), ← ZMod.natCast_zmod_val (yB : ZMod B)]
    exact (ZMod.natCast_eq_natCast_iff _ _ B).mpr hmod
  -- For each fixed w ∈ W_good, count good u₁ ∈ (ZMod M_mod)ˣ!
  have hfiber_w : ∀ w ∈ W_good,
      (Fintype.card (ZMod M_mod)ˣ : ℝ) * (B.totient : ℝ)⁻¹ *
          (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) ≤
        ((Finset.univ.filter (fun u1 : (ZMod M_mod)ˣ =>
          goodEntry B P_sm Forb a₁ (u1 : ZMod M_mod).val ∧
          goodEntry B P_sm Forb a₂ ((u1⁻¹ * w : (ZMod M_mod)ˣ) : ZMod M_mod).val)).card : ℝ) := by
    intro w hw
    -- Split M_mod = M_B * M_other with M_B = sPart B.primeFactors M_mod
    set M_B := sPart B.primeFactors M_mod
    have hMB_pos : 0 < M_B := sPart_pos _ _
    have hMB_dvd : M_B ∣ M_mod := sPart_dvd _ hM_pos.ne'
    have hB_dvd_MB : B ∣ M_B := by
      rw [← Nat.factorization_le_iff_dvd hB_pos.ne' hMB_pos.ne']
      intro p
      by_cases hp : p ∈ B.primeFactors
      · rw [sPart_factorization_eq hp (Nat.prime_of_mem_primeFactors hp)]
        exact (Nat.factorization_le_iff_dvd hB_pos.ne' hM_pos.ne').mpr hB_M p
      · by_cases hpr : p.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hB_pos.ne'⟩)]
          exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime B hpr]
          exact Nat.zero_le _
    set M_other := M_mod / M_B
    have hprod_M : M_B * M_other = M_mod := Nat.mul_div_cancel' hMB_dvd
    have hMo_pos : 0 < M_other := Nat.div_pos (Nat.le_of_dvd hM_pos hMB_dvd) hMB_pos
    haveI : NeZero M_B := ⟨hMB_pos.ne'⟩
    haveI : NeZero M_other := ⟨hMo_pos.ne'⟩
    have hcop_BMo : Nat.Coprime M_B M_other := by
      refine Nat.coprime_of_dvd fun p hp hpMB hpMo => ?_
      have hp_in : p ∈ B.primeFactors := by
        by_contra hnot
        have h0 : M_B.factorization p = 0 := sPart_factorization_eq_zero hnot
        have hpos : 0 < M_B.factorization p := hp.factorization_pos_of_dvd hMB_pos.ne' hpMB
        omega
      have hfac := congrArg (fun n => n.factorization p) hprod_M
      rw [Nat.factorization_mul hMB_pos.ne' hMo_pos.ne', Finsupp.add_apply,
        sPart_factorization_eq hp_in hp] at hfac
      have hpos : 0 < M_other.factorization p := hp.factorization_pos_of_dvd hMo_pos.ne' hpMo
      omega
    have hMo_dvd : M_other ∣ M_mod := ⟨M_B, hprod_M.symm.trans (mul_comm _ _)⟩
    -- CRT isomorphism (ZMod M_mod)ˣ ≃* (ZMod M_B)ˣ × (ZMod M_other)ˣ
    let eR : ZMod M_mod ≃+* ZMod M_B × ZMod M_other :=
      (ZMod.ringEquivCongr hprod_M.symm).trans (ZMod.chineseRemainder hcop_BMo)
    let eU : (ZMod M_mod)ˣ ≃* (ZMod M_B)ˣ × (ZMod M_other)ˣ :=
      (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
    have heU_fst : ∀ u : (ZMod M_mod)ˣ, (eU u).1 = ZMod.unitsMap hMB_dvd u := fun u => Units.ext <| by
      have hcomp : (RingHom.fst (ZMod M_B) (ZMod M_other)).comp eR.toRingHom = ZMod.castHom hMB_dvd (ZMod M_B) :=
        Subsingleton.elim _ _
      exact congrArg (fun φ : ZMod M_mod →+* ZMod M_B => φ (u : ZMod M_mod)) hcomp
    have heU_snd : ∀ u : (ZMod M_mod)ˣ, (eU u).2 = ZMod.unitsMap hMo_dvd u := fun u => Units.ext <| by
      have hcomp : (RingHom.snd (ZMod M_B) (ZMod M_other)).comp eR.toRingHom = ZMod.castHom hMo_dvd (ZMod M_other) :=
        Subsingleton.elim _ _
      exact congrArg (fun φ : ZMod M_mod →+* ZMod M_other => φ (u : ZMod M_mod)) hcomp
    -- Every ℓ ∈ P_sm divides M_other
    have hP_sm_Mo : ∀ ℓ ∈ P_sm, ℓ.Prime ∧ ℓ ∣ M_other ∧ 2 * (Forb ℓ).card ≤ ℓ - 1 := by
      intro ℓ hℓ
      have hs := hP_sm ℓ hℓ
      have hℓ_M : ℓ ∣ M_mod := (Finset.dvd_prod_of_mem id hℓ).trans (Nat.dvd_lcm_right D₀ _)
      have hcop_ℓMB : Nat.Coprime ℓ M_B := by
        refine hs.1.coprime_iff_not_dvd.mpr fun hd => ?_
        have hpos : 0 < M_B.factorization ℓ := hs.1.factorization_pos_of_dvd hMB_pos.ne' hd
        have h0 : M_B.factorization ℓ = 0 := sPart_factorization_eq_zero hs.2.1
        omega
      exact ⟨hs.1, hcop_ℓMB.dvd_of_dvd_mul_left (hprod_M.symm ▸ hℓ_M), hs.2.2⟩
    let u_a1 : (ZMod B)ˣ := ZMod.unitOfCoprime a₁ ha₁
    let S1 : Finset (ZMod M_B)ˣ := Finset.univ.filter (fun z : (ZMod M_B)ˣ =>
      ZMod.unitsMap hB_dvd_MB z = u_a1)
    let w_o : (ZMod M_other)ˣ := (eU w).2
    let S2 : Finset (ZMod M_other)ˣ := Finset.univ.filter (fun z : (ZMod M_other)ˣ =>
      ∀ ℓ ∈ P_sm, (z : ZMod M_other).val % ℓ ∉ Forb ℓ ∧
        ((z⁻¹ * w_o : (ZMod M_other)ˣ) : ZMod M_other).val % ℓ ∉ Forb ℓ)
    -- Show every (z1, z2) ∈ S1 ×ˢ S2 maps via eU.symm to a good u1
    have hsub_card : S1.card * S2.card ≤
        (Finset.univ.filter (fun u1 : (ZMod M_mod)ˣ =>
          goodEntry B P_sm Forb a₁ (u1 : ZMod M_mod).val ∧
          goodEntry B P_sm Forb a₂ ((u1⁻¹ * w : (ZMod M_mod)ˣ) : ZMod M_mod).val)).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p => eU.symm p) ?_ (fun _ _ _ _ h => eU.symm.injective h)
      intro ⟨z1, z2⟩ hp
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hp
      set u1 := eU.symm (z1, z2)
      have hu1_1 : ZMod.unitsMap hMB_dvd u1 = z1 := by rw [← heU_fst, eU.apply_symm_apply]
      have hu1_2 : ZMod.unitsMap hMo_dvd u1 = z2 := by rw [← heU_snd, eU.apply_symm_apply]
      have hcast_u1_B : ZMod.castHom hB_M (ZMod B) (u1 : ZMod M_mod) = (a₁ : ZMod B) := by
        have hcomp : (ZMod.castHom hB_dvd_MB (ZMod B)).comp (ZMod.castHom hMB_dvd (ZMod M_B)) =
            ZMod.castHom hB_M (ZMod B) := Subsingleton.elim _ _
        rw [← hcomp, RingHom.comp_apply]
        change ((ZMod.unitsMap hB_dvd_MB (ZMod.unitsMap hMB_dvd u1) : (ZMod B)ˣ) : ZMod B) = _
        rw [hu1_1, (Finset.mem_filter.mp hz1).2, ZMod.coe_unitOfCoprime]
      have hu1_modB : (u1 : ZMod M_mod).val ≡ a₁ [MOD B] :=
        (ZMod.natCast_eq_natCast_iff _ _ B).mp (by
          rw [← map_natCast (ZMod.castHom hB_M (ZMod B)), ZMod.natCast_zmod_val, hcast_u1_B])
      have hu2_modB : ((u1⁻¹ * w : (ZMod M_mod)ˣ) : ZMod M_mod).val ≡ a₂ [MOD B] := by
        have ha1_u : IsUnit (a₁ : ZMod B) := (ZMod.isUnit_iff_coprime a₁ B).mpr ha₁
        apply (ZMod.natCast_eq_natCast_iff _ _ B).mp
        apply ha1_u.mul_left_cancel
        conv_lhs =>
          rw [← hcast_u1_B,
            ← map_natCast (ZMod.castHom hB_M (ZMod B)) ((u1⁻¹ * w : (ZMod M_mod)ˣ) : ZMod M_mod).val,
            ZMod.natCast_zmod_val, ← map_mul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
        exact hW_modB w hw
      have hmod_Mo : ∀ (u : (ZMod M_mod)ˣ) (ℓ : ℕ), ℓ ∈ P_sm →
          (u : ZMod M_mod).val % ℓ = ((ZMod.unitsMap hMo_dvd u : (ZMod M_other)ˣ) : ZMod M_other).val % ℓ := by
        intro u ℓ hℓ
        have h1 : ((ZMod.unitsMap hMo_dvd u : (ZMod M_other)ˣ) : ZMod M_other).val ≡
            (u : ZMod M_mod).val [MOD M_other] :=
          (ZMod.natCast_eq_natCast_iff _ _ M_other).mp (by
            rw [ZMod.natCast_zmod_val]
            change ZMod.castHom hMo_dvd (ZMod M_other) (u : ZMod M_mod) = _
            rw [← map_natCast (ZMod.castHom hMo_dvd (ZMod M_other)), ZMod.natCast_zmod_val])
        exact (h1.of_dvd (hP_sm_Mo ℓ hℓ).2.1).symm
      have hu2_2 : ZMod.unitsMap hMo_dvd (u1⁻¹ * w) = z2⁻¹ * w_o := by
        rw [map_mul, map_inv, hu1_2, ← heU_snd]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu1_modB, fun ℓ hℓ => ?_⟩,
        ⟨hu2_modB, fun ℓ hℓ => ?_⟩⟩
      · rw [hmod_Mo u1 ℓ hℓ, hu1_2]; exact ((Finset.mem_filter.mp hz2).2 ℓ hℓ).1
      · rw [hmod_Mo (u1⁻¹ * w) ℓ hℓ, hu2_2]; exact ((Finset.mem_filter.mp hz2).2 ℓ hℓ).2
    -- Exact |S1| = φ(M_B) / φ(B) and lower bound on |S2| via crt_avoid_forb_card
    have hS1_eq : (S1.card : ℝ) * (B.totient : ℝ) = (Fintype.card (ZMod M_B)ˣ : ℝ) := by
      have h1 := surj_unitsMap_fiber_card hB_dvd_MB ({u_a1} : Finset (ZMod B)ˣ)
      have hS1' : S1 = Finset.univ.filter (fun z : (ZMod M_B)ˣ => ZMod.unitsMap hB_dvd_MB z ∈ ({u_a1} : Finset _)) := by
        ext z; simp [S1]
      rw [← hS1', Finset.card_singleton, one_mul, ZMod.card_units_eq_totient] at h1
      exact_mod_cast h1
    have hS2_bd : (Fintype.card (ZMod M_other)ˣ : ℝ) *
        (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) ≤ (S2.card : ℝ) :=
      crt_avoid_forb_card Forb P_sm w_o hP_sm_Mo
    have hcard_split : (Fintype.card (ZMod M_mod)ˣ : ℝ) =
        (Fintype.card (ZMod M_B)ˣ : ℝ) * (Fintype.card (ZMod M_other)ˣ : ℝ) := by
      have h1 : Fintype.card (ZMod M_mod)ˣ = Fintype.card (ZMod M_B)ˣ * Fintype.card (ZMod M_other)ˣ := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eU.toEquiv
      exact_mod_cast h1
    have hφB_pos : (0 : ℝ) < (B.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hB_pos)
    have hS1_val : (S1.card : ℝ) = (Fintype.card (ZMod M_B)ˣ : ℝ) * (B.totient : ℝ)⁻¹ := by
      rw [← hS1_eq, mul_assoc, mul_inv_cancel₀ hφB_pos.ne', mul_one]
    have hsubR : (S1.card : ℝ) * (S2.card : ℝ) ≤
        ((Finset.univ.filter (fun u1 : (ZMod M_mod)ˣ =>
          goodEntry B P_sm Forb a₁ (u1 : ZMod M_mod).val ∧
          goodEntry B P_sm Forb a₂ ((u1⁻¹ * w : (ZMod M_mod)ˣ) : ZMod M_mod).val)).card : ℝ) := by
      exact_mod_cast hsub_card
    calc (Fintype.card (ZMod M_mod)ˣ : ℝ) * (B.totient : ℝ)⁻¹ *
            (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)))
        = ((Fintype.card (ZMod M_B)ˣ : ℝ) * (B.totient : ℝ)⁻¹) *
            ((Fintype.card (ZMod M_other)ˣ : ℝ) *
              (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)))) := by rw [hcard_split]; ring
      _ ≤ (S1.card : ℝ) * (S2.card : ℝ) := by
          rw [← hS1_val]; exact mul_le_mul_of_nonneg_left hS2_bd (Nat.cast_nonneg _)
      _ ≤ _ := hsubR
  -- Re-index (u1, u2) ↔ (u1, w = u1 * u2) and sum hfiber_w over w ∈ W_good!
  have hreindex :
      (Finset.univ.filter (fun uv : (ZMod M_mod)ˣ × (ZMod M_mod)ˣ =>
        (∀ χ ∈ J, χ ((((uv.1 * uv.2 : (ZMod M_mod)ˣ) : ZMod M_mod).val : ZMod D₀)) =
          χ (y_star : ZMod D₀)) ∧
        goodEntry B P_sm Forb a₁ (uv.1 : ZMod M_mod).val ∧
        goodEntry B P_sm Forb a₂ (uv.2 : ZMod M_mod).val)).card =
      ∑ w ∈ W_good, (Finset.univ.filter (fun u1 : (ZMod M_mod)ˣ =>
        goodEntry B P_sm Forb a₁ (u1 : ZMod M_mod).val ∧
        goodEntry B P_sm Forb a₂ ((u1⁻¹ * w : (ZMod M_mod)ˣ) : ZMod M_mod).val)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun uv _ => ⟨uv.1 * uv.2, uv.1⟩) ?_ ?_ ?_
    · intro ⟨u1, u2⟩ huv
      obtain ⟨hJ', hg1, hg2⟩ := (Finset.mem_filter.mp huv).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1, ?_⟩⟩
      simpa [← mul_assoc] using hg2
    · intro ⟨u1, u2⟩ _ ⟨v1, v2⟩ _ hEq
      have h1 : u1 = v1 := congrArg Sigma.snd hEq
      subst h1
      have h2 : u1 * u2 = u1 * v2 := congrArg Sigma.fst hEq
      exact Prod.ext rfl (mul_left_cancel h2)
    · intro ⟨w, u1⟩ hmem
      obtain ⟨hw, hu1⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hu1).2
      refine ⟨(u1, u1⁻¹ * w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hg1, hg2⟩, ?_⟩
      · simpa [← mul_assoc] using (Finset.mem_filter.mp hw).2
      · ext <;> simp [← mul_assoc]
  have hsum_ge :
      ((W_good.card : ℝ) * (Fintype.card (ZMod M_mod)ˣ : ℝ)) * (B.totient : ℝ)⁻¹ *
          (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) ≤
      ((Finset.univ.filter (fun uv : (ZMod M_mod)ˣ × (ZMod M_mod)ˣ =>
        (∀ χ ∈ J, χ ((((uv.1 * uv.2 : (ZMod M_mod)ˣ) : ZMod M_mod).val : ZMod D₀)) =
          χ (y_star : ZMod D₀)) ∧
        goodEntry B P_sm Forb a₁ (uv.1 : ZMod M_mod).val ∧
        goodEntry B P_sm Forb a₂ (uv.2 : ZMod M_mod).val)).card : ℝ) := by
    rw [hreindex, Nat.cast_sum]
    calc ((W_good.card : ℝ) * (Fintype.card (ZMod M_mod)ˣ : ℝ)) * (B.totient : ℝ)⁻¹ *
            (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)))
        = ∑ _w ∈ W_good, (Fintype.card (ZMod M_mod)ˣ : ℝ) * (B.totient : ℝ)⁻¹ *
            (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hfiber_w
  have hW_val : (W_good.card : ℝ) = (Fintype.card (ZMod M_mod)ˣ : ℝ) * (Fintype.card J : ℝ)⁻¹ := by
    rw [← hW_card, mul_assoc, mul_inv_cancel₀ hJ_pos.ne', mul_one]
  dsimp only [Prob_mod]
  have hrew : ((Fintype.card J : ℝ) * (B.totient : ℝ))⁻¹ *
        (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) =
      ((Fintype.card (ZMod M_mod)ˣ : ℝ) ^ 2)⁻¹ *
        (((W_good.card : ℝ) * (Fintype.card (ZMod M_mod)ˣ : ℝ)) * (B.totient : ℝ)⁻¹ *
          (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)))) := by
    rw [hW_val, mul_inv]
    field_simp [hφM_pos.ne', hJ_pos.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Single residue-class comparison between primes in `P_R = (R₀/2, R₀]` and uniform units
modulo `M_mod`, twisted by any `χ : DirichletCharacter ℂ D₀`. -/
private lemma char_class_prime_vs_model_diff
    {C_dir : ℝ} (hC_dir : 0 < C_dir)
    (hDir_bd : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod m)‖ ≤
        C_dir * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m : ℝ) * x))
    {R₀ D₀ q_A M_mod c : ℕ} [NeZero D₀] [NeZero q_A] [NeZero M_mod]
    (hR₀ : 100 ≤ R₀) (hR₀_even : Even R₀)
    (hD₀_M : D₀ ∣ M_mod) (hqA_M : q_A ∣ M_mod)
    (hc : Nat.Coprime c q_A)
    (hPR_pos : 0 < (((Finset.range (R₀ + 1)).filter Nat.Prime).filter
      (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))).card)
    (hPR_cop : ∀ p ∈ ((Finset.range (R₀ + 1)).filter Nat.Prime).filter
      (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ)), Nat.Coprime p q_A)
    (χ : DirichletCharacter ℂ D₀) :
    let P_R := ((Finset.range (R₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))
    let Q := Nat.lcm D₀ q_A
    ‖((P_R.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_R, if p ≡ c [MOD q_A] then χ (p : ZMod D₀) else 0) -
      ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
        (∑ u : (ZMod M_mod)ˣ, if (u : ZMod M_mod).val ≡ c [MOD q_A]
          then χ ((u : ZMod M_mod).val : ZMod D₀) else 0)‖ ≤
      (2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
        2 * Real.log (Q : ℝ)) / (P_R.card : ℝ) := by
  intro P_R Q
  have hD₀_pos : 0 < D₀ := NeZero.pos D₀
  have hqA_pos : 0 < q_A := NeZero.pos q_A
  have hQ_pos : 0 < Q := Nat.lcm_pos hD₀_pos hqA_pos
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  have hD₀_Q : D₀ ∣ Q := Nat.dvd_lcm_left _ _
  have hqA_Q : q_A ∣ Q := Nat.dvd_lcm_right _ _
  have hQ_M : Q ∣ M_mod := Nat.lcm_dvd hD₀_M hqA_M
  obtain ⟨coeff, hcoeff_norm, hcoeff_eval⟩ := unit_class_char_expansion (q := q_A) c hc
  -- Helper: χ(n) * ψ(n) = (χ.changeLevel * ψ.changeLevel)(n) whenever Coprime n q_A
  have hlift_mul : ∀ (ψ : DirichletCharacter ℂ q_A) (n : ℕ), Nat.Coprime n q_A →
      χ (n : ZMod D₀) * ψ (n : ZMod q_A) =
        (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) (n : ZMod Q) := by
    intro ψ n hnq
    by_cases hnD : Nat.Coprime n D₀
    · have hnQ : Nat.Coprime n Q := by
        refine Nat.coprime_of_dvd fun r hr hrn hrQ => ?_
        have hrDq : r ∣ D₀ * q_A := hrQ.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        rcases hr.dvd_mul.mp hrDq with hrD | hrq
        · exact hr.not_dvd_one ((Nat.dvd_gcd hrn hrD).trans (by rw [hnD.gcd_eq_one]))
        · exact hr.not_dvd_one ((Nat.dvd_gcd hrn hrq).trans (by rw [hnq.gcd_eq_one]))
      have hnQ_int : IsCoprime (n : ℤ) Q := Nat.isCoprime_iff_coprime.mpr hnQ
      rw [MulChar.mul_apply,
        show (χ.changeLevel hD₀_Q) (n : ZMod Q) = χ (n : ZMod D₀) by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hD₀_Q hnQ_int,
        show (ψ.changeLevel hqA_Q) (n : ZMod Q) = ψ (n : ZMod q_A) by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hqA_Q hnQ_int]
    · have hnotQ : ¬ Nat.Coprime n Q := fun h => hnD (h.coprime_dvd_right hD₀_Q)
      rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n D₀).mp hnD), zero_mul,
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n Q).mp hnotQ)]
  -- Expand both sums using hcoeff_eval
  have hT_pr : ((P_R.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_R, if p ≡ c [MOD q_A] then χ (p : ZMod D₀) else 0) =
      ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
        (((P_R.card : ℝ) : ℂ)⁻¹ * ∑ p ∈ P_R, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) (p : ZMod Q)) := by
    have h1 : (∑ p ∈ P_R, if p ≡ c [MOD q_A] then χ (p : ZMod D₀) else 0) =
        ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
          ∑ p ∈ P_R, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) (p : ZMod Q) := by
      have hterm : ∀ p ∈ P_R, (if p ≡ c [MOD q_A] then χ (p : ZMod D₀) else 0) =
          ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
            (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) (p : ZMod Q) := by
        intro p hp
        calc (if p ≡ c [MOD q_A] then χ (p : ZMod D₀) else 0)
            = (if p ≡ c [MOD q_A] then (1 : ℂ) else 0) * χ (p : ZMod D₀) := by split_ifs <;> simp
          _ = (∑ ψ : DirichletCharacter ℂ q_A, coeff ψ * ψ (p : ZMod q_A)) * χ (p : ZMod D₀) := by
              rw [hcoeff_eval p]
          _ = ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ * (χ (p : ZMod D₀) * ψ (p : ZMod q_A)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ψ _ => by ring
          _ = _ := Finset.sum_congr rfl fun ψ _ => by rw [hlift_mul ψ p (hPR_cop p hp)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ψ _ => (Finset.mul_sum _ _ _).symm
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have hT_mod : ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
      (∑ u : (ZMod M_mod)ˣ, if (u : ZMod M_mod).val ≡ c [MOD q_A]
        then χ ((u : ZMod M_mod).val : ZMod D₀) else 0) =
      ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
        (((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
          ∑ u : (ZMod M_mod)ˣ, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) ((u : ZMod M_mod).val : ZMod Q)) := by
    have h1 : (∑ u : (ZMod M_mod)ˣ, if (u : ZMod M_mod).val ≡ c [MOD q_A]
          then χ ((u : ZMod M_mod).val : ZMod D₀) else 0) =
        ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
          ∑ u : (ZMod M_mod)ˣ, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) ((u : ZMod M_mod).val : ZMod Q) := by
      have hterm : ∀ u : (ZMod M_mod)ˣ,
          (if (u : ZMod M_mod).val ≡ c [MOD q_A] then χ ((u : ZMod M_mod).val : ZMod D₀) else 0) =
          ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
            (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) ((u : ZMod M_mod).val : ZMod Q) := by
        intro u
        have hu_cop : Nat.Coprime (u : ZMod M_mod).val q_A :=
          ((ZMod.isUnit_iff_coprime (u : ZMod M_mod).val M_mod).mp
            ((ZMod.natCast_zmod_val (u : ZMod M_mod)).symm ▸ u.isUnit)).coprime_dvd_right hqA_M
        calc (if (u : ZMod M_mod).val ≡ c [MOD q_A] then χ ((u : ZMod M_mod).val : ZMod D₀) else 0)
            = (if (u : ZMod M_mod).val ≡ c [MOD q_A] then (1 : ℂ) else 0) *
                χ ((u : ZMod M_mod).val : ZMod D₀) := by split_ifs <;> simp
          _ = (∑ ψ : DirichletCharacter ℂ q_A, coeff ψ * ψ ((u : ZMod M_mod).val : ZMod q_A)) *
                χ ((u : ZMod M_mod).val : ZMod D₀) := by rw [hcoeff_eval _]
          _ = ∑ ψ : DirichletCharacter ℂ q_A, coeff ψ *
                (χ ((u : ZMod M_mod).val : ZMod D₀) * ψ ((u : ZMod M_mod).val : ZMod q_A)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ψ _ => by ring
          _ = _ := Finset.sum_congr rfl fun ψ _ => by rw [hlift_mul ψ _ hu_cop]
      rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ψ _ => (Finset.mul_sum _ _ _).symm
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  -- Bound the mean difference for each ξ : DirichletCharacter ℂ Q
  have hξ_bd : ∀ ξ : DirichletCharacter ℂ Q,
      ‖((P_R.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_R, ξ (p : ZMod Q)) -
        ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
          (∑ u : (ZMod M_mod)ˣ, ξ ((u : ZMod M_mod).val : ZMod Q))‖ ≤
        (2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
          2 * Real.log (Q : ℝ)) / (P_R.card : ℝ) := by
    intro ξ
    have hPR_R : (0 : ℝ) < (P_R.card : ℝ) := Nat.cast_pos.mpr hPR_pos
    have hR₀_ge10 : (10 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (by omega : 10 ≤ R₀)
    have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q from hQ_pos)
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
    have hlogQR_nn : 0 ≤ Real.log ((Q : ℝ) * (R₀ : ℝ)) :=
      Real.log_nonneg (by nlinarith only [hQ_ge1, hR₀_ge10])
    have hlogR_nn : 0 ≤ Real.log (R₀ : ℝ) := Real.log_nonneg (by linarith)
    by_cases hξ1 : ξ = 1
    · subst hξ1
      have hmod1 : ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
          (∑ u : (ZMod M_mod)ˣ, (1 : DirichletCharacter ℂ Q) ((u : ZMod M_mod).val : ZMod Q)) = 1 := by
        have hterm : ∀ u : (ZMod M_mod)ˣ,
            (1 : DirichletCharacter ℂ Q) ((u : ZMod M_mod).val : ZMod Q) = 1 := fun u =>
          MulChar.one_apply ((ZMod.isUnit_iff_coprime (u : ZMod M_mod).val Q).mpr
            (((ZMod.isUnit_iff_coprime (u : ZMod M_mod).val M_mod).mp
              ((ZMod.natCast_zmod_val (u : ZMod M_mod)).symm ▸ u.isUnit)).coprime_dvd_right hQ_M))
        rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Complex.ofReal_natCast]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr Fintype.card_pos).ne')
      rw [hmod1]
      have hpr_diff : ((P_R.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_R, (1 : DirichletCharacter ℂ Q) (p : ZMod Q)) - 1 =
          -(((P_R.card : ℝ) : ℂ)⁻¹ * ((P_R.filter (fun p => ¬ Nat.Coprime p Q)).card : ℂ)) := by
        have h1 : (1 : ℂ) = ((P_R.card : ℝ) : ℂ)⁻¹ * (∑ _p ∈ P_R, (1 : ℂ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.ofReal_natCast,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hPR_R.ne')]
        conv_lhs => rw [h1]
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg]
        congr 1
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hc' : Nat.Coprime p Q
        · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p Q).mpr hc'), if_neg (not_not.mpr hc')]; simp
        · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p Q).mp hc'), if_pos hc']; simp
      rw [hpr_diff, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hPR_R.le,
        Complex.norm_natCast, inv_mul_eq_div]
      have hsub : P_R.filter (fun p => ¬ Nat.Coprime p Q) ⊆ Q.primeFactors := fun p hp => by
        obtain ⟨hpR, hnc⟩ := Finset.mem_filter.mp hp
        have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
        exact Nat.mem_primeFactors.mpr ⟨hpr, by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), hQ_pos.ne'⟩
      have hcard_le : ((P_R.filter (fun p => ¬ Nat.Coprime p Q)).card : ℝ) ≤ 2 * Real.log (Q : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (primeFactors_card_le_two_log hQ_pos)
      refine div_le_div_of_nonneg_right ?_ hPR_R.le
      have h0 : 0 ≤ 2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) :=
        by positivity
      linarith only [hcard_le, h0]
    · rw [sum_changeLevel_units_eq_zero hQ_M hξ1, mul_zero, sub_zero,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hPR_R.le, inv_mul_eq_div]
      -- Split P_R = {p ≤ R₀} \ {p ≤ R₀ / 2}
      obtain ⟨k, hk⟩ := hR₀_even
      have hfl_half : ⌊(R₀ : ℝ) / 2⌋₊ = k := by
        have hcast : (R₀ : ℝ) / 2 = (k : ℝ) := by rw [hk]; push_cast; ring
        rw [hcast, Nat.floor_natCast]
      have hfl_R₀ : ⌊(R₀ : ℝ)⌋₊ = R₀ := Nat.floor_natCast R₀
      have hsub_PR : (Finset.range (k + 1)).filter Nat.Prime ⊆ (Finset.range (R₀ + 1)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      have hPR_sdiff : P_R = (Finset.range (R₀ + 1)).filter Nat.Prime \ (Finset.range (k + 1)).filter Nat.Prime := by
        ext p
        simp only [P_R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
        have hcast : (R₀ : ℝ) / 2 = (k : ℝ) := by rw [hk]; push_cast; ring
        rw [hcast]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hgt⟩
          have hk_lt : k < p := by exact_mod_cast hgt
          exact ⟨⟨hp1, hp2⟩, fun h => by omega⟩
        · rintro ⟨⟨hp1, hp2⟩, hnot⟩
          have hk_lt : k < p := by by_contra hle; exact hnot ⟨by omega, hp2⟩
          exact ⟨⟨hp1, hp2⟩, by exact_mod_cast hk_lt⟩
      have hsum_sdiff : (∑ p ∈ P_R, ξ (p : ZMod Q)) =
          (∑ p ∈ (Finset.range (R₀ + 1)).filter Nat.Prime, ξ (p : ZMod Q)) -
          (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, ξ (p : ZMod Q)) := by
        rw [hPR_sdiff, Finset.sum_sdiff_eq_sub hsub_PR]
      rw [hsum_sdiff]
      have hbd1 := hDir_bd Q ξ hξ1 (R₀ : ℝ) hR₀_ge10
      rw [hfl_R₀] at hbd1
      have hR₀100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
      have hbd2 := hDir_bd Q ξ hξ1 ((R₀ : ℝ) / 2) (by linarith only [hR₀100])
      rw [hfl_half] at hbd2
      have hbd2_le : C_dir * Real.sqrt ((R₀ : ℝ) / 2) * (Real.log ((R₀ : ℝ) / 2)) ^ 3 *
            Real.log ((Q : ℝ) * ((R₀ : ℝ) / 2)) ≤
          C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) := by
        have hR2_pos : (0 : ℝ) < (R₀ : ℝ) / 2 := by linarith only [hR₀100]
        have hR2_le : (R₀ : ℝ) / 2 ≤ (R₀ : ℝ) := by linarith only [hR₀100]
        have hs1 : Real.sqrt ((R₀ : ℝ) / 2) ≤ Real.sqrt (R₀ : ℝ) := Real.sqrt_le_sqrt hR2_le
        have hs2 : (Real.log ((R₀ : ℝ) / 2)) ^ 3 ≤ (Real.log (R₀ : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hR₀100]))
            (Real.log_le_log hR2_pos hR2_le) 3
        have hs3 : Real.log ((Q : ℝ) * ((R₀ : ℝ) / 2)) ≤ Real.log ((Q : ℝ) * (R₀ : ℝ)) :=
          Real.log_le_log (mul_pos (Nat.cast_pos.mpr hQ_pos) hR2_pos)
            (mul_le_mul_of_nonneg_left hR2_le (Nat.cast_nonneg Q))
        have hlog2_nn : 0 ≤ Real.log ((Q : ℝ) * ((R₀ : ℝ) / 2)) :=
          Real.log_nonneg (by nlinarith only [hQ_ge1, hR₀100])
        have hlogR2_nn : 0 ≤ Real.log ((R₀ : ℝ) / 2) := Real.log_nonneg (by linarith only [hR₀100])
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs1 hC_dir.le) hs2 (by positivity) (by positivity))
          hs3 hlog2_nn (by positivity)
      refine div_le_div_of_nonneg_right ?_ hPR_R.le
      have htri := norm_sub_le (∑ p ∈ (Finset.range (R₀ + 1)).filter Nat.Prime, ξ (p : ZMod Q))
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, ξ (p : ZMod Q))
      linarith only [htri, hbd1, hbd2, hbd2_le, hlogQ_nn]
  -- Combine via triangle inequality and ∑ ‖coeff ψ‖ = 1!
  rw [hT_pr, hT_mod, ← Finset.sum_sub_distrib]
  calc ‖∑ ψ : DirichletCharacter ℂ q_A,
          (coeff ψ * (((P_R.card : ℝ) : ℂ)⁻¹ * ∑ p ∈ P_R, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) (p : ZMod Q)) -
           coeff ψ * (((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
            ∑ u : (ZMod M_mod)ˣ, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) ((u : ZMod M_mod).val : ZMod Q)))‖
      ≤ ∑ ψ : DirichletCharacter ℂ q_A, ‖coeff ψ‖ *
          ‖((P_R.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_R, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) (p : ZMod Q)) -
           ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
            (∑ u : (ZMod M_mod)ˣ, (χ.changeLevel hD₀_Q * ψ.changeLevel hqA_Q) ((u : ZMod M_mod).val : ZMod Q))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
        rw [← mul_sub, norm_mul]
    _ ≤ ∑ ψ : DirichletCharacter ℂ q_A, ‖coeff ψ‖ *
          ((2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
            2 * Real.log (Q : ℝ)) / (P_R.card : ℝ)) :=
        Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left (hξ_bd _) (norm_nonneg _)
    _ = (∑ ψ : DirichletCharacter ℂ q_A, ‖coeff ψ‖) *
          ((2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
            2 * Real.log (Q : ℝ)) / (P_R.card : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hcoeff_norm, one_mul]

/-- Uniform Bonferroni truncation comparison between the prime mean `μ_pr(χ, a)` and the
unit-model mean `μ_mod(χ, a)` for every `χ : DirichletCharacter ℂ D₀` (Section 8.2). -/
private lemma single_entry_mean_diff
    {C_dir : ℝ} (hC_dir : 0 < C_dir)
    (hDir_bd : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod m)‖ ≤
        C_dir * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m : ℝ) * x))
    {R₀ B D₀ m₀ a : ℕ} [NeZero B] [NeZero D₀]
    (hR₀ : 100 ≤ R₀) (hR₀_even : Even R₀) (hm₀ : 1 ≤ m₀) (hB_D₀ : B ∣ D₀) (ha : Nat.Coprime a B)
    (P_sm : Finset ℕ) (Forb : ℕ → Finset ℕ)
    (hP_sm : ∀ ℓ ∈ P_sm, ℓ.Prime ∧ ℓ ∉ B.primeFactors ∧ (ℓ : ℝ) ≤ (R₀ : ℝ) / 2 ∧
      (Forb ℓ).card ≤ 2 ∧ ∀ r ∈ Forb ℓ, 0 < r ∧ r < ℓ)
    (hB_le : (B : ℝ) ≤ (R₀ : ℝ) / 2)
    (hPR_pos : 0 < (((Finset.range (R₀ + 1)).filter Nat.Prime).filter
      (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))).card)
    {E_single : ℝ} (hE_nn : 0 ≤ E_single)
    (hE_bd : ∀ A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀),
      let Q := Nat.lcm D₀ (B * ∏ ℓ ∈ A, ℓ)
      (2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
        2 * Real.log (Q : ℝ)) /
        ((((Finset.range (R₀ + 1)).filter Nat.Prime).filter
          (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))).card : ℝ) ≤ E_single)
    (χ : DirichletCharacter ℂ D₀) :
    let P_R := ((Finset.range (R₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))
    let M_mod := Nat.lcm D₀ (∏ ℓ ∈ P_sm, ℓ)
    haveI : NeZero M_mod := ⟨(Nat.lcm_pos (NeZero.pos D₀)
      (Finset.prod_pos fun ℓ hℓ => (hP_sm ℓ hℓ).1.pos)).ne'⟩
    let μ_pr : ℂ := ((P_R.card : ℝ) : ℂ)⁻¹ *
      ∑ p ∈ P_R, if goodEntry B P_sm Forb a p then χ (p : ZMod D₀) else 0
    let μ_mod : ℂ := ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
      ∑ u : (ZMod M_mod)ˣ, if goodEntry B P_sm Forb a (u : ZMod M_mod).val
        then χ ((u : ZMod M_mod).val : ZMod D₀) else 0
    let W_sum : ℝ := ∑ ℓ ∈ P_sm, ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)
    ‖μ_pr - μ_mod‖ ≤
      2 * (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ +
      2 * ((m₀ + 1 : ℝ) * (2 * (P_sm.card : ℝ) + 1) ^ m₀) * E_single := by
  intro P_R M_mod μ_pr μ_mod W_sum
  haveI : NeZero M_mod := ⟨(Nat.lcm_pos (NeZero.pos D₀)
    (Finset.prod_pos fun ℓ hℓ => (hP_sm ℓ hℓ).1.pos)).ne'⟩
  have hB_pos : 0 < B := NeZero.pos B
  have hD₀_pos : 0 < D₀ := NeZero.pos D₀
  have hM_pos : 0 < M_mod := NeZero.pos M_mod
  have hD₀_M : D₀ ∣ M_mod := Nat.dvd_lcm_left _ _
  have hB_M : B ∣ M_mod := hB_D₀.trans hD₀_M
  have hPR_R : (0 : ℝ) < (P_R.card : ℝ) := Nat.cast_pos.mpr hPR_pos
  have hφM_R : (0 : ℝ) < (Fintype.card (ZMod M_mod)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Helper: CRT combination for any A ⊆ P_sm and f ∈ Fintype.piFinset (fun ℓ : A => Forb ℓ.1)
  have hA_setup : ∀ A ∈ P_sm.powerset,
      let q_A := B * ∏ ℓ ∈ A, ℓ
      0 < q_A ∧ q_A ∣ M_mod ∧ Nat.Coprime B (∏ ℓ ∈ A, ℓ) ∧
      (∀ p ∈ P_R, Nat.Coprime p q_A) ∧
      (q_A.totient : ℝ) = (B.totient : ℝ) * ∏ ℓ ∈ A, ((ℓ : ℝ) - 1) ∧
      ∀ f ∈ Fintype.piFinset (fun ℓ : A => Forb ℓ.1),
        ∃ c : ℕ, Nat.Coprime c q_A ∧
          ∀ n : ℕ, (n ≡ c [MOD q_A]) ↔ (n ≡ a [MOD B] ∧ ∀ ℓ : A, n % ℓ.1 = f ℓ) := by
    intro A hA
    have hA_sub : A ⊆ P_sm := Finset.mem_powerset.mp hA
    set P_A := ∏ ℓ ∈ A, ℓ
    have hPA_pos : 0 < P_A := Finset.prod_pos fun ℓ hℓ => (hP_sm ℓ (hA_sub hℓ)).1.pos
    have hqA_pos : 0 < B * P_A := Nat.mul_pos hB_pos hPA_pos
    have hcop_BPA : Nat.Coprime B P_A :=
      Nat.coprime_prod_right_iff.mpr fun ℓ hℓ =>
        ((hP_sm ℓ (hA_sub hℓ)).1.coprime_iff_not_dvd.mpr fun hd =>
          (hP_sm ℓ (hA_sub hℓ)).2.1 (Nat.mem_primeFactors.mpr ⟨(hP_sm ℓ (hA_sub hℓ)).1, hd, hB_pos.ne'⟩)).symm
    have hPA_M : P_A ∣ M_mod := (Finset.prod_dvd_prod_of_subset _ _ id hA_sub).trans (Nat.dvd_lcm_right D₀ _)
    have hqA_M : B * P_A ∣ M_mod := hcop_BPA.mul_dvd_of_dvd_of_dvd hB_M hPA_M
    have hPR_cop_qA : ∀ p ∈ P_R, Nat.Coprime p (B * P_A) := by
      intro p hp
      have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp_gt : (R₀ : ℝ) / 2 < (p : ℝ) := (Finset.mem_filter.mp hp).2
      refine Nat.Coprime.mul_right (hpr.coprime_iff_not_dvd.mpr fun hd => ?_)
        (Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => (Nat.coprime_primes hpr (hP_sm ℓ (hA_sub hℓ)).1).mpr fun hEq => ?_)
      · have hle : (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.le_of_dvd hB_pos hd
        linarith only [hle, hB_le, hp_gt]
      · rw [hEq] at hp_gt; linarith only [hp_gt, (hP_sm ℓ (hA_sub hℓ)).2.2.1]
    have htot_PA : P_A.totient = ∏ ℓ ∈ A, (ℓ - 1) := by
      clear hqA_M hcop_BPA hPR_cop_qA hPA_M hqA_pos
      induction A using Finset.induction_on with
      | empty => simp [P_A]
      | @insert ℓ t hℓt ih =>
        have hℓ_sub : ℓ ∈ P_sm := hA_sub (Finset.mem_insert_self ℓ t)
        have ht_sub : t ⊆ P_sm := fun x hx => hA_sub (Finset.mem_insert_of_mem hx)
        have hcop_ℓt : Nat.Coprime ℓ (∏ x ∈ t, x) :=
          Nat.coprime_prod_right_iff.mpr fun x hx =>
            (Nat.coprime_primes (hP_sm ℓ hℓ_sub).1 (hP_sm x (ht_sub hx)).1).mpr fun hEq => hℓt (hEq ▸ hx)
        dsimp only [P_A]
        rw [Finset.prod_insert hℓt, Nat.totient_mul hcop_ℓt, Nat.totient_prime (hP_sm ℓ hℓ_sub).1,
          ih (Finset.mem_powerset.mpr ht_sub) ht_sub (Finset.prod_pos fun x hx => (hP_sm x (ht_sub hx)).1.pos),
          Finset.prod_insert hℓt]
    have htot_qA : ((B * P_A).totient : ℝ) = (B.totient : ℝ) * ∏ ℓ ∈ A, ((ℓ : ℝ) - 1) := by
      rw [Nat.totient_mul hcop_BPA, htot_PA, Nat.cast_mul, Nat.cast_prod]
      congr 1
      exact Finset.prod_congr rfl fun ℓ hℓ => by
        rw [Nat.cast_sub (hP_sm ℓ (hA_sub hℓ)).1.one_lt.le, Nat.cast_one]
    refine ⟨hqA_pos, hqA_M, hcop_BPA, hPR_cop_qA, htot_qA, fun f hf => ?_⟩
    -- Build CRT residue c mod B * P_A
    have hprod_crt : ∃ cA : ℕ, Nat.Coprime cA P_A ∧ ∀ ℓ : A, cA ≡ f ℓ [MOD ℓ.1] := by
      have hsub_pr : ∀ ℓ ∈ A, ℓ.Prime := fun ℓ hℓ => (hP_sm ℓ (hA_sub hℓ)).1
      let f' : ℕ → ℕ := fun ℓ => if h : ℓ ∈ A then f ⟨ℓ, h⟩ else 1
      obtain ⟨cA, _, hcA⟩ := crt_exists_unique hsub_pr (fun _ => 1) f'
      have hcA_mod : ∀ ℓ : A, cA ≡ f ℓ [MOD ℓ.1] := fun ℓ => by
        have h1 := hcA ℓ.1 ℓ.2
        simpa [f', ℓ.2, pow_one] using h1
      have hcA_cop : Nat.Coprime cA P_A :=
        Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => by
          have hf_mem : f ⟨ℓ, hℓ⟩ ∈ Forb ℓ := Fintype.mem_piFinset.mp hf ⟨ℓ, hℓ⟩
          have hf_bds := (hP_sm ℓ (hA_sub hℓ)).2.2.2.2 _ hf_mem
          have hpr := (hP_sm ℓ (hA_sub hℓ)).1
          have hf_cop : Nat.Coprime (f ⟨ℓ, hℓ⟩) ℓ :=
            (hpr.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hf_bds.1 hd; omega).symm
          exact Nat.coprime_iff_gcd_eq_one.mpr ((hcA_mod ⟨ℓ, hℓ⟩).gcd_eq.trans hf_cop.gcd_eq_one)
      exact ⟨cA, hcA_cop, hcA_mod⟩
    obtain ⟨cA, hcA_cop, hcA_mod⟩ := hprod_crt
    let c := (Nat.chineseRemainder hcop_BPA a cA).val
    have hc_B : c ≡ a [MOD B] := (Nat.chineseRemainder hcop_BPA a cA).property.1
    have hc_PA : c ≡ cA [MOD P_A] := (Nat.chineseRemainder hcop_BPA a cA).property.2
    have hc_cop : Nat.Coprime c (B * P_A) :=
      Nat.Coprime.mul_right
        (Nat.coprime_iff_gcd_eq_one.mpr (hc_B.gcd_eq.trans ha.gcd_eq_one))
        (Nat.coprime_iff_gcd_eq_one.mpr (hc_PA.gcd_eq.trans hcA_cop.gcd_eq_one))
    refine ⟨c, hc_cop, fun n => ?_⟩
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_BPA]
    have hPA_iff : n ≡ c [MOD P_A] ↔ ∀ ℓ : A, n % ℓ.1 = f ℓ := by
      have h1 : P_A = ∏ ℓ ∈ A, ℓ ^ (1 : ℕ) := by simp [P_A]
      rw [h1, modEq_prod_prime_pow_iff (fun ℓ hℓ => (hP_sm ℓ (hA_sub hℓ)).1)]
      constructor
      · intro hn ℓ
        have hf_lt := ((hP_sm ℓ.1 (hA_sub ℓ.2)).2.2.2.2 _ (Fintype.mem_piFinset.mp hf ℓ)).2
        have hm := ((hn ℓ.1 ℓ.2).of_dvd (by simp)).trans
          ((hc_PA.of_dvd (Finset.dvd_prod_of_mem id ℓ.2)).trans (hcA_mod ℓ))
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hf_lt] using hm
      · intro hn ℓ hℓ
        rw [pow_one]
        have hf_lt := ((hP_sm ℓ (hA_sub hℓ)).2.2.2.2 _ (Fintype.mem_piFinset.mp hf ⟨ℓ, hℓ⟩)).2
        have hnf : n ≡ f ⟨ℓ, hℓ⟩ [MOD ℓ] := by rw [Nat.ModEq, hn ⟨ℓ, hℓ⟩, Nat.mod_eq_of_lt hf_lt]
        exact hnf.trans ((hc_PA.of_dvd (Finset.dvd_prod_of_mem id hℓ)).trans (hcA_mod ⟨ℓ, hℓ⟩)).symm
    rw [hPA_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans hc_B, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans hc_B.symm, h2⟩⟩
  -- For any A ⊆ P_sm, define prime/model means of (n ≡ a [MOD B] ∧ A ⊆ badSet n) weighted by χ
  let badSet (n : ℕ) : Finset ℕ := P_sm.filter (fun ℓ => n % ℓ ∈ Forb ℓ)
  let termPr (ψ : DirichletCharacter ℂ D₀) (A : Finset ℕ) : ℂ :=
    ((P_R.card : ℝ) : ℂ)⁻¹ *
      ∑ p ∈ P_R, if p ≡ a [MOD B] ∧ A ⊆ badSet p then ψ (p : ZMod D₀) else 0
  let termMod (ψ : DirichletCharacter ℂ D₀) (A : Finset ℕ) : ℂ :=
    ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
      ∑ u : (ZMod M_mod)ˣ, if (u : ZMod M_mod).val ≡ a [MOD B] ∧ A ⊆ badSet (u : ZMod M_mod).val
        then ψ ((u : ZMod M_mod).val : ZMod D₀) else 0
  -- Compare termPr vs termMod for any ψ and A with |A| ≤ m₀
  have hterm_diff : ∀ (ψ : DirichletCharacter ℂ D₀) (A : Finset ℕ),
      A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀) →
      ‖termPr ψ A - termMod ψ A‖ ≤ (∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single := by
    intro ψ A hA_mem
    have hA_pow : A ∈ P_sm.powerset := (Finset.mem_filter.mp hA_mem).1
    obtain ⟨hqA_pos, hqA_M, _, hPR_cop_qA, _, hcrt⟩ := hA_setup A hA_pow
    haveI : NeZero (B * ∏ ℓ ∈ A, ℓ) := ⟨hqA_pos.ne'⟩
    let F_A := Fintype.piFinset (fun ℓ : A => Forb ℓ.1)
    have hF_card : (F_A.card : ℝ) = ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ) := by
      dsimp only [F_A]
      rw [Fintype.card_piFinset, Nat.cast_prod]
      exact Finset.prod_coe_sort A (fun ℓ => ((Forb ℓ).card : ℝ))
    -- Disjoint decomposition: (n ≡ a [MOD B] ∧ A ⊆ badSet n) ↔ ∃! f ∈ F_A, n ≡ c_f [MOD q_A]
    have hsplit_ind : ∀ n : ℕ,
        (if n ≡ a [MOD B] ∧ A ⊆ badSet n then ψ (n : ZMod D₀) else 0) =
        ∑ f ∈ F_A.attach, if n ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ] then ψ (n : ZMod D₀) else 0 := by
      intro n
      by_cases hn : n ≡ a [MOD B] ∧ A ⊆ badSet n
      · rw [if_pos hn]
        let f₀ : (ℓ : A) → ℕ := fun ℓ => n % ℓ.1
        have hf₀_mem : f₀ ∈ F_A := Fintype.mem_piFinset.mpr fun ℓ => (Finset.mem_filter.mp (hn.2 ℓ.2)).2
        symm
        rw [Finset.sum_eq_single ⟨f₀, hf₀_mem⟩]
        · rw [if_pos (((hcrt f₀ hf₀_mem).choose_spec.2 n).mpr ⟨hn.1, fun _ => rfl⟩)]
        · intro f _ hne
          refine if_neg fun hmod => hne (Subtype.ext (funext fun ℓ => ?_))
          exact (((hcrt f.1 f.2).choose_spec.2 n).mp hmod).2 ℓ |>.symm
        · intro h; exact absurd (Finset.mem_attach _ _) h
      · rw [if_neg hn]; symm
        refine Finset.sum_eq_zero fun f _ => if_neg fun hmod => hn ?_
        obtain ⟨h1, h2⟩ := ((hcrt f.1 f.2).choose_spec.2 n).mp hmod
        refine ⟨h1, fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hA_pow hℓ, ?_⟩⟩
        rw [h2 ⟨ℓ, hℓ⟩]
        exact Fintype.mem_piFinset.mp f.2 ⟨ℓ, hℓ⟩
    have hrew : termPr ψ A - termMod ψ A =
        ∑ f ∈ F_A.attach,
          (((P_R.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_R, if p ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ]
              then ψ (p : ZMod D₀) else 0) -
           ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
            (∑ u : (ZMod M_mod)ˣ, if (u : ZMod M_mod).val ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ]
              then ψ ((u : ZMod M_mod).val : ZMod D₀) else 0)) := by
      dsimp only [termPr, termMod]
      simp_rw [hsplit_ind, Finset.sum_comm (s := P_R), Finset.sum_comm (s := Finset.univ),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hrew]
    calc ‖∑ f ∈ F_A.attach, _‖
        ≤ ∑ f ∈ F_A.attach, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _f ∈ F_A.attach, E_single := Finset.sum_le_sum fun f _ =>
          (char_class_prime_vs_model_diff hC_dir hDir_bd hR₀ hR₀_even hD₀_M hqA_M
            (hcrt f.1 f.2).choose_spec.1 hPR_pos hPR_cop_qA ψ).trans (hE_bd A hA_mem)
      _ = (F_A.card : ℝ) * E_single := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = (∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single := by rw [hF_card]
  -- Exact evaluation of unweighted model termMod 1 A for A ∈ P_sm.powerset
  have htermMod_one : ∀ A ∈ P_sm.powerset,
      (termMod 1 A).re = (B.totient : ℝ)⁻¹ * ∏ ℓ ∈ A, (((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) ∧
      termMod 1 A = (((termMod 1 A).re : ℝ) : ℂ) := by
    intro A hA_pow
    obtain ⟨hqA_pos, hqA_M, _, _, htot_qA, hcrt⟩ := hA_setup A hA_pow
    haveI : NeZero (B * ∏ ℓ ∈ A, ℓ) := ⟨hqA_pos.ne'⟩
    let F_A := Fintype.piFinset (fun ℓ : A => Forb ℓ.1)
    have hF_card : (F_A.card : ℝ) = ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ) := by
      dsimp only [F_A]; rw [Fintype.card_piFinset, Nat.cast_prod]
      exact Finset.prod_coe_sort A (fun ℓ => ((Forb ℓ).card : ℝ))
    have hval : termMod 1 A =
        (((B.totient : ℝ)⁻¹ * ∏ ℓ ∈ A, (((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) : ℝ) : ℂ) := by
      have h1 : ∀ u : (ZMod M_mod)ˣ,
          (if (u : ZMod M_mod).val ≡ a [MOD B] ∧ A ⊆ badSet (u : ZMod M_mod).val
            then (1 : DirichletCharacter ℂ D₀) ((u : ZMod M_mod).val : ZMod D₀) else 0) =
          ∑ f ∈ F_A.attach, if (u : ZMod M_mod).val ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ]
            then (1 : ℂ) else 0 := by
        intro u
        have hu_D₀ : IsUnit ((u : ZMod M_mod).val : ZMod D₀) :=
          (ZMod.isUnit_iff_coprime (u : ZMod M_mod).val D₀).mpr
            (((ZMod.isUnit_iff_coprime (u : ZMod M_mod).val M_mod).mp
              ((ZMod.natCast_zmod_val (u : ZMod M_mod)).symm ▸ u.isUnit)).coprime_dvd_right hD₀_M)
        rw [MulChar.one_apply hu_D₀]
        by_cases hn : (u : ZMod M_mod).val ≡ a [MOD B] ∧ A ⊆ badSet (u : ZMod M_mod).val
        · rw [if_pos hn]
          let f₀ : (ℓ : A) → ℕ := fun ℓ => (u : ZMod M_mod).val % ℓ.1
          have hf₀ : f₀ ∈ F_A := Fintype.mem_piFinset.mpr fun ℓ => (Finset.mem_filter.mp (hn.2 ℓ.2)).2
          symm; rw [Finset.sum_eq_single ⟨f₀, hf₀⟩]
          · rw [if_pos (((hcrt f₀ hf₀).choose_spec.2 _).mpr ⟨hn.1, fun _ => rfl⟩)]
          · intro f _ hne; refine if_neg fun hmod => hne (Subtype.ext (funext fun ℓ => ?_))
            exact (((hcrt f.1 f.2).choose_spec.2 _).mp hmod).2 ℓ |>.symm
          · intro h; exact absurd (Finset.mem_attach _ _) h
        · rw [if_neg hn]; symm; refine Finset.sum_eq_zero fun f _ => if_neg fun hmod => hn ?_
          obtain ⟨h1', h2'⟩ := ((hcrt f.1 f.2).choose_spec.2 _).mp hmod
          refine ⟨h1', fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hA_pow hℓ, ?_⟩⟩
          rw [h2' ⟨ℓ, hℓ⟩]; exact Fintype.mem_piFinset.mp f.2 ⟨ℓ, hℓ⟩
      have hsingle : ∀ f : F_A,
          ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
            (∑ u : (ZMod M_mod)ˣ, if (u : ZMod M_mod).val ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ]
              then (1 : ℂ) else 0) =
          ((((B * ∏ ℓ ∈ A, ℓ).totient : ℝ)⁻¹ : ℝ) : ℂ) := by
        intro f
        let u_c : (ZMod (B * ∏ ℓ ∈ A, ℓ))ˣ := ZMod.unitOfCoprime (hcrt f.1 f.2).choose (hcrt f.1 f.2).choose_spec.1
        have hfib := surj_unitsMap_fiber_card hqA_M ({u_c} : Finset _)
        have hfilt : (Finset.univ.filter (fun u : (ZMod M_mod)ˣ => (u : ZMod M_mod).val ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ])) =
            Finset.univ.filter (fun u : (ZMod M_mod)ˣ => ZMod.unitsMap hqA_M u ∈ ({u_c} : Finset _)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hmod; apply Units.ext
            change ZMod.castHom hqA_M (ZMod (B * ∏ ℓ ∈ A, ℓ)) (u : ZMod M_mod) = (u_c : ZMod _)
            rw [← ZMod.natCast_zmod_val (u : ZMod M_mod), map_natCast, ZMod.coe_unitOfCoprime]
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
          · intro hEq
            have h1 : ((u : ZMod M_mod).val : ZMod (B * ∏ ℓ ∈ A, ℓ)) = ((hcrt f.1 f.2).choose : ZMod _) := by
              have hvalEq : ZMod.castHom hqA_M (ZMod (B * ∏ ℓ ∈ A, ℓ)) (u : ZMod M_mod) = (u_c : ZMod _) :=
                congrArg Units.val hEq
              rwa [← ZMod.natCast_zmod_val (u : ZMod M_mod), map_natCast, ZMod.coe_unitOfCoprime] at hvalEq
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        rw [Finset.card_singleton, one_mul, ZMod.card_units_eq_totient, ← hfilt] at hfib
        have hfibR : ((Finset.univ.filter (fun u : (ZMod M_mod)ˣ =>
            (u : ZMod M_mod).val ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ])).card : ℝ) *
            ((B * ∏ ℓ ∈ A, ℓ).totient : ℝ) = (Fintype.card (ZMod M_mod)ˣ : ℝ) := by exact_mod_cast hfib
        have htot_pos : (0 : ℝ) < ((B * ∏ ℓ ∈ A, ℓ).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqA_pos)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hR : (Fintype.card (ZMod M_mod)ˣ : ℝ)⁻¹ *
            ((Finset.univ.filter (fun u : (ZMod M_mod)ˣ =>
              (u : ZMod M_mod).val ≡ (hcrt f.1 f.2).choose [MOD B * ∏ ℓ ∈ A, ℓ])).card : ℝ) =
            ((B * ∏ ℓ ∈ A, ℓ).totient : ℝ)⁻¹ := by
          field_simp [hφM_R.ne', htot_pos.ne']; linarith only [hfibR]
        exact_mod_cast hR
      dsimp only [termMod]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl fun f _ => hsingle f,
        Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      rw [hF_card, htot_qA, mul_inv, Finset.prod_div_distrib]
      ring
    rw [hval, Complex.ofReal_re]
    exact ⟨rfl, rfl⟩
  -- Bound the order-m₀ model tail via multinomial_subset_sum_le + div_factorial_le_exp_div_pow
  have htail_mod : (∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), (termMod 1 A).re) ≤
      (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ := by
    have hfilt_eq : P_sm.powerset.filter (fun A => A.card = m₀) = P_sm.powersetCard m₀ := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hfilt_eq]
    have hsum_eq : ∑ A ∈ P_sm.powersetCard m₀, (termMod 1 A).re =
        (B.totient : ℝ)⁻¹ * ∑ A ∈ P_sm.powersetCard m₀, ∏ ℓ ∈ A, (((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA =>
        (htermMod_one A (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1)).1
    rw [hsum_eq]
    have hB_inv_le1 : (B.totient : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hB_pos)
    have hmult := multinomial_subset_sum_le P_sm (fun ℓ => ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))
      (fun ℓ hℓ => div_nonneg (Nat.cast_nonneg _) (by
        have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hP_sm ℓ hℓ).1.two_le
        linarith)) m₀
    have hfact_pos : (0 : ℝ) < (m₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m₀)
    have hsum_le : ∑ A ∈ P_sm.powersetCard m₀, ∏ ℓ ∈ A, (((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) ≤
        W_sum ^ m₀ / (m₀.factorial : ℝ) := by
      rw [le_div_iff₀ hfact_pos, mul_comm]; exact hmult
    have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun ℓ hℓ => div_nonneg (Nat.cast_nonneg _) (by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hP_sm ℓ hℓ).1.two_le
      linarith)
    calc (B.totient : ℝ)⁻¹ * ∑ A ∈ P_sm.powersetCard m₀, ∏ ℓ ∈ A, (((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))
        ≤ 1 * (W_sum ^ m₀ / (m₀.factorial : ℝ)) :=
          mul_le_mul hB_inv_le1 hsum_le (Finset.sum_nonneg fun A hA => Finset.prod_nonneg fun ℓ hℓ =>
            div_nonneg (Nat.cast_nonneg _) (by
              have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hP_sm ℓ ((Finset.mem_powersetCard.mp hA).1 hℓ)).1.two_le
              linarith)) zero_le_one
      _ = W_sum ^ m₀ / (m₀.factorial : ℝ) := one_mul _
      _ ≤ (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ := div_factorial_le_exp_div_pow hW_nn hm₀
  -- Bound ∑_{|A| ≤ m₀} ∏ |Forb ℓ| ≤ (m₀ + 1) * (2 |P_sm| + 1)^m₀
  have hcount_le : (∑ A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀),
      ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) ≤ (m₀ + 1 : ℝ) * (2 * (P_sm.card : ℝ) + 1) ^ m₀ := by
    have hsplit : ∑ A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ) =
        ∑ k ∈ Finset.range (m₀ + 1), ∑ A ∈ P_sm.powersetCard k, ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m₀ + 1))
        (fun A hA => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hA).2))]
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.mem_range] at hk ⊢
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    rw [hsplit]
    have hk_bd : ∀ k ∈ Finset.range (m₀ + 1),
        (∑ A ∈ P_sm.powersetCard k, ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) ≤ (2 * (P_sm.card : ℝ) + 1) ^ m₀ := by
      intro k hk
      have hkm : k ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : ∀ A ∈ P_sm.powersetCard k, ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ) ≤ (2 : ℝ) ^ k := fun A hA => by
        calc ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)
            ≤ ∏ _ℓ ∈ A, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun ℓ hℓ => by exact_mod_cast (hP_sm ℓ ((Finset.mem_powersetCard.mp hA).1 hℓ)).2.2.2.1)
          _ = (2 : ℝ) ^ k := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hA).2]
      have hch_le : (P_sm.card.choose k : ℝ) ≤ (P_sm.card : ℝ) ^ k := by
        have hnat : P_sm.card.choose k ≤ P_sm.card ^ k := by
          by_cases hle : k ≤ P_sm.card
          · calc P_sm.card.choose k ≤ P_sm.card.choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
              _ = P_sm.card.descFactorial k := by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
              _ ≤ P_sm.card ^ k := Nat.descFactorial_le_pow _ _
          · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]; exact Nat.zero_le _
        exact_mod_cast hnat
      calc ∑ A ∈ P_sm.powersetCard k, ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)
          ≤ ∑ _A ∈ P_sm.powersetCard k, (2 : ℝ) ^ k := Finset.sum_le_sum h1
        _ = (P_sm.card.choose k : ℝ) * (2 : ℝ) ^ k := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ (P_sm.card : ℝ) ^ k * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = (2 * (P_sm.card : ℝ)) ^ k := by rw [mul_pow]; ring
        _ ≤ (2 * (P_sm.card : ℝ) + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (2 * (P_sm.card : ℝ) + 1) ^ m₀ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) P_sm.card]) hkm
    calc ∑ k ∈ Finset.range (m₀ + 1), ∑ A ∈ P_sm.powersetCard k, ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)
        ≤ ∑ _k ∈ Finset.range (m₀ + 1), (2 * (P_sm.card : ℝ) + 1) ^ m₀ := Finset.sum_le_sum hk_bd
      _ = (m₀ + 1 : ℝ) * (2 * (P_sm.card : ℝ) + 1) ^ m₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  -- Pointwise Bonferroni error at any n : ℕ (vanishes when ¬ Coprime n D₀ since χ(n) = 0!)
  have hbonf_pt : ∀ n : ℕ,
      ‖(if goodEntry B P_sm Forb a n then χ (n : ZMod D₀) else 0) -
        ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀),
          (-1 : ℂ) ^ A.card * (if n ≡ a [MOD B] ∧ A ⊆ badSet n then χ (n : ZMod D₀) else 0)‖ ≤
      ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀),
        (if n ≡ a [MOD B] ∧ A ⊆ badSet n then (1 : DirichletCharacter ℂ D₀) (n : ZMod D₀) else 0).re := by
    intro n
    by_cases hcopD : Nat.Coprime n D₀
    · have huD : IsUnit (n : ZMod D₀) := (ZMod.isUnit_iff_coprime n D₀).mpr hcopD
      have h1re : ((1 : DirichletCharacter ℂ D₀) (n : ZMod D₀)).re = 1 := by
        rw [MulChar.one_apply huD, Complex.one_re]
      by_cases hB : n ≡ a [MOD B]
      · have hgood_iff : goodEntry B P_sm Forb a n ↔ badSet n = ∅ := by
          simp only [goodEntry, hB, true_and, badSet, Finset.filter_eq_empty_iff]
        have hfactor :
            (if goodEntry B P_sm Forb a n then χ (n : ZMod D₀) else 0) -
              ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀),
                (-1 : ℂ) ^ A.card * (if n ≡ a [MOD B] ∧ A ⊆ badSet n then χ (n : ZMod D₀) else 0) =
            ((((if badSet n = ∅ then (1 : ℝ) else 0) -
                ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀),
                  if A ⊆ badSet n then (-1 : ℝ) ^ A.card else 0) : ℝ) : ℂ) * χ (n : ZMod D₀) := by
          rw [hgood_iff]
          push_cast
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · split_ifs <;> simp
          · refine Finset.sum_congr rfl fun A _ => ?_
            simp only [hB, true_and]
            split_ifs <;> simp
        rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          dirichlet_norm_eq_one_of_isUnit χ huD, mul_one]
        have h1 := bonferroni_alternating_error P_sm (badSet n) (Finset.filter_subset _ _) m₀
        exact h1.trans_eq (Finset.sum_congr rfl fun A _ => by
          by_cases hA : A ⊆ badSet n
          · rw [if_pos hA, if_pos ⟨hB, hA⟩, h1re]
          · rw [if_neg hA, if_neg (fun h => hA h.2), Complex.zero_re])
      · have hng : ¬ goodEntry B P_sm Forb a n := fun h => hB h.1
        simp only [hng, hB, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero,
          norm_zero, Complex.zero_re, le_refl]
    · have hnu : ¬ IsUnit (n : ZMod D₀) := mt (ZMod.isUnit_iff_coprime n D₀).mp hcopD
      have hχ0 : χ (n : ZMod D₀) = 0 := MulChar.map_nonunit χ hnu
      have h10 : (1 : DirichletCharacter ℂ D₀) (n : ZMod D₀) = 0 := MulChar.map_nonunit 1 hnu
      simp only [hχ0, h10, ite_self, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero,
        Complex.zero_re, le_refl]
  -- Assemble the 3-way triangle inequality: μ_pr - μ_mod = (μ_pr - trPr) + (trPr - trMod) + (trMod - μ_mod)!
  let trPr : ℂ := ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), (-1 : ℂ) ^ A.card * termPr χ A
  let trMod : ℂ := ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), (-1 : ℂ) ^ A.card * termMod χ A
  let bonfDiff (n : ℕ) : ℂ :=
    (if goodEntry B P_sm Forb a n then χ (n : ZMod D₀) else 0) -
      ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀),
        (-1 : ℂ) ^ A.card * (if n ≡ a [MOD B] ∧ A ⊆ badSet n then χ (n : ZMod D₀) else 0)
  have hdiff_pr : ‖μ_pr - trPr‖ ≤
      (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ +
      (∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single := by
    have hrew : μ_pr - trPr = ((P_R.card : ℝ) : ℂ)⁻¹ * ∑ p ∈ P_R, bonfDiff p := by
      dsimp only [μ_pr, trPr, termPr, bonfDiff]
      rw [Finset.sum_sub_distrib, mul_sub]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hPR_R.le]
    have h1 : (P_R.card : ℝ)⁻¹ * ‖∑ p ∈ P_R, bonfDiff p‖ ≤
        ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), (termPr 1 A).re := by
      calc (P_R.card : ℝ)⁻¹ * ‖∑ p ∈ P_R, bonfDiff p‖
          ≤ (P_R.card : ℝ)⁻¹ * ∑ p ∈ P_R, ‖bonfDiff p‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (P_R.card : ℝ)⁻¹ * ∑ p ∈ P_R, ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀),
              (if p ≡ a [MOD B] ∧ A ⊆ badSet p then (1 : DirichletCharacter ℂ D₀) (p : ZMod D₀) else 0).re :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hbonf_pt p) (by positivity)
        _ = ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), (termPr 1 A).re := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            dsimp only [termPr]
            rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    have h2 : ∀ A ∈ P_sm.powerset.filter (fun A => A.card = m₀),
        (termPr 1 A).re ≤ (termMod 1 A).re + (∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single := by
      intro A hA
      have hA_le : A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.le⟩
      have hre_diff : (termPr 1 A).re - (termMod 1 A).re ≤ ‖termPr 1 A - termMod 1 A‖ := by
        rw [← Complex.sub_re]; exact Complex.re_le_norm _
      linarith only [hre_diff, hterm_diff 1 A hA_le]
    calc (P_R.card : ℝ)⁻¹ * ‖∑ p ∈ P_R, _‖
        ≤ ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), (termPr 1 A).re := h1
      _ ≤ ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀),
            ((termMod 1 A).re + (∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single) := Finset.sum_le_sum h2
      _ = (∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), (termMod 1 A).re) +
            (∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add htail_mod le_rfl
  have hdiff_mod : ‖trMod - μ_mod‖ ≤ (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ := by
    rw [norm_sub_rev]
    have hrew : μ_mod - trMod = ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
        ∑ u : (ZMod M_mod)ˣ, ((if goodEntry B P_sm Forb a (u : ZMod M_mod).val
            then χ ((u : ZMod M_mod).val : ZMod D₀) else 0) -
          ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀),
            (-1 : ℂ) ^ A.card * (if (u : ZMod M_mod).val ≡ a [MOD B] ∧ A ⊆ badSet (u : ZMod M_mod).val
              then χ ((u : ZMod M_mod).val : ZMod D₀) else 0)) := by
      dsimp only [μ_mod, trMod, termMod]
      rw [Finset.sum_sub_distrib, mul_sub]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφM_R.le]
    calc (Fintype.card (ZMod M_mod)ˣ : ℝ)⁻¹ * ‖∑ u : (ZMod M_mod)ˣ, _‖
        ≤ (Fintype.card (ZMod M_mod)ˣ : ℝ)⁻¹ * ∑ u : (ZMod M_mod)ˣ, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Fintype.card (ZMod M_mod)ˣ : ℝ)⁻¹ * ∑ u : (ZMod M_mod)ˣ,
            ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀),
              (if (u : ZMod M_mod).val ≡ a [MOD B] ∧ A ⊆ badSet (u : ZMod M_mod).val
                then (1 : DirichletCharacter ℂ D₀) ((u : ZMod M_mod).val : ZMod D₀) else 0).re :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hbonf_pt (u : ZMod M_mod).val) (by positivity)
      _ = ∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), (termMod 1 A).re := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          dsimp only [termMod]
          rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
      _ ≤ _ := htail_mod
  have hdiff_tr : ‖trPr - trMod‖ ≤
      (∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single := by
    dsimp only [trPr, trMod]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀),
            ((-1 : ℂ) ^ A.card * termPr χ A - (-1 : ℂ) ^ A.card * termMod χ A)‖
        ≤ ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), ‖termPr χ A - termMod χ A‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
          rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      _ ≤ ∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), (∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) * E_single :=
          Finset.sum_le_sum fun A hA =>
            hterm_diff χ A (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.le⟩)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsum_split :
      (∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) +
      (∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) =
      ∑ A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ) := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
    · rw [Finset.disjoint_left]
      intro A h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  have htri : ‖μ_pr - μ_mod‖ ≤ ‖μ_pr - trPr‖ + ‖trPr - trMod‖ + ‖trMod - μ_mod‖ := by
    have hEq : μ_pr - μ_mod = (μ_pr - trPr) + (trPr - trMod) + (trMod - μ_mod) := by ring
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hE_tot :
      ((∑ A ∈ P_sm.powerset.filter (fun A => A.card = m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ)) +
       (∑ A ∈ P_sm.powerset.filter (fun A => A.card < m₀), ∏ ℓ ∈ A, ((Forb ℓ).card : ℝ))) * E_single ≤
      2 * ((m₀ + 1 : ℝ) * (2 * (P_sm.card : ℝ) + 1) ^ m₀) * E_single := by
    rw [hsum_split]
    have h1 := mul_le_mul_of_nonneg_right hcount_le hE_nn
    have h2 : 0 ≤ (m₀ + 1 : ℝ) * (2 * (P_sm.card : ℝ) + 1) ^ m₀ * E_single := by positivity
    linarith only [h1, h2]
  linarith only [htri, hdiff_pr, hdiff_tr, hdiff_mod, hE_tot]

/-- Upper bound on opposite-sign prime pairs `(r₁, r₂) ∈ P_R × P_R` sharing a prime divisor
`ℓ > z₀` of `(r₁ - 1, r₂ + 1)` or `(r₁ + 1, r₂ - 1)`: at most `8 R₀^2 / z₀` pairs! -/
private lemma large_opposite_sign_pairs_le
    {R₀ : ℕ} (hR₀ : 100 ≤ R₀) {z₀ : ℝ} (hz₀ : 2 ≤ z₀) :
    let P_R := ((Finset.range (R₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))
    let Opp := (P_R ×ˢ P_R).filter (fun rr =>
      ∃ ℓ : ℕ, ℓ.Prime ∧ z₀ < (ℓ : ℝ) ∧ ((ℓ ∣ rr.1 - 1 ∧ ℓ ∣ rr.2 + 1) ∨ (ℓ ∣ rr.1 + 1 ∧ ℓ ∣ rr.2 - 1)))
    (Opp.card : ℝ) ≤ 8 * (R₀ : ℝ) ^ 2 / z₀ := by
  intro P_R Opp
  have hfl_pos : 1 ≤ ⌊z₀⌋₊ := Nat.floor_pos.mpr (by linarith only [hz₀])
  have hfl_ge : z₀ / 2 ≤ (⌊z₀⌋₊ : ℝ) := by
    have h1 : z₀ < (⌊z₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z₀
    have h2 : (1 : ℝ) ≤ (⌊z₀⌋₊ : ℝ) := by exact_mod_cast hfl_pos
    linarith only [h1, h2]
  -- Every pair in Opp has some ℓ ∈ Ioc ⌊z₀⌋₊ (R₀ + 1) dividing (r1 - 1, r2 + 1) or (r1 + 1, r2 - 1)
  let B_mp (ℓ : ℕ) : Finset (ℕ × ℕ) :=
    (P_R.filter (fun r => ℓ ∣ r - 1)) ×ˢ (P_R.filter (fun r => ℓ ∣ r + 1))
  let B_pm (ℓ : ℕ) : Finset (ℕ × ℕ) :=
    (P_R.filter (fun r => ℓ ∣ r + 1)) ×ˢ (P_R.filter (fun r => ℓ ∣ r - 1))
  have hsub : Opp ⊆ (Finset.Ioc ⌊z₀⌋₊ (R₀ + 1)).biUnion (fun ℓ => B_mp ℓ ∪ B_pm ℓ) := by
    intro ⟨r1, r2⟩ hmem
    obtain ⟨hprod, ℓ, hℓ_pr, hℓ_gt, hor⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hprod
    have hr1_le : r1 ≤ R₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).1; omega
    have hr2_le : r2 ≤ R₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).1; omega
    have hℓ_gt_fl : ⌊z₀⌋₊ < ℓ := Nat.floor_lt (by linarith) |>.mpr hℓ_gt
    have hℓ_le : ℓ ≤ R₀ + 1 := by
      rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (Nat.le_of_dvd (by omega) h2).trans (by omega)
      · exact (Nat.le_of_dvd (by omega) h1).trans (by omega)
    refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Ioc.mpr ⟨hℓ_gt_fl, hℓ_le⟩, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr1, h1⟩, Finset.mem_filter.mpr ⟨hr2, h2⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr1, h1⟩, Finset.mem_filter.mpr ⟨hr2, h2⟩⟩)
  -- For each ℓ ≥ 1, |{r ∈ P_R | ℓ ∣ r - 1}| ≤ R₀ / ℓ and |{r ∈ P_R | ℓ ∣ r + 1}| ≤ (R₀ + 1) / ℓ
  have hcnt_m : ∀ ℓ : ℕ, 1 ≤ ℓ → (P_R.filter (fun r => ℓ ∣ r - 1)).card ≤ R₀ / ℓ := by
    intro ℓ hℓ
    have hcard : (P_R.filter (fun r => ℓ ∣ r - 1)).card ≤ (Finset.Icc 1 (R₀ / ℓ)).card := by
      refine Finset.card_le_card_of_injOn (fun r => (r - 1) / ℓ) ?_ ?_
      · intro r hr
        obtain ⟨hrP, hdvd⟩ := Finset.mem_filter.mp hr
        have hr_le : r ≤ R₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrP).1).1; omega
        have hr_gt2 : 2 < r := by
          have hgt := (Finset.mem_filter.mp hrP).2
          have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
          have : (2 : ℝ) < (r : ℝ) := by linarith only [hgt, hR100]
          exact_mod_cast this
        have hpos : 0 < (r - 1) / ℓ := by
          obtain ⟨k, hk⟩ := hdvd
          have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
          rw [hk, Nat.mul_div_cancel_left k hℓ]; exact hk_pos
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega : r - 1 ≤ R₀)⟩
      · intro r1 hr1 r2 hr2 hEq
        obtain ⟨hr1P, hd1⟩ := Finset.mem_filter.mp hr1
        obtain ⟨hr2P, hd2⟩ := Finset.mem_filter.mp hr2
        have h1 : ℓ * ((r1 - 1) / ℓ) = r1 - 1 := Nat.mul_div_cancel' hd1
        have h2 : ℓ * ((r2 - 1) / ℓ) = r2 - 1 := Nat.mul_div_cancel' hd2
        have hr1_pos : 1 ≤ r1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1P).1).2.one_lt.le
        have hr2_pos : 1 ≤ r2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2P).1).2.one_lt.le
        dsimp only at hEq; rw [hEq] at h1; omega
    simpa [Nat.card_Icc] using hcard
  have hcnt_p : ∀ ℓ : ℕ, 1 ≤ ℓ → (P_R.filter (fun r => ℓ ∣ r + 1)).card ≤ (R₀ + 1) / ℓ := by
    intro ℓ hℓ
    have hcard : (P_R.filter (fun r => ℓ ∣ r + 1)).card ≤ (Finset.Icc 1 ((R₀ + 1) / ℓ)).card := by
      refine Finset.card_le_card_of_injOn (fun r => (r + 1) / ℓ) ?_ ?_
      · intro r hr
        obtain ⟨hrP, hdvd⟩ := Finset.mem_filter.mp hr
        have hr_le : r ≤ R₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrP).1).1; omega
        have hpos : 0 < (r + 1) / ℓ := by
          obtain ⟨k, hk⟩ := hdvd
          have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
          rw [hk, Nat.mul_div_cancel_left k hℓ]; exact hk_pos
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega : r + 1 ≤ R₀ + 1)⟩
      · intro r1 hr1 r2 hr2 hEq
        obtain ⟨_, hd1⟩ := Finset.mem_filter.mp hr1
        obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hr2
        have h1 : ℓ * ((r1 + 1) / ℓ) = r1 + 1 := Nat.mul_div_cancel' hd1
        have h2 : ℓ * ((r2 + 1) / ℓ) = r2 + 1 := Nat.mul_div_cancel' hd2
        dsimp only at hEq; rw [hEq] at h1; omega
    simpa [Nat.card_Icc] using hcard
  have hterm : ∀ ℓ ∈ Finset.Ioc ⌊z₀⌋₊ (R₀ + 1),
      ((B_mp ℓ ∪ B_pm ℓ).card : ℝ) ≤ 4 * (R₀ : ℝ) ^ 2 * ((1 : ℝ) / (ℓ : ℝ) ^ 2) := by
    intro ℓ hℓ
    have hℓ_pos : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
    have hℓ_R : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
    have hnat : (B_mp ℓ ∪ B_pm ℓ).card ≤ 2 * ((R₀ / ℓ) * ((R₀ + 1) / ℓ)) := by
      have hu := Finset.card_union_le (B_mp ℓ) (B_pm ℓ)
      have h1 : (B_mp ℓ).card ≤ (R₀ / ℓ) * ((R₀ + 1) / ℓ) := by
        rw [Finset.card_product]; exact Nat.mul_le_mul (hcnt_m ℓ hℓ_pos) (hcnt_p ℓ hℓ_pos)
      have h2 : (B_pm ℓ).card ≤ (R₀ / ℓ) * ((R₀ + 1) / ℓ) := by
        rw [Finset.card_product, mul_comm]; exact Nat.mul_le_mul (hcnt_m ℓ hℓ_pos) (hcnt_p ℓ hℓ_pos)
      omega
    have hR1 : (R₀ / ℓ : ℝ) ≥ 0 := by positivity
    have hd1 : ((R₀ / ℓ : ℕ) : ℝ) ≤ (R₀ : ℝ) / (ℓ : ℝ) := Nat.cast_div_le
    have hd2 : (((R₀ + 1) / ℓ : ℕ) : ℝ) ≤ ((R₀ + 1 : ℕ) : ℝ) / (ℓ : ℝ) := Nat.cast_div_le
    have hR01 : ((R₀ + 1 : ℕ) : ℝ) ≤ 2 * (R₀ : ℝ) := by
      have : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ R₀)
      push_cast; linarith
    have hcast : ((B_mp ℓ ∪ B_pm ℓ).card : ℝ) ≤ 2 * (((R₀ / ℓ : ℕ) : ℝ) * (((R₀ + 1) / ℓ : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    calc ((B_mp ℓ ∪ B_pm ℓ).card : ℝ)
        ≤ 2 * (((R₀ : ℝ) / (ℓ : ℝ)) * ((2 * (R₀ : ℝ)) / (ℓ : ℝ))) := by
          refine hcast.trans (mul_le_mul_of_nonneg_left (mul_le_mul hd1 (hd2.trans
            (div_le_div_of_nonneg_right hR01 hℓ_R.le)) (Nat.cast_nonneg _) (by positivity)) (by norm_num))
      _ = 4 * (R₀ : ℝ) ^ 2 * ((1 : ℝ) / (ℓ : ℝ) ^ 2) := by ring
  have hcard_le : (Opp.card : ℝ) ≤ ∑ ℓ ∈ Finset.Ioc ⌊z₀⌋₊ (R₀ + 1), ((B_mp ℓ ∪ B_pm ℓ).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (Opp.card : ℝ)
      ≤ ∑ ℓ ∈ Finset.Ioc ⌊z₀⌋₊ (R₀ + 1), 4 * (R₀ : ℝ) ^ 2 * ((1 : ℝ) / (ℓ : ℝ) ^ 2) :=
        hcard_le.trans (Finset.sum_le_sum hterm)
    _ = 4 * (R₀ : ℝ) ^ 2 * ∑ ℓ ∈ Finset.Ioc ⌊z₀⌋₊ (R₀ + 1), (1 : ℝ) / (ℓ : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (R₀ : ℝ) ^ 2 * (1 / (⌊z₀⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hfl_pos) (by positivity)
    _ ≤ 4 * (R₀ : ℝ) ^ 2 * (1 / (z₀ / 2)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hfl_ge) (by positivity)
    _ = 8 * (R₀ : ℝ) ^ 2 / z₀ := by ring

/-- Helper packaging the purely real-analytic tail and error comparisons for Lemma 8.1
(splitting them out of `lem_extras` keeps the elaboration context small and fast). -/
private lemma lem_extras_tail_arith
    {γ x C_dir W_sum : ℝ} {R₀ m₀ card_PR card_Psm : ℕ}
    (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hC_dir : 0 < C_dir)
    (hx100 : 100 ≤ x) (hx100_ge : (1000 : ℝ) ≤ x ^ (γ / 100))
    (hC_le : C_dir ≤ x ^ (γ / 100)) (hlogx_le : Real.log x ≤ x ^ (γ / 50))
    (hR₀_lo : Real.exp (x ^ (γ / 2)) / 2 ≤ (R₀ : ℝ))
    (hR₀_ge100 : 100 ≤ R₀) (hlogR₀_le : Real.log (R₀ : ℝ) ≤ x ^ (γ / 2))
    (hPR_card_lo : (1 / 4 : ℝ) * (R₀ : ℝ) / Real.log (R₀ : ℝ) ≤ (card_PR : ℝ))
    (_hPR_pos : 0 < card_PR)
    (hm₀_ge1 : 1 ≤ m₀) (hm₀_lo : x ^ (γ / 8) / 2 ≤ (m₀ : ℝ)) (hm₀_hi : (m₀ : ℝ) ≤ x ^ (γ / 8))
    (hW_nn : 0 ≤ W_sum) (hW_bd : W_sum ≤ 2 * x ^ (γ / 50))
    (hPsm_le : (card_Psm : ℝ) ≤ Real.exp (x ^ (γ / 8)) + 1) :
    let E_single : ℝ :=
      (8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ)) + 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)) /
        Real.sqrt (R₀ : ℝ)
    (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ ≤ Real.exp (-(x ^ (γ / 8) / 2)) ∧
    2 * ((m₀ + 1 : ℝ) * (2 * (card_Psm : ℝ) + 1) ^ m₀) * E_single ≤ Real.exp (-(x ^ (γ / 8) / 2)) ∧
    1 / (card_PR : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) ∧
    (8 * (R₀ : ℝ) ^ 2 / Real.exp (x ^ (γ / 8))) / (card_PR : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) ∧
    6 * Real.exp (-(x ^ (γ / 8) / 2)) ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by
  intro E_single
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → x ^ a ≤ x ^ b := fun h => Real.rpow_le_rpow_of_exponent_le hx_ge1 h
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge100
  have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by linarith only [hR100])
  have hE_nn : 0 ≤ E_single := by dsimp only [E_single]; positivity
  -- 1. Order-m₀ tail bound
  have h1 : (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀ ≤ Real.exp (-(x ^ (γ / 8) / 2)) := by
    have hbase : Real.exp 1 * W_sum / (m₀ : ℝ) ≤ Real.exp (-1) := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_ge1
      rw [div_le_iff₀ hm₀_pos]
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he_m1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1
      have h36 : (36 : ℝ) ≤ x ^ (21 * γ / 200) :=
        le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
      calc Real.exp 1 * W_sum
          ≤ 3 * (2 * x ^ (γ / 50)) := mul_le_mul he1 hW_bd hW_nn (by norm_num)
        _ = (1 / 6 : ℝ) * (36 * x ^ (γ / 50)) := by ring
        _ ≤ (1 / 6 : ℝ) * (x ^ (21 * γ / 200) * x ^ (γ / 50)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h36 (by positivity)) (by norm_num)
        _ = (1 / 3 : ℝ) * (x ^ (γ / 8) / 2) := by
            rw [← Real.rpow_add hxpos, show 21 * γ / 200 + γ / 50 = γ / 8 by ring]; ring
        _ ≤ Real.exp (-1) * (m₀ : ℝ) := mul_le_mul he_m1 hm₀_lo (by positivity) (Real.exp_pos _).le
    calc (Real.exp 1 * W_sum / (m₀ : ℝ)) ^ m₀
        ≤ (Real.exp (-1)) ^ m₀ := pow_le_pow_left₀ (by positivity) hbase m₀
      _ = Real.exp (-(m₀ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(x ^ (γ / 8) / 2)) := Real.exp_le_exp.mpr (by linarith only [hm₀_lo])
  -- 2. Character-sum term bound
  have h2 : 2 * ((m₀ + 1 : ℝ) * (2 * (card_Psm : ℝ) + 1) ^ m₀) * E_single ≤
      Real.exp (-(x ^ (γ / 8) / 2)) := by
    set z₀ : ℝ := Real.exp (x ^ (γ / 8))
    have h2P1 : 2 * (card_Psm : ℝ) + 1 ≤ Real.exp (2 * x ^ (γ / 8)) := by
      have h4 : (4 : ℝ) ≤ z₀ := by
        have hx8 : (2 : ℝ) ≤ x ^ (γ / 8) :=
          le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [hsq]; nlinarith
        exact h4e.trans (Real.exp_le_exp.mpr hx8)
      calc 2 * (card_Psm : ℝ) + 1 ≤ 2 * (z₀ + 1) + 1 := by linarith only [hPsm_le]
        _ ≤ 4 * z₀ := by linarith only [h4]
        _ ≤ z₀ * z₀ := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = Real.exp (2 * x ^ (γ / 8)) := by dsimp only [z₀]; rw [← Real.exp_add]; congr 1; ring
    have hcoef_le : 2 * ((m₀ + 1 : ℝ) * (2 * (card_Psm : ℝ) + 1) ^ m₀) ≤ Real.exp (3 * x ^ (γ / 4)) := by
      have hm2 : 2 * ((m₀ : ℝ) + 1) ≤ Real.exp (x ^ (γ / 4)) := by
        have hx8 : (1000 : ℝ) ≤ x ^ (γ / 8) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
        have h1' : 2 * ((m₀ : ℝ) + 1) ≤ 4 * x ^ (γ / 8) := by linarith only [hm₀_hi, hx8]
        have h2' : 4 * x ^ (γ / 8) ≤ x ^ (γ / 4) := by
          calc 4 * x ^ (γ / 8) ≤ x ^ (γ / 8) * x ^ (γ / 8) := mul_le_mul_of_nonneg_right (by linarith only [hx8]) (by positivity)
            _ = x ^ (γ / 4) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        linarith [Real.add_one_le_exp (x ^ (γ / 4)), h1', h2']
      have hpow_le : (2 * (card_Psm : ℝ) + 1) ^ m₀ ≤ Real.exp (2 * x ^ (γ / 4)) := by
        calc (2 * (card_Psm : ℝ) + 1) ^ m₀ ≤ (Real.exp (2 * x ^ (γ / 8))) ^ m₀ :=
              pow_le_pow_left₀ (by positivity) h2P1 m₀
          _ = Real.exp ((m₀ : ℝ) * (2 * x ^ (γ / 8))) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (x ^ (γ / 8) * (2 * x ^ (γ / 8))) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm₀_hi (by positivity))
          _ = Real.exp (2 * x ^ (γ / 4)) := by
              congr 1; rw [show x ^ (γ / 8) * (2 * x ^ (γ / 8)) = 2 * (x ^ (γ / 8) * x ^ (γ / 8)) by ring,
                ← Real.rpow_add hxpos]; congr 2; ring
      calc 2 * ((m₀ + 1 : ℝ) * (2 * (card_Psm : ℝ) + 1) ^ m₀)
          = (2 * ((m₀ : ℝ) + 1)) * (2 * (card_Psm : ℝ) + 1) ^ m₀ := by ring
        _ ≤ Real.exp (x ^ (γ / 4)) * Real.exp (2 * x ^ (γ / 4)) :=
            mul_le_mul hm2 hpow_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * x ^ (γ / 4)) := by rw [← Real.exp_add]; congr 1; ring
    have hEnum_le : 8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ)) + 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2) ≤
        Real.exp (x ^ (γ / 4)) := by
      have ha : (x ^ (γ / 2)) ^ 4 ≤ x ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
        exact hpow_mono (by push_cast; linarith only [hγ_small])
      have hb : x ^ (γ / 100) ≤ x ^ (1 / 5 : ℝ) := hpow_mono (by linarith only [hγ_small])
      have hc : x ^ (γ / 2) ≤ x ^ (1 / 5 : ℝ) := hpow_mono (by linarith only [hγ_small])
      have hpoly : 8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ)) + 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2) ≤
          4000 * x := by
        have hA : 8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ)) ≤ 2400 * x ^ (3 / 5 : ℝ) := by
          calc 8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ))
              = 2400 * (C_dir * (x ^ (γ / 2)) ^ 4 * x ^ (1 / 5 : ℝ)) := by ring
            _ ≤ 2400 * (x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul (hC_le.trans hb) ha (by positivity) (by positivity)) (by positivity)) (by norm_num)
            _ = 2400 * x ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
        have hB : 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2) ≤ 1600 * x ^ (3 / 5 : ℝ) := by
          calc 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)
              ≤ 1600 * x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
            _ = 1600 * x ^ (2 / 5 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hxpos]; norm_num
            _ ≤ 1600 * x ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_left (hpow_mono (by norm_num)) (by norm_num)
        have hC : x ^ (3 / 5 : ℝ) ≤ x := (hpow_mono (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
        linarith only [hA, hB, hC]
      refine hpoly.trans ?_
      rw [← Real.exp_log (by positivity : 0 < 4000 * x)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by norm_num) hxpos.ne']
      have hlog4000 : Real.log 4000 ≤ 10 := by
        have h1' : (4000 : ℝ) ≤ Real.exp 10 := by
          have he := Real.exp_one_gt_d9
          have h10 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
          have h3' : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
          rw [h10] at h3'; norm_num at h3'; linarith
        exact (Real.log_le_log (by norm_num) h1').trans_eq (Real.log_exp 10)
      have h10_le : (10 : ℝ) + x ^ (γ / 50) ≤ x ^ (γ / 4) := by
        have hx50 : (1000 : ℝ) ≤ x ^ (γ / 50) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
        have h2x : (2 : ℝ) ≤ x ^ (23 * γ / 100) := le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
        have hmul : 2 * x ^ (γ / 50) ≤ x ^ (γ / 4) := by
          calc 2 * x ^ (γ / 50) ≤ x ^ (23 * γ / 100) * x ^ (γ / 50) := mul_le_mul_of_nonneg_right h2x (by positivity)
            _ = x ^ (γ / 4) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        linarith only [hx50, hmul]
      linarith only [hlog4000, hlogx_le, h10_le]
    have hsqrt_lo : Real.exp (x ^ (γ / 2) / 2) / 2 ≤ Real.sqrt (R₀ : ℝ) := by
      have h1' : Real.exp (x ^ (γ / 2) / 2) / 2 = Real.sqrt (Real.exp (x ^ (γ / 2)) / 4) := by
        rw [Real.sqrt_div (Real.exp_pos _).le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.exp_half]
      rw [h1']; exact Real.sqrt_le_sqrt (by linarith only [hR₀_lo])
    have hE_exp : E_single ≤ 2 * Real.exp (x ^ (γ / 4) - x ^ (γ / 2) / 2) := by
      dsimp only [E_single]
      calc _ ≤ Real.exp (x ^ (γ / 4)) / (Real.exp (x ^ (γ / 2) / 2) / 2) :=
            div_le_div₀ (Real.exp_pos _).le hEnum_le (by positivity) hsqrt_lo
        _ = 2 * Real.exp (x ^ (γ / 4) - x ^ (γ / 2) / 2) := by rw [Real.exp_sub]; ring
    calc 2 * ((m₀ + 1 : ℝ) * (2 * (card_Psm : ℝ) + 1) ^ m₀) * E_single
        ≤ Real.exp (3 * x ^ (γ / 4)) * (2 * Real.exp (x ^ (γ / 4) - x ^ (γ / 2) / 2)) :=
          mul_le_mul hcoef_le hE_exp hE_nn (Real.exp_pos _).le
      _ = 2 * Real.exp (4 * x ^ (γ / 4) - x ^ (γ / 2) / 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(x ^ (γ / 8) / 2)) := by
          rw [show (2 : ℝ) * Real.exp _ = Real.exp (Real.log 2 + (4 * x ^ (γ / 4) - x ^ (γ / 2) / 2)) by
            rw [Real.exp_add, Real.exp_log (by norm_num)]]
          refine Real.exp_le_exp.mpr ?_
          have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have hx4 : (1000 : ℝ) ≤ x ^ (γ / 4) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
          have h10 : 10 * x ^ (γ / 4) ≤ x ^ (γ / 2) := by
            calc 10 * x ^ (γ / 4) ≤ x ^ (γ / 4) * x ^ (γ / 4) := mul_le_mul_of_nonneg_right (by linarith only [hx4]) (by positivity)
              _ = x ^ (γ / 2) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          have hx8_le : x ^ (γ / 8) ≤ x ^ (γ / 4) := hpow_mono (by linarith only [hγ0])
          linarith only [hlog2, h10, hx8_le, hx4]
  -- 3. Diagonal pair bound: 1 / |P_R| ≤ (1/4) exp(-10 x^(γ/50))
  have h3 : 1 / (card_PR : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by
    have hPR_huge : 4 * Real.exp (10 * x ^ (γ / 50)) ≤ (card_PR : ℝ) := by
      have hlo : (1 / 4 : ℝ) * (Real.exp (x ^ (γ / 2)) / 2) / x ^ (γ / 2) ≤ (card_PR : ℝ) :=
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR₀_lo (by norm_num))
          hlogR_pos hlogR₀_le).trans hPR_card_lo
      refine le_trans ?_ hlo
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)]
      have h32 : 32 * x ^ (γ / 2) ≤ Real.exp (x ^ (γ / 2) / 2) := by
        have hx2 : (1000 : ℝ) ≤ x ^ (γ / 2) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
        have hsq : (x ^ (γ / 2) / 2) ^ 2 / 2 ≤ Real.exp (x ^ (γ / 2) / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ (γ / 2) / 2) 3
          have hmem : (2 : ℕ) ∈ Finset.range 3 := by decide
          simpa using (Finset.single_le_sum (fun _ _ => by positivity) hmem).trans hsum
        nlinarith only [hx2, hsq]
      have h10 : 10 * x ^ (γ / 50) ≤ x ^ (γ / 2) / 2 := by
        have h20 : (20 : ℝ) ≤ x ^ (48 * γ / 100) := le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
        have hmul : 20 * x ^ (γ / 50) ≤ x ^ (γ / 2) := by
          calc 20 * x ^ (γ / 50) ≤ x ^ (48 * γ / 100) * x ^ (γ / 50) := mul_le_mul_of_nonneg_right h20 (by positivity)
            _ = x ^ (γ / 2) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        linarith only [hmul]
      calc 4 * Real.exp (10 * x ^ (γ / 50)) * x ^ (γ / 2)
          = (1 / 8 : ℝ) * ((32 * x ^ (γ / 2)) * Real.exp (10 * x ^ (γ / 50))) := by ring
        _ ≤ (1 / 8 : ℝ) * (Real.exp (x ^ (γ / 2) / 2) * Real.exp (x ^ (γ / 2) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h32 (Real.exp_le_exp.mpr h10) (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num)
        _ = (1 / 4 : ℝ) * (Real.exp (x ^ (γ / 2)) / 2) := by rw [← Real.exp_add, add_halves]; ring
    calc 1 / (card_PR : ℝ) ≤ 1 / (4 * Real.exp (10 * x ^ (γ / 50))) := one_div_le_one_div_of_le (by positivity) hPR_huge
      _ = (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by rw [Real.exp_neg]; ring
  -- 4. Opposite-sign pair bound
  have h4 : (8 * (R₀ : ℝ) ^ 2 / Real.exp (x ^ (γ / 8))) / (card_PR : ℝ) ^ 2 ≤
      (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by
    have hPR_sq : (R₀ : ℝ) ^ 2 / (16 * (Real.log (R₀ : ℝ)) ^ 2) ≤ (card_PR : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hPR_card_lo 2
      have hrew : ((1 / 4 : ℝ) * (R₀ : ℝ) / Real.log (R₀ : ℝ)) ^ 2 = (R₀ : ℝ) ^ 2 / (16 * (Real.log (R₀ : ℝ)) ^ 2) := by ring
      rwa [hrew] at hsq
    have hstep : (8 * (R₀ : ℝ) ^ 2 / Real.exp (x ^ (γ / 8))) / (card_PR : ℝ) ^ 2 ≤
        128 * (x ^ (γ / 2)) ^ 2 / Real.exp (x ^ (γ / 8)) := by
      calc (8 * (R₀ : ℝ) ^ 2 / Real.exp (x ^ (γ / 8))) / (card_PR : ℝ) ^ 2
          ≤ (8 * (R₀ : ℝ) ^ 2 / Real.exp (x ^ (γ / 8))) / ((R₀ : ℝ) ^ 2 / (16 * (Real.log (R₀ : ℝ)) ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPR_sq
        _ = 128 * (Real.log (R₀ : ℝ)) ^ 2 / Real.exp (x ^ (γ / 8)) := by
            have hR0_ne : (R₀ : ℝ) ≠ 0 := by positivity
            field_simp [hR0_ne, (Real.exp_pos (x ^ (γ / 8))).ne']
            ring
        _ ≤ 128 * (x ^ (γ / 2)) ^ 2 / Real.exp (x ^ (γ / 8)) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogR_pos.le hlogR₀_le 2) (by norm_num)) (by positivity)
    refine hstep.trans ?_
    rw [div_le_iff₀ (Real.exp_pos _), show (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) * Real.exp (x ^ (γ / 8)) =
      (1 / 4 : ℝ) * Real.exp (x ^ (γ / 8) - 10 * x ^ (γ / 50)) by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    have hsub_ge : x ^ (γ / 8) / 2 ≤ x ^ (γ / 8) - 10 * x ^ (γ / 50) := by
      have h20 : (20 : ℝ) ≤ x ^ (21 * γ / 200) := le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
      have hmul : 20 * x ^ (γ / 50) ≤ x ^ (γ / 8) := by
        calc 20 * x ^ (γ / 50) ≤ x ^ (21 * γ / 200) * x ^ (γ / 50) := mul_le_mul_of_nonneg_right h20 (by positivity)
          _ = x ^ (γ / 8) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      linarith only [hmul]
    have h512 : 512 * x ^ γ ≤ Real.exp (x ^ (γ / 8) / 2) := by
      rw [← Real.exp_log (by positivity : 0 < 512 * x ^ γ)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hxpos _).ne', Real.log_rpow hxpos]
      have hlog512 : Real.log 512 ≤ 10 := by
        have h1' : (512 : ℝ) ≤ Real.exp 10 := by
          have he := Real.exp_one_gt_d9
          have h10 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
          have h2' : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
          rw [h10] at h2'; norm_num at h2'; linarith
        exact (Real.log_le_log (by norm_num) h1').trans_eq (Real.log_exp 10)
      have hγlog : γ * Real.log x ≤ x ^ (γ / 50) := by
        have h1' : γ ≤ 1 := by linarith only [hγ_small]
        have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
        nlinarith only [h1', hlogx_le, hlogx_nn]
      have h10x : (10 : ℝ) + x ^ (γ / 50) ≤ x ^ (γ / 8) / 2 := by
        have hx50 : (1000 : ℝ) ≤ x ^ (γ / 50) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
        have h20 : (20 : ℝ) ≤ x ^ (21 * γ / 200) := le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
        have hmul : 20 * x ^ (γ / 50) ≤ x ^ (γ / 8) := by
          calc 20 * x ^ (γ / 50) ≤ x ^ (21 * γ / 200) * x ^ (γ / 50) := mul_le_mul_of_nonneg_right h20 (by positivity)
            _ = x ^ (γ / 8) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        linarith only [hx50, hmul]
      linarith only [hlog512, hγlog, h10x]
    have hsq_γ : (x ^ (γ / 2)) ^ 2 = x ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    rw [hsq_γ]
    calc 128 * x ^ γ = (1 / 4 : ℝ) * (512 * x ^ γ) := by ring
      _ ≤ (1 / 4 : ℝ) * Real.exp (x ^ (γ / 8) / 2) := mul_le_mul_of_nonneg_left h512 (by norm_num)
      _ ≤ (1 / 4 : ℝ) * Real.exp (x ^ (γ / 8) - 10 * x ^ (γ / 50)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsub_ge) (by norm_num)
  -- 5. Mean-difference comparison
  have h5 : 6 * Real.exp (-(x ^ (γ / 8) / 2)) ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by
    have h24 : (24 : ℝ) ≤ Real.exp (x ^ (γ / 8) / 2 - 10 * x ^ (γ / 50)) := by
      have hsub : x ^ (γ / 8) / 4 ≤ x ^ (γ / 8) / 2 - 10 * x ^ (γ / 50) := by
        have h40 : (40 : ℝ) ≤ x ^ (21 * γ / 200) := le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
        have hmul : 40 * x ^ (γ / 50) ≤ x ^ (γ / 8) := by
          calc 40 * x ^ (γ / 50) ≤ x ^ (21 * γ / 200) * x ^ (γ / 50) := mul_le_mul_of_nonneg_right h40 (by positivity)
            _ = x ^ (γ / 8) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        linarith only [hmul]
      have hx8 : (1000 : ℝ) ≤ x ^ (γ / 8) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
      have h100 : (24 : ℝ) ≤ 1 + x ^ (γ / 8) / 4 := by linarith only [hx8]
      have h100' : (24 : ℝ) ≤ Real.exp (x ^ (γ / 8) / 4) := by
        linarith [Real.add_one_le_exp (x ^ (γ / 8) / 4), h100]
      exact h100'.trans (Real.exp_le_exp.mpr hsub)
    have hmul := mul_le_mul_of_nonneg_right h24 (Real.exp_pos (-(x ^ (γ / 8) / 2))).le
    rw [← Real.exp_add, show x ^ (γ / 8) / 2 - 10 * x ^ (γ / 50) + -(x ^ (γ / 8) / 2) = -(10 * x ^ (γ / 50)) by ring] at hmul
    linarith only [hmul]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Setup bounds for Lemma 8.1 (`R₀, P_R, m₀, z₀, P_sm, W_sum`), separated out to keep
`lem_extras` elaboration fast and well below the default heartbeat limit. -/
private lemma lem_extras_setup
    {γ R₁ cM C₂ C_dir x_pnt x : ℝ}
    (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hR₁ : 2 ≤ R₁)
    (hC₂ : 0 < C₂) (hC_dir : 0 < C_dir)
    (hMert : ∀ z : ℝ, 3 ≤ z →
      |(∑ ℓ ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) -
        (Real.log (Real.log z) + cM)| ≤ C₂ / Real.log z)
    (hPNT_eps : ∀ y : ℝ, x_pnt ≤ y →
      |((((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) / (y / Real.log y)) - 1| ≤ 1 / 10)
    (hx : max 100 ((max (max (1000 + |cM| + C₂ + C_dir) (Real.log (max 100 x_pnt) + 100))
      (max ((1600 / γ) ^ 2 + 100) ((R₁ + 100) * (100 / γ)))) ^ (100 / γ)) ≤ x)
    {B : ℕ} [NeZero B] (h30B : 30 ∣ B) (hB_bd : (B : ℝ) ≤ (Real.log x) ^ R₁)
    (σ : ℕ → Bool) (v₀ : Finset ℕ)
    (hv₀ : ∀ f ∈ v₀, f.Prime ∧ (x + 1) / 2 < (f : ℝ) ∧ (f : ℝ) ≤ x)
    (hv₀_card : (v₀.card : ℝ) ≤ x ^ (25 * γ)) :
    let R₀ : ℕ := 2 * ⌊Real.exp (x ^ (γ / 2)) / 2⌋₊
    let z₀ : ℝ := Real.exp (x ^ (γ / 8))
    let P_R := ((Finset.range (R₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))
    let P_sm := ((Finset.range (⌊z₀⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ ∉ B.primeFactors)
    let Forb : ℕ → Finset ℕ := fun ℓ => if ℓ ∈ v₀ then {1, ℓ - 1} else if σ ℓ then {ℓ - 1} else {1}
    let m₀ : ℕ := ⌊x ^ (γ / 8)⌋₊
    let W_sum : ℝ := ∑ ℓ ∈ P_sm, ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)
    100 ≤ x ∧ (1000 : ℝ) ≤ x ^ (γ / 100) ∧ C_dir ≤ x ^ (γ / 100) ∧ R₁ ≤ x ^ (γ / 100) ∧
    2 ≤ Real.log x ∧ Real.log x ≤ x ^ (γ / 50) ∧
    Even R₀ ∧ Real.exp (x ^ (γ / 2)) / 2 ≤ (R₀ : ℝ) ∧ 100 ≤ R₀ ∧
    Real.log (R₀ : ℝ) ≤ x ^ (γ / 2) ∧
    (1 / 4 : ℝ) * (R₀ : ℝ) / Real.log (R₀ : ℝ) ≤ (P_R.card : ℝ) ∧ 0 < P_R.card ∧
    1 ≤ m₀ ∧ x ^ (γ / 8) / 2 ≤ (m₀ : ℝ) ∧ (m₀ : ℝ) ≤ x ^ (γ / 8) ∧
    3 ≤ z₀ ∧ (B : ℝ) ≤ (R₀ : ℝ) / 2 ∧
    0 ≤ W_sum ∧ W_sum ≤ 2 * x ^ (γ / 50) ∧ (P_sm.card : ℝ) ≤ z₀ + 1 ∧
    (∀ ℓ ∈ P_sm, ℓ.Prime ∧ ℓ ∉ B.primeFactors ∧ 7 ≤ ℓ ∧ (ℓ : ℝ) ≤ z₀ ∧
      (ℓ : ℝ) ≤ (R₀ : ℝ) / 2 ∧ (Forb ℓ).card ≤ 2 ∧ 4 * (Forb ℓ).card ≤ ℓ - 1 ∧
      ∀ r ∈ Forb ℓ, 0 < r ∧ r < ℓ) := by
  intro R₀ z₀ P_R P_sm Forb m₀ W_sum
  let K_thr : ℝ := max (max (1000 + |cM| + C₂ + C_dir) (Real.log (max 100 x_pnt) + 100))
    (max ((1600 / γ) ^ 2 + 100) ((R₁ + 100) * (100 / γ)))
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hK_pos : 0 < K_thr := by
    dsimp only [K_thr]
    have : (0 : ℝ) < 1000 + |cM| + C₂ + C_dir := by positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (le_max_left _ _))
  have hK_le : K_thr ≤ x ^ (γ / 100) := by
    have h1 : K_thr ^ (100 / γ) ≤ x := (le_max_right _ _).trans hx
    calc K_thr = (K_thr ^ (100 / γ)) ^ (γ / 100) := by
          rw [← Real.rpow_mul hK_pos.le, show (100 / γ) * (γ / 100) = 1 by field_simp [hγ0.ne'], Real.rpow_one]
      _ ≤ x ^ (γ / 100) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hx100_ge : (1000 : ℝ) ≤ x ^ (γ / 100) := by
    have : (1000 : ℝ) ≤ K_thr := by
      dsimp only [K_thr]; have : (0 : ℝ) ≤ |cM| + C₂ + C_dir := by positivity
      exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    linarith only [this, hK_le]
  have hC_le : C_dir ≤ x ^ (γ / 100) := by
    have : C_dir ≤ K_thr := by
      dsimp only [K_thr]; have : (0 : ℝ) ≤ 1000 + |cM| + C₂ := by positivity
      exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    exact this.trans hK_le
  have hR1_le : R₁ ≤ x ^ (γ / 100) := by
    have h100 : (1 : ℝ) ≤ 100 / γ := by rw [one_le_div hγ0]; linarith only [hγ_small]
    exact (by nlinarith only [h100, hR₁] : R₁ ≤ (R₁ + 100) * (100 / γ)).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hK_le)
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → x ^ a ≤ x ^ b := fun h => Real.rpow_le_rpow_of_exponent_le hx_ge1 h
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have : Real.exp 2 ≤ 100 := by
      have h1 := Real.exp_one_lt_d9
      have h1p := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith only [h1, h1p]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) (this.trans hx100)
  have hlogx_le : Real.log x ≤ x ^ (γ / 50) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (γ / 100))
    rw [Real.log_rpow hxpos] at h1
    have h2 : 100 / γ ≤ K_thr := by
      have h3 : 100 / γ ≤ (R₁ + 100) * (100 / γ) := by nlinarith [hR₁, div_pos (by norm_num : (0 : ℝ) < 100) hγ0]
      exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))
    calc Real.log x = (100 / γ) * ((γ / 100) * Real.log x) := by field_simp [hγ0.ne']
      _ ≤ x ^ (γ / 100) * x ^ (γ / 100) := mul_le_mul (h2.trans hK_le) (by linarith only [h1]) (by positivity) (by positivity)
      _ = x ^ (γ / 50) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hR₀_even : Even R₀ := ⟨⌊Real.exp (x ^ (γ / 2)) / 2⌋₊, by dsimp only [R₀]; ring⟩
  have hexp_half_ge : max 100 x_pnt ≤ Real.exp (x ^ (γ / 2)) / 2 := by
    have h1 : Real.log (max 100 x_pnt) + 100 ≤ x ^ (γ / 2) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hK_le.trans (hpow_mono (by linarith only [hγ0])))
    have h2 : max 100 x_pnt * 2 ≤ Real.exp (x ^ (γ / 2)) := by
      have hpos : 0 < max 100 x_pnt := by positivity
      have hlog2 : Real.log 2 ≤ 100 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      calc max 100 x_pnt * 2 = Real.exp (Real.log (max 100 x_pnt) + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log hpos, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (x ^ (γ / 2)) := Real.exp_le_exp.mpr (by linarith only [h1, hlog2])
    linarith only [h2]
  have hR₀_lo : Real.exp (x ^ (γ / 2)) / 2 ≤ (R₀ : ℝ) := by
    have h1 : Real.exp (x ^ (γ / 2)) / 2 - 1 ≤ (⌊Real.exp (x ^ (γ / 2)) / 2⌋₊ : ℝ) :=
      sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have h2 : (100 : ℝ) ≤ Real.exp (x ^ (γ / 2)) / 2 := (le_max_left _ _).trans hexp_half_ge
    dsimp only [R₀]; push_cast; linarith only [h1, h2]
  have hR₀_hi : (R₀ : ℝ) ≤ Real.exp (x ^ (γ / 2)) := by
    have h1 : (⌊Real.exp (x ^ (γ / 2)) / 2⌋₊ : ℝ) ≤ Real.exp (x ^ (γ / 2)) / 2 := Nat.floor_le (by positivity)
    dsimp only [R₀]; push_cast; linarith only [h1]
  have hR₀_ge100 : 100 ≤ R₀ := by
    have h1 : (100 : ℝ) ≤ (R₀ : ℝ) := ((le_max_left _ _).trans hexp_half_ge).trans hR₀_lo
    exact_mod_cast h1
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge100
  have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by linarith only [hR100])
  have hR₀_half_ge_pnt : x_pnt ≤ (R₀ : ℝ) / 2 := by
    have h2 : Real.exp (x ^ (γ / 2)) / 2 - 1 ≤ (⌊Real.exp (x ^ (γ / 2)) / 2⌋₊ : ℝ) :=
      sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have h3 : Real.log (max 100 x_pnt) + 100 ≤ x ^ (γ / 2) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hK_le.trans (hpow_mono (by linarith only [hγ0])))
    have h4 : 4 * max 100 x_pnt ≤ Real.exp (x ^ (γ / 2)) := by
      have hpos : 0 < max 100 x_pnt := by positivity
      have hlog4 : Real.log 4 ≤ 100 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      calc 4 * max 100 x_pnt = Real.exp (Real.log (max 100 x_pnt) + Real.log 4) := by
            rw [Real.exp_add, Real.exp_log hpos, Real.exp_log (by norm_num)]; ring
        _ ≤ Real.exp (x ^ (γ / 2)) := Real.exp_le_exp.mpr (by linarith only [h3, hlog4])
    have h5 : (R₀ : ℝ) / 2 = (⌊Real.exp (x ^ (γ / 2)) / 2⌋₊ : ℝ) := by dsimp only [R₀]; push_cast; ring
    have h6 : x_pnt ≤ max 100 x_pnt := le_max_right _ _
    have h7 : (100 : ℝ) ≤ max 100 x_pnt := le_max_left _ _
    linarith only [h2, h4, h5, h6, h7]
  have hR₀_ge_pnt : x_pnt ≤ (R₀ : ℝ) := by linarith only [hR₀_half_ge_pnt, hR100]
  have hlogR₀_le : Real.log (R₀ : ℝ) ≤ x ^ (γ / 2) :=
    (Real.log_le_log (by positivity) hR₀_hi).trans_eq (Real.log_exp _)
  have hlogR₀_ge : x ^ (γ / 2) / 2 ≤ Real.log (R₀ : ℝ) := by
    have h1 : Real.log (Real.exp (x ^ (γ / 2)) / 2) ≤ Real.log (R₀ : ℝ) :=
      Real.log_le_log (by positivity) hR₀_lo
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hx2 : (1000 : ℝ) ≤ x ^ (γ / 2) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
    linarith only [h1, hlog2, hx2]
  have hPR_card_lo : (1 / 4 : ℝ) * (R₀ : ℝ) / Real.log (R₀ : ℝ) ≤ (P_R.card : ℝ) := by
    obtain ⟨k, hk⟩ := hR₀_even
    have hfl_half : ⌊(R₀ : ℝ) / 2⌋₊ = k := by
      have : (R₀ : ℝ) / 2 = (k : ℝ) := by rw [hk]; push_cast; ring
      rw [this, Nat.floor_natCast]
    have hfl_R₀ : ⌊(R₀ : ℝ)⌋₊ = R₀ := Nat.floor_natCast R₀
    have hsub : (Finset.range (k + 1)).filter Nat.Prime ⊆ (Finset.range (R₀ + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hPR_eq : P_R = (Finset.range (R₀ + 1)).filter Nat.Prime \ (Finset.range (k + 1)).filter Nat.Prime := by
      ext p; simp only [P_R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
      have hcast : (R₀ : ℝ) / 2 = (k : ℝ) := by rw [hk]; push_cast; ring
      rw [hcast]
      constructor
      · rintro ⟨⟨h1, h2⟩, hgt⟩
        have hkp : k < p := by exact_mod_cast hgt
        exact ⟨⟨h1, h2⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        have hkp : k < p := by by_contra hle; exact hnot ⟨by omega, h2⟩
        exact ⟨⟨h1, h2⟩, by exact_mod_cast hkp⟩
    have hcard_diff : (P_R.card : ℝ) =
        (((Finset.range (R₀ + 1)).filter Nat.Prime).card : ℝ) -
        (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) := by
      rw [hPR_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h1 := hPNT_eps (R₀ : ℝ) hR₀_ge_pnt
    rw [hfl_R₀, abs_le] at h1
    have h2 := hPNT_eps ((R₀ : ℝ) / 2) hR₀_half_ge_pnt
    rw [hfl_half, abs_le] at h2
    have hlogR2_pos : 0 < Real.log ((R₀ : ℝ) / 2) := Real.log_pos (by linarith only [hR100])
    have hpi1 : (9 / 10 : ℝ) * ((R₀ : ℝ) / Real.log (R₀ : ℝ)) ≤
        (((Finset.range (R₀ + 1)).filter Nat.Prime).card : ℝ) := by
      have h9 : (9 / 10 : ℝ) ≤ (((Finset.range (R₀ + 1)).filter Nat.Prime).card : ℝ) / ((R₀ : ℝ) / Real.log (R₀ : ℝ)) := by
        linarith only [h1.1]
      exact (le_div_iff₀ (div_pos (by positivity) hlogR_pos)).mp h9
    have hpi2 : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤
        (11 / 10 : ℝ) * (((R₀ : ℝ) / 2) / Real.log ((R₀ : ℝ) / 2)) := by
      have h11 : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) / (((R₀ : ℝ) / 2) / Real.log ((R₀ : ℝ) / 2)) ≤ 11 / 10 := by
        linarith only [h2.2]
      exact (div_le_iff₀ (div_pos (by positivity) hlogR2_pos)).mp h11
    have hlog_cmp : (9 / 10 : ℝ) * Real.log (R₀ : ℝ) ≤ Real.log ((R₀ : ℝ) / 2) := by
      rw [Real.log_div (by positivity) (by norm_num)]
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hx2 : (1000 : ℝ) ≤ x ^ (γ / 2) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
      linarith only [hlog2, hlogR₀_ge, hx2]
    have hpi2' : (11 / 10 : ℝ) * (((R₀ : ℝ) / 2) / Real.log ((R₀ : ℝ) / 2)) ≤
        (11 / 18 : ℝ) * ((R₀ : ℝ) / Real.log (R₀ : ℝ)) := by
      have hdiv : ((R₀ : ℝ) / 2) / Real.log ((R₀ : ℝ) / 2) ≤ ((R₀ : ℝ) / 2) / ((9 / 10 : ℝ) * Real.log (R₀ : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_cmp
      calc (11 / 10 : ℝ) * (((R₀ : ℝ) / 2) / Real.log ((R₀ : ℝ) / 2))
          ≤ (11 / 10 : ℝ) * (((R₀ : ℝ) / 2) / ((9 / 10 : ℝ) * Real.log (R₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (11 / 18 : ℝ) * ((R₀ : ℝ) / Real.log (R₀ : ℝ)) := by ring
    have hq_pos : 0 < (R₀ : ℝ) / Real.log (R₀ : ℝ) := div_pos (by positivity) hlogR_pos
    rw [hcard_diff, mul_div_assoc]; linarith only [hpi1, hpi2, hpi2', hq_pos]
  have hPR_pos : 0 < P_R.card := by
    have h1 : (0 : ℝ) < (P_R.card : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hlogR_pos) hPR_card_lo
    exact_mod_cast h1
  have hm₀_ge1 : 1 ≤ m₀ := Nat.floor_pos.mpr (by
    have := hx100_ge.trans (hpow_mono (by linarith only [hγ0] : γ / 100 ≤ γ / 8)); linarith)
  have hm₀_lo : x ^ (γ / 8) / 2 ≤ (m₀ : ℝ) := by
    have h1 : x ^ (γ / 8) - 1 ≤ (m₀ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have h2 : (1000 : ℝ) ≤ x ^ (γ / 8) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
    linarith only [h1, h2]
  have hm₀_hi : (m₀ : ℝ) ≤ x ^ (γ / 8) := Nat.floor_le (by positivity)
  have hz₀_ge3 : 3 ≤ z₀ := by
    have h1 : (10 : ℝ) ≤ x ^ (γ / 8) := by
      have := hx100_ge.trans (hpow_mono (by linarith only [hγ0] : γ / 100 ≤ γ / 8)); linarith
    calc (3 : ℝ) ≤ 1 + x ^ (γ / 8) := by linarith
      _ ≤ Real.exp (x ^ (γ / 8)) := by linarith [Real.add_one_le_exp (x ^ (γ / 8))]
  have hz₀_lt_R₀2 : z₀ ≤ (R₀ : ℝ) / 2 := by
    have h1 : x ^ (γ / 8) + 2 ≤ x ^ (γ / 2) := by
      have h2 : (2 : ℝ) ≤ x ^ (3 * γ / 8) := le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ0])))
      have hmul : 2 * x ^ (γ / 8) ≤ x ^ (γ / 2) := by
        calc 2 * x ^ (γ / 8) ≤ x ^ (3 * γ / 8) * x ^ (γ / 8) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = x ^ (γ / 2) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      have hge : (1000 : ℝ) ≤ x ^ (γ / 8) := hx100_ge.trans (hpow_mono (by linarith only [hγ0]))
      linarith only [hmul, hge]
    have h2 : 4 * z₀ ≤ Real.exp (x ^ (γ / 2)) := by
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [hsq]; nlinarith
        exact (Real.log_le_log (by norm_num) h4e).trans_eq (Real.log_exp 2)
      calc 4 * z₀ = Real.exp (x ^ (γ / 8) + Real.log 4) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
        _ ≤ Real.exp (x ^ (γ / 2)) := Real.exp_le_exp.mpr (by linarith only [h1, hlog4])
    linarith only [h2, hR₀_lo]
  have hB_le_R₀2 : (B : ℝ) ≤ (R₀ : ℝ) / 2 := by
    have h1 : Real.log ((Real.log x) ^ R₁) ≤ x ^ (γ / 8) := by
      rw [Real.log_rpow (by linarith only [hlogx_ge2])]
      have hll : Real.log (Real.log x) ≤ Real.log x := (Real.log_le_sub_one_of_pos (by linarith only [hlogx_ge2])).trans (by linarith)
      calc R₁ * Real.log (Real.log x) ≤ x ^ (γ / 100) * x ^ (γ / 50) :=
            mul_le_mul hR1_le (hll.trans hlogx_le) (Real.log_nonneg (by linarith only [hlogx_ge2])) (by positivity)
        _ = x ^ (3 * γ / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (γ / 8) := hpow_mono (by linarith only [hγ0])
    have h2 : (B : ℝ) ≤ z₀ := hB_bd.trans (by
      rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith only [hlogx_ge2]) R₁)]
      exact Real.exp_le_exp.mpr h1)
    exact h2.trans hz₀_lt_R₀2
  have hP_sm_props : ∀ ℓ ∈ P_sm, ℓ.Prime ∧ ℓ ∉ B.primeFactors ∧ 7 ≤ ℓ ∧ (ℓ : ℝ) ≤ z₀ ∧
      (ℓ : ℝ) ≤ (R₀ : ℝ) / 2 ∧ (Forb ℓ).card ≤ 2 ∧ 4 * (Forb ℓ).card ≤ ℓ - 1 ∧
      ∀ r ∈ Forb ℓ, 0 < r ∧ r < ℓ := by
    intro ℓ hℓ
    obtain ⟨h1, hnotB⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp h1
    have hℓ_le_z₀ : (ℓ : ℝ) ≤ z₀ :=
      (Nat.cast_le.mpr (by have := Finset.mem_range.mp hr; omega : ℓ ≤ ⌊z₀⌋₊)).trans (Nat.floor_le (by positivity))
    have hB_pos : 0 < B := NeZero.pos B
    have hℓ_ge7 : 7 ≤ ℓ := by
      have hne2 : ℓ ≠ 2 := fun h => hnotB (h ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 30).trans h30B, hB_pos.ne'⟩)
      have hne3 : ℓ ≠ 3 := fun h => hnotB (h ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by decide : 3 ∣ 30).trans h30B, hB_pos.ne'⟩)
      have hne5 : ℓ ≠ 5 := fun h => hnotB (h ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_five, (by decide : 5 ∣ 30).trans h30B, hB_pos.ne'⟩)
      have hge2 := hpr.two_le
      by_contra hlt; push Not at hlt
      interval_cases ℓ <;> contradiction
    have hF_le2 : (Forb ℓ).card ≤ 2 := by
      dsimp only [Forb]; split_ifs
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · simp
      · simp
    have hF_4 : 4 * (Forb ℓ).card ≤ ℓ - 1 := by
      dsimp only [Forb]; split_ifs with hv
      · have hgt : (x + 1) / 2 < (ℓ : ℝ) := (hv₀ ℓ hv).2.1
        have hℓ50 : 50 ≤ ℓ := by
          have : (50 : ℝ) < (ℓ : ℝ) := by linarith only [hgt, hx100]
          exact_mod_cast this.le
        have h2 : ({1, ℓ - 1} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      · simp; omega
      · simp; omega
    have hF_mem : ∀ r ∈ Forb ℓ, 0 < r ∧ r < ℓ := by
      intro r hr'; dsimp only [Forb] at hr'; split_ifs at hr'
      · rcases Finset.mem_insert.mp hr' with rfl | h2
        · omega
        · rw [Finset.mem_singleton.mp h2]; omega
      · rw [Finset.mem_singleton.mp hr']; omega
      · rw [Finset.mem_singleton.mp hr']; omega
    exact ⟨hpr, hnotB, hℓ_ge7, hℓ_le_z₀, hℓ_le_z₀.trans hz₀_lt_R₀2, hF_le2, hF_4, hF_mem⟩
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun ℓ hℓ => div_nonneg (Nat.cast_nonneg _) (by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hP_sm_props ℓ hℓ).1.two_le
    linarith only [h2])
  have hW_sum_bd : W_sum ≤ 2 * x ^ (γ / 50) := by
    have hterm_le : ∀ ℓ ∈ P_sm, ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1) ≤
        2 * (1 / (ℓ : ℝ)) + if ℓ ∈ v₀ then 8 / x else 0 := by
      intro ℓ hℓ
      have h7 : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hP_sm_props ℓ hℓ).2.2.1
      have hinv : (1 : ℝ) / ((ℓ : ℝ) - 1) ≤ 2 * (1 / (ℓ : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith only [h7]) (by linarith only [h7])]; linarith only [h7]
      dsimp only [Forb]; split_ifs with hv
      · have hcard2 : (({1, ℓ - 1} : Finset ℕ).card : ℝ) ≤ 2 := by
          exact_mod_cast ((Finset.card_insert_le _ _).trans (by simp) : ({1, ℓ - 1} : Finset ℕ).card ≤ 2)
        have hgt : x / 4 ≤ (ℓ : ℝ) - 1 := by linarith only [(hv₀ ℓ hv).2.1, hx100]
        have h2 : (2 : ℝ) / ((ℓ : ℝ) - 1) ≤ 8 / x := by
          calc (2 : ℝ) / ((ℓ : ℝ) - 1) ≤ 2 / (x / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hgt
            _ = 8 / x := by ring
        have h1 : (({1, ℓ - 1} : Finset ℕ).card : ℝ) / ((ℓ : ℝ) - 1) ≤ 2 / ((ℓ : ℝ) - 1) :=
          div_le_div_of_nonneg_right hcard2 (by linarith only [h7])
        have h0 : 0 ≤ 2 * (1 / (ℓ : ℝ)) := by positivity
        linarith only [h1, h2, h0]
      · simp only [Finset.card_singleton, Nat.cast_one, add_zero]; exact hinv
      · simp only [Finset.card_singleton, Nat.cast_one, add_zero]; exact hinv
    have hsum1 : ∑ ℓ ∈ P_sm, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log (Real.log z₀) + cM + C₂ / Real.log z₀ := by
      have hsub : P_sm ⊆ (Finset.range (⌊z₀⌋₊ + 1)).filter Nat.Prime := Finset.filter_subset _ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ)) hsub (fun _ _ _ => by positivity)
      have hm := (abs_le.mp (hMert z₀ hz₀_ge3)).2
      linarith only [hle, hm]
    have hloglog : Real.log (Real.log z₀) = (γ / 8) * Real.log x := by
      dsimp only [z₀]; rw [Real.log_exp, Real.log_rpow hxpos]
    have hsum_v₀ : ∑ ℓ ∈ P_sm, (if ℓ ∈ v₀ then (8 : ℝ) / x else 0) ≤ 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((P_sm.filter (fun ℓ => ℓ ∈ v₀)).card : ℝ) ≤ (v₀.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
      have hx25 : x ^ (25 * γ) * 8 ≤ x := by
        have h8 : (8 : ℝ) ≤ x ^ (1 - 25 * γ) :=
          le_trans (by norm_num) (hx100_ge.trans (hpow_mono (by linarith only [hγ_small])))
        calc x ^ (25 * γ) * 8 ≤ x ^ (25 * γ) * x ^ (1 - 25 * γ) := mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = x := by rw [← Real.rpow_add hxpos, show 25 * γ + (1 - 25 * γ) = 1 by ring, Real.rpow_one]
      calc ((P_sm.filter (fun ℓ => ℓ ∈ v₀)).card : ℝ) * (8 / x)
          ≤ x ^ (25 * γ) * (8 / x) := mul_le_mul_of_nonneg_right (hcard.trans hv₀_card) (by positivity)
        _ = (x ^ (25 * γ) * 8) / x := by ring
        _ ≤ x / x := div_le_div_of_nonneg_right hx25 hxpos.le
        _ = 1 := div_self hxpos.ne'
    have hC2_le : C₂ / Real.log z₀ ≤ 1 := by
      dsimp only [z₀]; rw [Real.log_exp, div_le_one (Real.rpow_pos_of_pos hxpos _)]
      have : C₂ ≤ K_thr := by
        dsimp only [K_thr]; have : (0 : ℝ) ≤ 1000 + |cM| + C_dir := by positivity
        exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
      exact this.trans (hK_le.trans (hpow_mono (by linarith only [hγ0])))
    have h2cM3 : 2 * cM + 3 ≤ x ^ (γ / 50) := by
      have hcM_le : 2 * cM + 3 ≤ 2 * K_thr := by
        have h1 : 1000 + |cM| ≤ K_thr := by
          dsimp only [K_thr]; have : (0 : ℝ) ≤ C₂ + C_dir := by positivity
          exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
        linarith only [h1, le_abs_self cM]
      have h2K : 2 * K_thr ≤ x ^ (γ / 50) := by
        calc 2 * K_thr ≤ x ^ (γ / 100) * x ^ (γ / 100) := mul_le_mul (by linarith only [hx100_ge]) hK_le hK_pos.le (by positivity)
          _ = x ^ (γ / 50) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      linarith only [hcM_le, h2K]
    have hγlog : 2 * ((γ / 8) * Real.log x) ≤ x ^ (γ / 50) := by
      have h1 : 2 * (γ / 8) ≤ 1 := by linarith only [hγ_small]
      nlinarith only [h1, hlogx_le, hlogx_ge2]
    calc W_sum ≤ ∑ ℓ ∈ P_sm, (2 * (1 / (ℓ : ℝ)) + if ℓ ∈ v₀ then 8 / x else 0) :=
          Finset.sum_le_sum hterm_le
      _ = 2 * (∑ ℓ ∈ P_sm, (1 : ℝ) / (ℓ : ℝ)) + ∑ ℓ ∈ P_sm, (if ℓ ∈ v₀ then 8 / x else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ((γ / 8) * Real.log x + cM + 1) + 1 := by linarith only [hsum1, hloglog, hC2_le, hsum_v₀]
      _ = 2 * ((γ / 8) * Real.log x) + (2 * cM + 3) := by ring
      _ ≤ x ^ (γ / 50) + x ^ (γ / 50) := add_le_add hγlog h2cM3
      _ = 2 * x ^ (γ / 50) := by ring
  have hPsm_le : (P_sm.card : ℝ) ≤ z₀ + 1 := by
    have h1 : P_sm.card ≤ ⌊z₀⌋₊ + 1 := (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans (by simp)
    have h2 : (⌊z₀⌋₊ : ℝ) ≤ z₀ := Nat.floor_le (by positivity)
    have h1R : (P_sm.card : ℝ) ≤ (⌊z₀⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1R, h2]
  exact ⟨hx100, hx100_ge, hC_le, hR1_le, hlogx_ge2, hlogx_le, hR₀_even, hR₀_lo, hR₀_ge100,
    hlogR₀_le, hPR_card_lo, hPR_pos, hm₀_ge1, hm₀_lo, hm₀_hi, hz₀_ge3, hB_le_R₀2, hW_nn,
    hW_sum_bd, hPsm_le, hP_sm_props⟩

/-- Character-average expansion for the empirical prime-pair probability `Prob_pr` in Lemma 8.1. -/
private lemma lem_extras_prime_pair_char_id
    {B D₀ : ℕ} [NeZero D₀]
    (P_R P_sm : Finset ℕ) (Forb : ℕ → Finset ℕ)
    (J : Subgroup (DirichletCharacter ℂ D₀))
    (a₁ a₂ : ℕ) (y_star : (ZMod D₀)ˣ) :
    let μ_pr : DirichletCharacter ℂ D₀ → ℕ → ℂ := fun χ a =>
      ((P_R.card : ℝ) : ℂ)⁻¹ * ∑ p ∈ P_R, if goodEntry B P_sm Forb a p then χ (p : ZMod D₀) else 0
    let GoodPairs : Finset (ℕ × ℕ) := (P_R ×ˢ P_R).filter (fun rr =>
      Nat.Coprime rr.1 D₀ ∧ Nat.Coprime rr.2 D₀ ∧
      (∀ χ ∈ J, χ ((rr.1 * rr.2 : ℕ) : ZMod D₀) = χ (y_star : ZMod D₀)) ∧
      goodEntry B P_sm Forb a₁ rr.1 ∧ goodEntry B P_sm Forb a₂ rr.2)
    let Prob_pr : ℝ := ((P_R.card : ℝ) ^ 2)⁻¹ * (GoodPairs.card : ℝ)
    (Prob_pr : ℂ) = ((Fintype.card J : ℝ) : ℂ)⁻¹ *
      ∑ χ : J, (χ.1 (y_star : ZMod D₀))⁻¹ * μ_pr χ.1 a₁ * μ_pr χ.1 a₂ := by
  intro μ_pr GoodPairs Prob_pr
  have hprod_sum : ∀ χ : J,
      (χ.1 (y_star : ZMod D₀))⁻¹ * μ_pr χ.1 a₁ * μ_pr χ.1 a₂ =
      (((P_R.card : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ rr ∈ P_R ×ˢ P_R,
          if goodEntry B P_sm Forb a₁ rr.1 ∧ goodEntry B P_sm Forb a₂ rr.2
          then (χ.1 (y_star : ZMod D₀))⁻¹ * χ.1 (rr.1 : ZMod D₀) * χ.1 (rr.2 : ZMod D₀) else 0 := by
    intro χ
    dsimp only [μ_pr]
    rw [show (χ.1 (y_star : ZMod D₀))⁻¹ * (((P_R.card : ℝ) : ℂ)⁻¹ * _) * (((P_R.card : ℝ) : ℂ)⁻¹ * _) =
        (((P_R.card : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * ((χ.1 (y_star : ZMod D₀))⁻¹ *
          ((∑ p1 ∈ P_R, if goodEntry B P_sm Forb a₁ p1 then χ.1 (p1 : ZMod D₀) else 0) *
           (∑ p2 ∈ P_R, if goodEntry B P_sm Forb a₂ p2 then χ.1 (p2 : ZMod D₀) else 0))) by push_cast; ring]
    congr 1
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun rr _ => ?_
    split_ifs <;> try simp_all
    ring
  simp_rw [hprod_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_assoc, mul_comm (((Fintype.card J : ℝ) : ℂ)⁻¹), mul_assoc]
  dsimp only [Prob_pr, GoodPairs]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  congr 1
  rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun rr _ => ?_
  by_cases hgood : goodEntry B P_sm Forb a₁ rr.1 ∧ goodEntry B P_sm Forb a₂ rr.2
  · by_cases hcop : Nat.Coprime rr.1 D₀ ∧ Nat.Coprime rr.2 D₀
    · simp only [hgood, and_true, ↓reduceIte]
      let u12 : (ZMod D₀)ˣ := ZMod.unitOfCoprime (rr.1 * rr.2) (hcop.1.mul_left hcop.2)
      have hterm : ∀ χ : J,
          (χ.1 (y_star : ZMod D₀))⁻¹ * χ.1 (rr.1 : ZMod D₀) * χ.1 (rr.2 : ZMod D₀) =
          χ.1 (((u12 * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) := fun χ => by
        rw [Units.val_mul, map_mul χ.1, ZMod.coe_unitOfCoprime, Nat.cast_mul, map_mul χ.1]
        have hinv : χ.1 ((y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀) = (χ.1 (y_star : ZMod D₀))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        rw [hinv]; ring
      rw [Finset.sum_congr rfl fun χ _ => hterm χ, sum_subgroup_char_eq J (u12 * y_star⁻¹)]
      have hiff : (∀ χ ∈ J, χ ((rr.1 * rr.2 : ℕ) : ZMod D₀) = χ (y_star : ZMod D₀)) ↔
          (∀ χ ∈ J, χ (((u12 * y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀)) = 1) := by
        refine forall₂_congr fun χ _ => ?_
        rw [Units.val_mul, map_mul χ, ZMod.coe_unitOfCoprime]
        have hinv : χ ((y_star⁻¹ : (ZMod D₀)ˣ) : ZMod D₀) = (χ (y_star : ZMod D₀))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        have hne : χ (y_star : ZMod D₀) ≠ 0 := by
          intro h0; have := dirichlet_norm_eq_one_of_isUnit χ y_star.isUnit; rw [h0, norm_zero] at this; norm_num at this
        rw [hinv, mul_inv_eq_one₀ hne]
      by_cases hall : ∀ χ ∈ J, χ ((rr.1 * rr.2 : ℕ) : ZMod D₀) = χ (y_star : ZMod D₀)
      · rw [if_pos ⟨hcop.1, hcop.2, hall⟩, if_pos (hiff.mp hall),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Nat.cast_one]
      · rw [if_neg (fun h => hall h.2.2), if_neg (mt hiff.mpr hall), mul_zero, Nat.cast_zero]
    · simp only [hgood, and_true, ↓reduceIte]
      have hnot : ¬ (Nat.Coprime rr.1 D₀ ∧ Nat.Coprime rr.2 D₀ ∧
          (∀ χ ∈ J, χ ((rr.1 * rr.2 : ℕ) : ZMod D₀) = χ (y_star : ZMod D₀))) := fun h => hcop ⟨h.1, h.2.1⟩
      rw [if_neg hnot, Nat.cast_zero]
      have h0 : ∀ χ : J, (χ.1 (y_star : ZMod D₀))⁻¹ * χ.1 (rr.1 : ZMod D₀) * χ.1 (rr.2 : ZMod D₀) = 0 := fun χ => by
        by_cases h1 : Nat.Coprime rr.1 D₀
        · have h2 : ¬ Nat.Coprime rr.2 D₀ := fun h => hcop ⟨h1, h⟩
          rw [MulChar.map_nonunit χ.1 (mt (ZMod.isUnit_iff_coprime _ _).mp h2), mul_zero]
        · rw [MulChar.map_nonunit χ.1 (mt (ZMod.isUnit_iff_coprime _ _).mp h1), mul_zero, zero_mul]
      rw [Finset.sum_eq_zero fun χ _ => h0 χ, mul_zero]
  · simp only [hgood, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, Nat.cast_zero]

/-- Model lower bound and single-entry character error bound for Lemma 8.1, separated out
to keep `lem_extras` elaboration well below the default heartbeat limit. -/
private lemma lem_extras_model_and_err_bounds
    {γ R₁ C_dir x : ℝ} {B D₀ R₀ m₀ : ℕ} [NeZero B] [NeZero D₀]
    (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hC_dir : 0 < C_dir)
    (hx100 : 100 ≤ x) (hx100_ge : (1000 : ℝ) ≤ x ^ (γ / 100))
    (hR1_le : R₁ ≤ x ^ (γ / 100)) (hlogx_ge2 : 2 ≤ Real.log x) (hlogx_le : Real.log x ≤ x ^ (γ / 50))
    (hB_bd : (B : ℝ) ≤ (Real.log x) ^ R₁) (hD₀_log : Real.log (D₀ : ℝ) ≤ 100 * x ^ (1 / 5 : ℝ))
    (hR₀_ge100 : 100 ≤ R₀) (hlogR₀_le : Real.log (R₀ : ℝ) ≤ x ^ (γ / 2))
    (hm₀_hi : (m₀ : ℝ) ≤ x ^ (γ / 8))
    {J_card PR_card : ℕ} (hJ_pos : 0 < J_card)
    (hJ_log : Real.log (J_card : ℝ) ≤ x ^ (γ / 50))
    (hPR_card_lo : (1 / 4 : ℝ) * (R₀ : ℝ) / Real.log (R₀ : ℝ) ≤ (PR_card : ℝ))
    (P_sm : Finset ℕ) (Forb : ℕ → Finset ℕ)
    (hW_sum_bd : (∑ ℓ ∈ P_sm, ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) ≤ 2 * x ^ (γ / 50))
    (hP_sm_props : ∀ ℓ ∈ P_sm, ℓ.Prime ∧ (ℓ : ℝ) ≤ Real.exp (x ^ (γ / 8)) ∧ 4 * (Forb ℓ).card ≤ ℓ - 1) :
    Real.exp (-(10 * x ^ (γ / 50))) ≤
      ((J_card : ℝ) * (B.totient : ℝ))⁻¹ * ∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) ∧
    ∀ A ∈ P_sm.powerset.filter (fun A => A.card ≤ m₀),
      let Q := Nat.lcm D₀ (B * ∏ ℓ ∈ A, ℓ)
      (2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
        2 * Real.log (Q : ℝ)) / (PR_card : ℝ) ≤
      (8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ)) + 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)) /
        Real.sqrt (R₀ : ℝ) := by
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → x ^ a ≤ x ^ b := fun h => Real.rpow_le_rpow_of_exponent_le hx_ge1 h
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge100
  have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by linarith only [hR100])
  set W_sum : ℝ := ∑ ℓ ∈ P_sm, ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)
  constructor
  · have hprod_ge : Real.exp (-(4 * W_sum)) ≤ ∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)) := by
      have hrew : -(4 * W_sum) = ∑ ℓ ∈ P_sm, -(2 * (2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) := by
        dsimp only [W_sum]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hrew, Real.exp_sum]
      refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun ℓ hℓ => ?_
      have h4 : 4 * (Forb ℓ).card ≤ ℓ - 1 := (hP_sm_props ℓ hℓ).2.2
      have hℓ_pr := (hP_sm_props ℓ hℓ).1
      have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pr.two_le
      have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith only [hℓ2]
      refine exp_neg_two_mul_le_one_sub (by positivity) ?_
      rw [div_le_iff₀ hℓ1_pos]
      have h4R : 4 * ((Forb ℓ).card : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast h4
      rw [Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one] at h4R
      linarith only [h4R]
    have hlogB_le : Real.log (B.totient : ℝ) ≤ x ^ (γ / 50) := by
      have hB_pos : 0 < B := NeZero.pos B
      have hφ_pos : (0 : ℝ) < (B.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hB_pos)
      have hφ_le : (B.totient : ℝ) ≤ (Real.log x) ^ R₁ := (Nat.cast_le.mpr (Nat.totient_le B)).trans hB_bd
      have h1 : Real.log (B.totient : ℝ) ≤ R₁ * Real.log (Real.log x) := by
        calc Real.log (B.totient : ℝ) ≤ Real.log ((Real.log x) ^ R₁) := Real.log_le_log hφ_pos hφ_le
          _ = R₁ * Real.log (Real.log x) := Real.log_rpow (by linarith only [hlogx_ge2]) R₁
      have hll : Real.log (Real.log x) ≤ x ^ (γ / 100) := by
        have hll1 : Real.log (Real.log x) ≤ (γ / 50) * Real.log x := by
          calc Real.log (Real.log x) ≤ Real.log (x ^ (γ / 50)) := Real.log_le_log (by linarith only [hlogx_ge2]) hlogx_le
            _ = (γ / 50) * Real.log x := Real.log_rpow hxpos _
        have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (γ / 200))
        rw [Real.log_rpow hxpos] at h4
        have h4' : (γ / 50) * Real.log x ≤ 4 * x ^ (γ / 200) := by linarith only [h4]
        have h4x : (4 : ℝ) ≤ x ^ (γ / 200) := by
          have h16 : (16 : ℝ) ≤ x ^ (γ / 100) := by linarith only [hx100_ge]
          have hsq : (4 : ℝ) ^ 2 ≤ (x ^ (γ / 200)) ^ 2 := by
            rw [← Real.rpow_natCast (x ^ (γ / 200)) 2, ← Real.rpow_mul hxpos.le,
              show γ / 200 * (2 : ℕ) = γ / 100 by push_cast; ring]
            linarith only [h16]
          exact le_of_sq_le_sq hsq (by positivity)
        calc Real.log (Real.log x) ≤ 4 * x ^ (γ / 200) := hll1.trans h4'
          _ ≤ x ^ (γ / 200) * x ^ (γ / 200) := mul_le_mul_of_nonneg_right h4x (by positivity)
          _ = x ^ (γ / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      calc Real.log (B.totient : ℝ) ≤ R₁ * Real.log (Real.log x) := h1
        _ ≤ x ^ (γ / 100) * x ^ (γ / 100) := mul_le_mul hR1_le hll (Real.log_nonneg (by linarith only [hlogx_ge2])) (by positivity)
        _ = x ^ (γ / 50) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have hJB_inv : Real.exp (-(2 * x ^ (γ / 50))) ≤ ((J_card : ℝ) * (B.totient : ℝ))⁻¹ := by
      have hpos : 0 < (J_card : ℝ) * (B.totient : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hJ_pos) (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos B)))
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hpos, ← Real.exp_log hpos]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (Nat.cast_pos.mpr hJ_pos).ne' (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos B))).ne']
      linarith only [hJ_log, hlogB_le]
    have hW_exp : Real.exp (-(8 * x ^ (γ / 50))) ≤ Real.exp (-(4 * W_sum)) :=
      Real.exp_le_exp.mpr (by linarith only [hW_sum_bd])
    calc Real.exp (-(10 * x ^ (γ / 50)))
        = Real.exp (-(2 * x ^ (γ / 50))) * Real.exp (-(8 * x ^ (γ / 50))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ ((J_card : ℝ) * (B.totient : ℝ))⁻¹ *
            (∏ ℓ ∈ P_sm, (1 - 2 * ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1))) :=
          mul_le_mul hJB_inv (hW_exp.trans hprod_ge) (Real.exp_pos _).le (by positivity)
  · intro A hA Q
    have hA_sub : A ⊆ P_sm := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hA_card : A.card ≤ m₀ := (Finset.mem_filter.mp hA).2
    have hB_pos : 0 < B := NeZero.pos B
    have hD₀_pos : 0 < D₀ := NeZero.pos D₀
    have hPA_pos : 0 < ∏ ℓ ∈ A, ℓ := Finset.prod_pos fun ℓ hℓ => (hP_sm_props ℓ (hA_sub hℓ)).1.pos
    have hQ_pos : 0 < Q := Nat.lcm_pos hD₀_pos (Nat.mul_pos hB_pos hPA_pos)
    have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q from hQ_pos)
    have hlogQ_le : Real.log (Q : ℝ) ≤ 200 * x ^ (1 / 5 : ℝ) := by
      have hQ_le : (Q : ℝ) ≤ (D₀ : ℝ) * (B : ℝ) * ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ) := by
        have hdvd : Q ∣ D₀ * (B * ∏ ℓ ∈ A, ℓ) := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
        have hnat := Nat.le_of_dvd (Nat.mul_pos hD₀_pos (Nat.mul_pos hB_pos hPA_pos)) hdvd
        have hcast : (Q : ℝ) ≤ (D₀ : ℝ) * ((B : ℝ) * ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ)) := by exact_mod_cast hnat
        linarith only [hcast]
      have hlogB : Real.log (B : ℝ) ≤ x ^ (γ / 8) := by
        have h1 : Real.log (B : ℝ) ≤ Real.log ((Real.log x) ^ R₁) := Real.log_le_log (Nat.cast_pos.mpr hB_pos) hB_bd
        rw [Real.log_rpow (by linarith only [hlogx_ge2])] at h1
        have hll : Real.log (Real.log x) ≤ x ^ (γ / 50) :=
          ((Real.log_le_sub_one_of_pos (by linarith only [hlogx_ge2])).trans (by linarith)).trans hlogx_le
        calc Real.log (B : ℝ) ≤ R₁ * Real.log (Real.log x) := h1
          _ ≤ x ^ (γ / 100) * x ^ (γ / 50) := mul_le_mul hR1_le hll (Real.log_nonneg (by linarith only [hlogx_ge2])) (by positivity)
          _ = x ^ (3 * γ / 100) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          _ ≤ x ^ (γ / 8) := hpow_mono (by linarith only [hγ0])
      have hlogPA : Real.log ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ) ≤ x ^ (γ / 4) := by
        rw [Nat.cast_prod, Real.log_prod fun ℓ hℓ => Nat.cast_ne_zero.mpr (hP_sm_props ℓ (hA_sub hℓ)).1.pos.ne']
        calc ∑ ℓ ∈ A, Real.log (ℓ : ℝ) ≤ ∑ _ℓ ∈ A, x ^ (γ / 8) := Finset.sum_le_sum fun ℓ hℓ => by
              have hle : (ℓ : ℝ) ≤ Real.exp (x ^ (γ / 8)) := (hP_sm_props ℓ (hA_sub hℓ)).2.1
              exact (Real.log_le_log (Nat.cast_pos.mpr (hP_sm_props ℓ (hA_sub hℓ)).1.pos) hle).trans_eq (Real.log_exp _)
          _ = (A.card : ℝ) * x ^ (γ / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ x ^ (γ / 8) * x ^ (γ / 8) := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hA_card).trans hm₀_hi) (by positivity)
          _ = x ^ (γ / 4) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      have h1 : Real.log (Q : ℝ) ≤ Real.log (D₀ : ℝ) + Real.log (B : ℝ) + Real.log ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ) := by
        calc Real.log (Q : ℝ) ≤ Real.log ((D₀ : ℝ) * (B : ℝ) * ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ)) :=
              Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQ_le
          _ = Real.log (D₀ : ℝ) + Real.log (B : ℝ) + Real.log ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ) := by
              rw [Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hD₀_pos.ne') (Nat.cast_ne_zero.mpr hB_pos.ne'))
                (Nat.cast_ne_zero.mpr hPA_pos.ne'), Real.log_mul (Nat.cast_ne_zero.mpr hD₀_pos.ne') (Nat.cast_ne_zero.mpr hB_pos.ne')]
      have hx8 : x ^ (γ / 8) ≤ x ^ (1 / 5 : ℝ) := hpow_mono (by linarith only [hγ_small])
      have hx4 : x ^ (γ / 4) ≤ x ^ (1 / 5 : ℝ) := hpow_mono (by linarith only [hγ_small])
      have hx5_pos : (0 : ℝ) < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hxpos _
      linarith only [h1, hD₀_log, hlogB, hlogPA, hx8, hx4, hx5_pos]
    have hlogQR_le : Real.log ((Q : ℝ) * (R₀ : ℝ)) ≤ 300 * x ^ (1 / 5 : ℝ) := by
      rw [Real.log_mul (Nat.cast_pos.mpr hQ_pos).ne' (by positivity)]
      have hx2 : x ^ (γ / 2) ≤ x ^ (1 / 5 : ℝ) := hpow_mono (by linarith only [hγ_small])
      have hx5_pos : (0 : ℝ) < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hxpos _
      linarith only [hlogQ_le, hlogR₀_le, hx2, hx5_pos]
    have hPR_lo' : (1 / 4 : ℝ) * (R₀ : ℝ) / x ^ (γ / 2) ≤ (PR_card : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) hlogR_pos hlogR₀_le).trans hPR_card_lo
    have hnum_le : 2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) +
        2 * Real.log (Q : ℝ) ≤
        2 * C_dir * Real.sqrt (R₀ : ℝ) * (x ^ (γ / 2)) ^ 3 * (300 * x ^ (1 / 5 : ℝ)) + 2 * (200 * x ^ (1 / 5 : ℝ)) := by
      have hlogQR_nn : 0 ≤ Real.log ((Q : ℝ) * (R₀ : ℝ)) := Real.log_nonneg (by nlinarith only [hQ_ge1, hR100])
      have h1 : (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) ≤ (x ^ (γ / 2)) ^ 3 * (300 * x ^ (1 / 5 : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ hlogR_pos.le hlogR₀_le 3) hlogQR_le hlogQR_nn (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_dir * Real.sqrt (R₀ : ℝ))
      linarith only [h2, hlogQ_le]
    have hR₀_sqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (R₀ : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by linarith only [hR100] : (1 : ℝ) ≤ (R₀ : ℝ))
    have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
    have hsq_R₀ : Real.sqrt (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) = (R₀ : ℝ) := Real.mul_self_sqrt hR₀_pos.le
    calc (2 * C_dir * Real.sqrt (R₀ : ℝ) * (Real.log (R₀ : ℝ)) ^ 3 * Real.log ((Q : ℝ) * (R₀ : ℝ)) + 2 * Real.log (Q : ℝ)) /
            (PR_card : ℝ)
        ≤ (2 * C_dir * Real.sqrt (R₀ : ℝ) * (x ^ (γ / 2)) ^ 3 * (300 * x ^ (1 / 5 : ℝ)) + 2 * (200 * x ^ (1 / 5 : ℝ))) /
            ((1 / 4 : ℝ) * (R₀ : ℝ) / x ^ (γ / 2)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hPR_lo'
      _ = (8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ))) / Real.sqrt (R₀ : ℝ) +
            (1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)) / (R₀ : ℝ) := by
          have hs_ne : Real.sqrt (R₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hR₀_pos).ne'
          have hR_ne : (R₀ : ℝ) ≠ 0 := hR₀_pos.ne'
          have hx2_ne : x ^ (γ / 2) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
          have hR_div_s : (R₀ : ℝ) / Real.sqrt (R₀ : ℝ) = Real.sqrt (R₀ : ℝ) := by rw [div_eq_iff hs_ne, hsq_R₀]
          rw [div_eq_iff (by positivity : (1 / 4 : ℝ) * (R₀ : ℝ) / x ^ (γ / 2) ≠ 0)]
          calc 2 * C_dir * Real.sqrt (R₀ : ℝ) * (x ^ (γ / 2)) ^ 3 * (300 * x ^ (1 / 5 : ℝ)) +
                2 * (200 * x ^ (1 / 5 : ℝ))
              = 2 * C_dir * ((R₀ : ℝ) / Real.sqrt (R₀ : ℝ)) * (x ^ (γ / 2)) ^ 3 * (300 * x ^ (1 / 5 : ℝ)) +
                2 * (200 * x ^ (1 / 5 : ℝ)) := by rw [hR_div_s]
            _ = ((8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ))) / Real.sqrt (R₀ : ℝ) +
                  (1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)) / (R₀ : ℝ)) *
                  ((1 / 4 : ℝ) * (R₀ : ℝ) / x ^ (γ / 2)) := by
                field_simp [hs_ne, hR_ne, hx2_ne]; ring
      _ ≤ (8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ))) / Real.sqrt (R₀ : ℝ) +
            (1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)) / Real.sqrt (R₀ : ℝ) := by
          refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hR₀_pos) ?_)
          calc Real.sqrt (R₀ : ℝ) = Real.sqrt (R₀ : ℝ) * 1 := (mul_one _).symm
            _ ≤ Real.sqrt (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) := mul_le_mul_of_nonneg_left hR₀_sqrt_ge1 (Real.sqrt_nonneg _)
            _ = (R₀ : ℝ) := hsq_R₀
      _ = _ := (add_div _ _ _).symm

/-- **Lemma 8.1 (`lem_extras`)**:
Given `γ ∈ (0, 1/1000)`, `R₁ ≥ 2`, and sufficiently large `x`, for any `B, D₀ > 0` with
`30 ∣ B`, `B ∣ D₀`, `B ≤ (log x)^R₁`, `log D₀ ≤ 100 x^(1/5)`, subgroup `J ≤ DirichletCharacter ℂ D₀`
containing all lifts from `B` with `log |J| ≤ x^(γ/50)`, sign assignment `σ : ℕ → Bool`,
reference prime set `v₀` in `((x+1)/2, x]` with `|v₀| ≤ x^(25γ)`, unit classes `a₁, a₂ mod B`,
and `y_* : (ZMod D₀)ˣ` lifting `a₁ a₂ mod B`, there exist distinct primes `r₁, r₂ ∈ (R₀/2, R₀]`
(where `R₀ = 2 ⌊exp(x^(γ/2)) / 2⌋₊`) satisfying all six conclusions of Lemma 8.1! -/
theorem lem_extras
    (hDir : HasDirichletCharBound) (hPM : HasPNTAndMertens)
    {γ R₁ : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 1000) (hR₁ : 2 ≤ R₁) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let R₀ : ℕ := 2 * ⌊Real.exp (x ^ (γ / 2)) / 2⌋₊
        let z₀ : ℝ := Real.exp (x ^ (γ / 8))
        ∀ (B D₀ : ℕ) [NeZero B] [NeZero D₀],
          30 ∣ B → ∀ (hB_D₀ : B ∣ D₀),
          (B : ℝ) ≤ (Real.log x) ^ R₁ →
          Real.log (D₀ : ℝ) ≤ 100 * x ^ (1 / 5 : ℝ) →
          ∀ (J : Subgroup (DirichletCharacter ℂ D₀)),
            (∀ η : DirichletCharacter ℂ B, η.changeLevel hB_D₀ ∈ J) →
            Real.log (Fintype.card J : ℝ) ≤ x ^ (γ / 50) →
            ∀ (σ : ℕ → Bool) (v₀ : Finset ℕ),
              (∀ f ∈ v₀, f.Prime ∧ (x + 1) / 2 < (f : ℝ) ∧ (f : ℝ) ≤ x) →
              (v₀.card : ℝ) ≤ x ^ (25 * γ) →
              ∀ (a₁ a₂ : ℕ), Nat.Coprime a₁ B → Nat.Coprime a₂ B →
                ∀ (y_star : (ZMod D₀)ˣ),
                  ZMod.castHom hB_D₀ (ZMod B) (y_star : ZMod D₀) = (a₁ : ZMod B) * (a₂ : ZMod B) →
                  ∃ r₁ r₂ : ℕ,
                    r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
                    (R₀ : ℝ) / 2 < (r₁ : ℝ) ∧ r₁ ≤ R₀ ∧
                    (R₀ : ℝ) / 2 < (r₂ : ℝ) ∧ r₂ ≤ R₀ ∧
                    r₁ ≡ a₁ [MOD B] ∧ r₂ ≡ a₂ [MOD B] ∧
                    Nat.Coprime r₁ D₀ ∧ Nat.Coprime r₂ D₀ ∧
                    (∀ χ ∈ J, χ ((r₁ * r₂ : ℕ) : ZMod D₀) = χ (y_star : ZMod D₀)) ∧
                    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ B.primeFactors → (ℓ : ℝ) ≤ z₀ →
                      (ℓ ∈ v₀ → ¬ ℓ ∣ r₁ - 1 ∧ ¬ ℓ ∣ r₁ + 1 ∧ ¬ ℓ ∣ r₂ - 1 ∧ ¬ ℓ ∣ r₂ + 1) ∧
                      (ℓ ∉ v₀ →
                        (σ ℓ = true → ¬ ℓ ∣ r₁ + 1 ∧ ¬ ℓ ∣ r₂ + 1) ∧
                        (σ ℓ = false → ¬ ℓ ∣ r₁ - 1 ∧ ¬ ℓ ∣ r₂ - 1))) ∧
                    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ B.primeFactors →
                      ¬ (ℓ ∣ r₁ - 1 ∧ ℓ ∣ r₂ + 1) ∧ ¬ (ℓ ∣ r₁ + 1 ∧ ℓ ∣ r₂ - 1)) := by
  obtain ⟨C_dir, hC_dir, hDir_bd⟩ := hDir
  obtain ⟨_, ⟨cM, C₂, hC₂, hMert⟩, _, hPNT⟩ := hPM
  obtain ⟨x_pnt, hx_pnt, hPNT_eps⟩ := hPNT (1 / 10 : ℝ) (by norm_num)
  let K_thr : ℝ := max (max (1000 + |cM| + C₂ + C_dir) (Real.log (max 100 x_pnt) + 100))
    (max ((1600 / γ) ^ 2 + 100) ((R₁ + 100) * (100 / γ)))
  let x₀ : ℝ := max 100 (K_thr ^ (100 / γ))
  refine ⟨x₀, le_max_left _ _, ?_⟩
  intro x hx R₀ z₀ B D₀ _ _ h30B hB_D₀ hB_bd hD₀_log J hJ_B hJ_log σ v₀ hv₀ hv₀_card a₁ a₂ ha₁ ha₂ y_star hy_B
  set P_R := ((Finset.range (R₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (R₀ : ℝ) / 2 < (p : ℝ))
  set P_sm : Finset ℕ := ((Finset.range (⌊z₀⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ℓ ∉ B.primeFactors)
  set Forb : ℕ → Finset ℕ := fun ℓ => if ℓ ∈ v₀ then {1, ℓ - 1} else if σ ℓ then {ℓ - 1} else {1}
  set m₀ : ℕ := ⌊x ^ (γ / 8)⌋₊
  set W_sum : ℝ := ∑ ℓ ∈ P_sm, ((Forb ℓ).card : ℝ) / ((ℓ : ℝ) - 1)
  obtain ⟨hx100, hx100_ge, hC_le, hR1_le, hlogx_ge2, hlogx_le, hR₀_even, hR₀_lo, hR₀_ge100,
      hlogR₀_le, hPR_card_lo, hPR_pos, hm₀_ge1, hm₀_lo, hm₀_hi, hz₀_ge3, hB_le_R₀2, hW_nn,
      hW_sum_bd, hPsm_le, hP_sm_props⟩ :=
    lem_extras_setup hγ0 hγ_small hR₁ hC₂ hC_dir hMert hPNT_eps hx h30B hB_bd σ v₀ hv₀ hv₀_card
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → x ^ a ≤ x ^ b := fun h => Real.rpow_le_rpow_of_exponent_le hx_ge1 h
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge100
  have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by linarith only [hR100])
  -- Extract all 5 analytic tail bounds from helper `lem_extras_tail_arith`!
  obtain ⟨htail_exp, hchar_exp, hDiag_inv_le, hOpp_num_le, h6exp_le⟩ :=
    lem_extras_tail_arith hγ0 hγ_small hC_dir hx100 hx100_ge hC_le hlogx_le hR₀_lo hR₀_ge100
      hlogR₀_le hPR_card_lo hPR_pos hm₀_ge1 hm₀_lo hm₀_hi hW_nn hW_sum_bd hPsm_le
  -- Step 1: Lower bound Prob_mod via unit_model_lower_bound!
  set M_mod := Nat.lcm D₀ (∏ ℓ ∈ P_sm, ℓ)
  haveI : NeZero M_mod := ⟨(Nat.lcm_pos (NeZero.pos D₀)
    (Finset.prod_pos fun ℓ hℓ => (hP_sm_props ℓ hℓ).1.pos)).ne'⟩
  obtain ⟨hProb_char_id, hProb_lo_raw⟩ :=
    unit_model_lower_bound hB_D₀ P_sm Forb
      (fun ℓ hℓ => ⟨(hP_sm_props ℓ hℓ).1, (hP_sm_props ℓ hℓ).2.1, by
        have h4 : 4 * (Forb ℓ).card ≤ ℓ - 1 := (hP_sm_props ℓ hℓ).2.2.2.2.2.2.1; omega⟩)
      J hJ_B a₁ a₂ ha₁ ha₂ y_star hy_B
  set Prob_mod : ℝ :=
    ((Fintype.card (ZMod M_mod)ˣ : ℝ) ^ 2)⁻¹ *
      ((Finset.univ.filter (fun uv : (ZMod M_mod)ˣ × (ZMod M_mod)ˣ =>
        (∀ χ ∈ J, χ ((((uv.1 * uv.2 : (ZMod M_mod)ˣ) : ZMod M_mod).val : ZMod D₀)) =
          χ (y_star : ZMod D₀)) ∧
        goodEntry B P_sm Forb a₁ (uv.1 : ZMod M_mod).val ∧
        goodEntry B P_sm Forb a₂ (uv.2 : ZMod M_mod).val)).card : ℝ)
  obtain ⟨hProb_prod_ge, hE_bd⟩ :=
    lem_extras_model_and_err_bounds hγ0 hγ_small hC_dir hx100 hx100_ge hR1_le hlogx_ge2 hlogx_le
      hB_bd hD₀_log hR₀_ge100 hlogR₀_le hm₀_hi Fintype.card_pos hJ_log hPR_card_lo P_sm Forb hW_sum_bd
      (fun ℓ hℓ => ⟨(hP_sm_props ℓ hℓ).1, (hP_sm_props ℓ hℓ).2.2.2.1, (hP_sm_props ℓ hℓ).2.2.2.2.2.2.1⟩)
  have hProb_mod_ge : Real.exp (-(10 * x ^ (γ / 50))) ≤ Prob_mod := hProb_prod_ge.trans hProb_lo_raw
  -- Step 2: Uniform bound ‖μ_pr(χ, a) - μ_mod(χ, a)‖ ≤ 3 * exp(-x^(γ/8)/2) via single_entry_mean_diff!
  let E_single : ℝ :=
    (8 * C_dir * (x ^ (γ / 2)) ^ 4 * (300 * x ^ (1 / 5 : ℝ)) + 1600 * x ^ (1 / 5 : ℝ) * x ^ (γ / 2)) /
      Real.sqrt (R₀ : ℝ)
  have hE_nn : 0 ≤ E_single := by dsimp only [E_single]; positivity
  -- Define μ_pr and μ_mod and get uniform ‖μ_pr - μ_mod‖ ≤ 3 * exp(-x^(γ/8)/2)!
  let μ_pr (χ : DirichletCharacter ℂ D₀) (a : ℕ) : ℂ :=
    ((P_R.card : ℝ) : ℂ)⁻¹ * ∑ p ∈ P_R, if goodEntry B P_sm Forb a p then χ (p : ZMod D₀) else 0
  let μ_mod (χ : DirichletCharacter ℂ D₀) (a : ℕ) : ℂ :=
    ((Fintype.card (ZMod M_mod)ˣ : ℝ) : ℂ)⁻¹ *
      ∑ u : (ZMod M_mod)ˣ, if goodEntry B P_sm Forb a (u : ZMod M_mod).val
        then χ ((u : ZMod M_mod).val : ZMod D₀) else 0
  have hμ_diff : ∀ (χ : DirichletCharacter ℂ D₀) (a : ℕ), Nat.Coprime a B →
      ‖μ_pr χ a - μ_mod χ a‖ ≤ 3 * Real.exp (-(x ^ (γ / 8) / 2)) := fun χ a ha => by
    have h1 := single_entry_mean_diff hC_dir hDir_bd hR₀_ge100 hR₀_even hm₀_ge1 hB_D₀ ha P_sm Forb
      (fun ℓ hℓ => ⟨(hP_sm_props ℓ hℓ).1, (hP_sm_props ℓ hℓ).2.1, (hP_sm_props ℓ hℓ).2.2.2.2.1,
        (hP_sm_props ℓ hℓ).2.2.2.2.2.1, (hP_sm_props ℓ hℓ).2.2.2.2.2.2.2⟩)
      hB_le_R₀2 hPR_pos hE_nn hE_bd χ
    linarith only [h1, htail_exp, hchar_exp]
  have hμ_pr_le1 : ∀ χ a, ‖μ_pr χ a‖ ≤ 1 := fun χ a => by
    dsimp only [μ_pr]
    have hPR_R : (0 : ℝ) < (P_R.card : ℝ) := Nat.cast_pos.mpr hPR_pos
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hPR_R.le]
    calc (P_R.card : ℝ)⁻¹ * ‖∑ p ∈ P_R, _‖
        ≤ (P_R.card : ℝ)⁻¹ * ∑ _p ∈ P_R, (1 : ℝ) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
            split_ifs
            · by_cases hu : IsUnit (p : ZMod D₀)
              · rw [dirichlet_norm_eq_one_of_isUnit χ hu]
              · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
            · rw [norm_zero]; norm_num)) (inv_nonneg.mpr hPR_R.le)
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hPR_R.ne']
  have hμ_mod_le1 : ∀ χ a, ‖μ_mod χ a‖ ≤ 1 := fun χ a => by
    dsimp only [μ_mod]
    have hφ_R : (0 : ℝ) < (Fintype.card (ZMod M_mod)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφ_R.le]
    calc (Fintype.card (ZMod M_mod)ˣ : ℝ)⁻¹ * ‖∑ u : (ZMod M_mod)ˣ, _‖
        ≤ (Fintype.card (ZMod M_mod)ˣ : ℝ)⁻¹ * ∑ _u : (ZMod M_mod)ˣ, (1 : ℝ) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
            split_ifs
            · by_cases hu : IsUnit ((u : ZMod M_mod).val : ZMod D₀)
              · rw [dirichlet_norm_eq_one_of_isUnit χ hu]
              · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
            · rw [norm_zero]; norm_num)) (inv_nonneg.mpr hφ_R.le)
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hφ_R.ne']
  -- Step 3: Compare Prob_pr with Prob_mod via character averages over J!
  set GoodPairs : Finset (ℕ × ℕ) := (P_R ×ˢ P_R).filter (fun rr =>
    Nat.Coprime rr.1 D₀ ∧ Nat.Coprime rr.2 D₀ ∧
    (∀ χ ∈ J, χ ((rr.1 * rr.2 : ℕ) : ZMod D₀) = χ (y_star : ZMod D₀)) ∧
    goodEntry B P_sm Forb a₁ rr.1 ∧ goodEntry B P_sm Forb a₂ rr.2)
  set Prob_pr : ℝ := ((P_R.card : ℝ) ^ 2)⁻¹ * (GoodPairs.card : ℝ)
  have hProb_pr_char : (Prob_pr : ℂ) = ((Fintype.card J : ℝ) : ℂ)⁻¹ *
      ∑ χ : J, (χ.1 (y_star : ZMod D₀))⁻¹ * μ_pr χ.1 a₁ * μ_pr χ.1 a₂ :=
    lem_extras_prime_pair_char_id P_R P_sm Forb J a₁ a₂ y_star
  have hProb_diff : |Prob_pr - Prob_mod| ≤ 6 * Real.exp (-(x ^ (γ / 8) / 2)) := by
    have hnorm : |Prob_pr - Prob_mod| = ‖(Prob_pr : ℂ) - (Prob_mod : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hProb_pr_char, hProb_char_id, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hterm : ∀ χ : J,
        ‖(χ.1 (y_star : ZMod D₀))⁻¹ * μ_pr χ.1 a₁ * μ_pr χ.1 a₂ -
         (χ.1 (y_star : ZMod D₀))⁻¹ * μ_mod χ.1 a₁ * μ_mod χ.1 a₂‖ ≤
        6 * Real.exp (-(x ^ (γ / 8) / 2)) := fun χ => by
      have hrew : (χ.1 (y_star : ZMod D₀))⁻¹ * μ_pr χ.1 a₁ * μ_pr χ.1 a₂ -
          (χ.1 (y_star : ZMod D₀))⁻¹ * μ_mod χ.1 a₁ * μ_mod χ.1 a₂ =
          (χ.1 (y_star : ZMod D₀))⁻¹ *
            ((μ_pr χ.1 a₁ - μ_mod χ.1 a₁) * μ_pr χ.1 a₂ + μ_mod χ.1 a₁ * (μ_pr χ.1 a₂ - μ_mod χ.1 a₂)) := by ring
      rw [hrew, norm_mul, norm_inv, dirichlet_norm_eq_one_of_isUnit χ.1 y_star.isUnit, inv_one, one_mul]
      calc ‖(μ_pr χ.1 a₁ - μ_mod χ.1 a₁) * μ_pr χ.1 a₂ + μ_mod χ.1 a₁ * (μ_pr χ.1 a₂ - μ_mod χ.1 a₂)‖
          ≤ ‖μ_pr χ.1 a₁ - μ_mod χ.1 a₁‖ * ‖μ_pr χ.1 a₂‖ + ‖μ_mod χ.1 a₁‖ * ‖μ_pr χ.1 a₂ - μ_mod χ.1 a₂‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ ‖μ_pr χ.1 a₁ - μ_mod χ.1 a₁‖ * 1 + 1 * ‖μ_pr χ.1 a₂ - μ_mod χ.1 a₂‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hμ_pr_le1 χ.1 a₂) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hμ_mod_le1 χ.1 a₁) (norm_nonneg _))
        _ ≤ 3 * Real.exp (-(x ^ (γ / 8) / 2)) + 3 * Real.exp (-(x ^ (γ / 8) / 2)) := by
            rw [mul_one, one_mul]; exact add_le_add (hμ_diff χ.1 a₁ ha₁) (hμ_diff χ.1 a₂ ha₂)
        _ = 6 * Real.exp (-(x ^ (γ / 8) / 2)) := by ring
    calc (Fintype.card J : ℝ)⁻¹ * ‖∑ χ : J, _‖
        ≤ (Fintype.card J : ℝ)⁻¹ * ∑ _χ : J, (6 * Real.exp (-(x ^ (γ / 8) / 2))) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hterm χ)) (inv_nonneg.mpr hJ_pos.le)
      _ = 6 * Real.exp (-(x ^ (γ / 8) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hJ_pos.ne', one_mul]
  -- Step 4: Subtract diagonal (r₁ = r₂) and opposite-sign pairs above z₀!
  set Diag : Finset (ℕ × ℕ) := (P_R ×ˢ P_R).filter (fun rr => rr.1 = rr.2)
  set Opp : Finset (ℕ × ℕ) := (P_R ×ˢ P_R).filter (fun rr =>
    ∃ ℓ : ℕ, ℓ.Prime ∧ z₀ < (ℓ : ℝ) ∧ ((ℓ ∣ rr.1 - 1 ∧ ℓ ∣ rr.2 + 1) ∨ (ℓ ∣ rr.1 + 1 ∧ ℓ ∣ rr.2 - 1)))
  have hDiag_le : ((Diag.card : ℝ)) / (P_R.card : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by
    have hD_card : Diag.card ≤ P_R.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun rr hrr => (Finset.mem_product.mp (Finset.mem_filter.mp hrr).1).1) ?_
      intro a ha b hb hEq
      have hae := (Finset.mem_filter.mp ha).2
      have hbe := (Finset.mem_filter.mp hb).2
      exact Prod.ext hEq (hae.symm.trans (hEq.trans hbe))
    have hPR_R : (0 : ℝ) < (P_R.card : ℝ) := Nat.cast_pos.mpr hPR_pos
    have h1 : (Diag.card : ℝ) / (P_R.card : ℝ) ^ 2 ≤ 1 / (P_R.card : ℝ) := by
      rw [sq, div_le_div_iff₀ (mul_pos hPR_R hPR_R) hPR_R, one_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD_card) hPR_R.le
    exact h1.trans hDiag_inv_le
  have hOpp_le : ((Opp.card : ℝ)) / (P_R.card : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) :=
    (div_le_div_of_nonneg_right (large_opposite_sign_pairs_le hR₀_ge100 (by linarith only [hz₀_ge3]))
      (sq_nonneg (P_R.card : ℝ))).trans hOpp_num_le
  -- Therefore GoodPairs \ (Diag ∪ Opp) is nonempty!
  have hGood_gt : (Diag ∪ Opp).card < GoodPairs.card := by
    have hProb_pr_ge : (3 / 4 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) ≤ Prob_pr := by
      have h1 := (abs_le.mp hProb_diff).1
      linarith only [h1, hProb_mod_ge, h6exp_le]
    have hBad_frac : (((Diag ∪ Opp).card : ℝ)) / (P_R.card : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (-(10 * x ^ (γ / 50))) := by
      have hu : ((Diag ∪ Opp).card : ℝ) ≤ (Diag.card : ℝ) + (Opp.card : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_union_le Diag Opp)).trans_eq (Nat.cast_add _ _)
      calc ((Diag ∪ Opp).card : ℝ) / (P_R.card : ℝ) ^ 2
          ≤ ((Diag.card : ℝ) + (Opp.card : ℝ)) / (P_R.card : ℝ) ^ 2 := div_le_div_of_nonneg_right hu (sq_nonneg _)
        _ = (Diag.card : ℝ) / (P_R.card : ℝ) ^ 2 + (Opp.card : ℝ) / (P_R.card : ℝ) ^ 2 := add_div _ _ _
        _ ≤ _ := by linarith only [hDiag_le, hOpp_le]
    have hlt_frac : ((Diag ∪ Opp).card : ℝ) / (P_R.card : ℝ) ^ 2 < (GoodPairs.card : ℝ) / (P_R.card : ℝ) ^ 2 := by
      have hexp_pos : 0 < Real.exp (-(10 * x ^ (γ / 50))) := Real.exp_pos _
      have hrew : Prob_pr = (GoodPairs.card : ℝ) / (P_R.card : ℝ) ^ 2 := by dsimp only [Prob_pr]; rw [inv_mul_eq_div]
      linarith only [hBad_frac, hProb_pr_ge, hrew, hexp_pos]
    have hPR_sq_pos : (0 : ℝ) < (P_R.card : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hPR_pos) 2
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hPR_sq_pos).mp hlt_frac)
  have hne : (GoodPairs \ (Diag ∪ Opp)).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.card_sdiff_add_card_inter GoodPairs (Diag ∪ Opp)
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodPairs) (s₂ := Diag ∪ Opp))
    omega
  obtain ⟨⟨r₁, r₂⟩, hmem⟩ := hne
  obtain ⟨hG, hnotB⟩ := Finset.mem_sdiff.mp hmem
  obtain ⟨hprod, hcop1, hcop2, hJeq, hg1, hg2⟩ := Finset.mem_filter.mp hG
  obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hprod
  have hr1_pr : r₁.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2
  have hr2_pr : r₂.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
  have hr1_gt : (R₀ : ℝ) / 2 < (r₁ : ℝ) := (Finset.mem_filter.mp hr1).2
  have hr2_gt : (R₀ : ℝ) / 2 < (r₂ : ℝ) := (Finset.mem_filter.mp hr2).2
  have hr1_le : r₁ ≤ R₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).1; omega
  have hr2_le : r₂ ≤ R₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).1; omega
  have hr_ne : r₁ ≠ r₂ := fun hEq => hnotB (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hprod, hEq⟩))
  -- Translate avoidance of Forb ℓ to non-divisibility of r_i ± 1!
  have hforb_small : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ B.primeFactors → (ℓ : ℝ) ≤ z₀ →
      (ℓ ∈ v₀ → ¬ ℓ ∣ r₁ - 1 ∧ ¬ ℓ ∣ r₁ + 1 ∧ ¬ ℓ ∣ r₂ - 1 ∧ ¬ ℓ ∣ r₂ + 1) ∧
      (ℓ ∉ v₀ →
        (σ ℓ = true → ¬ ℓ ∣ r₁ + 1 ∧ ¬ ℓ ∣ r₂ + 1) ∧
        (σ ℓ = false → ¬ ℓ ∣ r₁ - 1 ∧ ¬ ℓ ∣ r₂ - 1)) := by
    intro ℓ hℓ_pr hℓB hℓz
    have hℓ_mem : ℓ ∈ P_sm := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hℓz)), hℓ_pr⟩, hℓB⟩
    have hnf1 : r₁ % ℓ ∉ Forb ℓ := hg1.2 ℓ hℓ_mem
    have hnf2 : r₂ % ℓ ∉ Forb ℓ := hg2.2 ℓ hℓ_mem
    have hℓ2 : 2 ≤ ℓ := hℓ_pr.two_le
    have hdvd_m : ∀ r : ℕ, 1 ≤ r → ℓ ∣ r - 1 → r % ℓ = 1 := fun r hr hd => by
      obtain ⟨k, hk⟩ := hd
      have hr_eq : r = 1 + ℓ * k := by omega
      rw [hr_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ_pr.one_lt]
    have hdvd_p : ∀ r : ℕ, ℓ ∣ r + 1 → r % ℓ = ℓ - 1 := fun r hd => by
      obtain ⟨k, hk⟩ := hd
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
      have hr_eq : r = (ℓ - 1) + ℓ * (k - 1) := by
        have : ℓ * k = ℓ * (k - 1) + ℓ := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hk_pos]
        omega
      rw [hr_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    constructor
    · intro hv
      simp only [Forb, if_pos hv, Finset.mem_insert, Finset.mem_singleton, not_or] at hnf1 hnf2
      exact ⟨fun h => hnf1.1 (hdvd_m r₁ hr1_pr.one_lt.le h), fun h => hnf1.2 (hdvd_p r₁ h),
        fun h => hnf2.1 (hdvd_m r₂ hr2_pr.one_lt.le h), fun h => hnf2.2 (hdvd_p r₂ h)⟩
    · intro hnv
      constructor
      · intro hst
        simp only [Forb, if_neg hnv, if_pos hst, Finset.mem_singleton] at hnf1 hnf2
        exact ⟨fun h => hnf1 (hdvd_p r₁ h), fun h => hnf2 (hdvd_p r₂ h)⟩
      · intro hsf
        simp only [Forb, if_neg hnv, hsf, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hnf1 hnf2
        exact ⟨fun h => hnf1 (hdvd_m r₁ hr1_pr.one_lt.le h), fun h => hnf2 (hdvd_m r₂ hr2_pr.one_lt.le h)⟩
  have hno_opp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ B.primeFactors →
      ¬ (ℓ ∣ r₁ - 1 ∧ ℓ ∣ r₂ + 1) ∧ ¬ (ℓ ∣ r₁ + 1 ∧ ℓ ∣ r₂ - 1) := by
    intro ℓ hℓ_pr hℓB
    by_cases hℓz : (ℓ : ℝ) ≤ z₀
    · have hfs := hforb_small ℓ hℓ_pr hℓB hℓz
      by_cases hv : ℓ ∈ v₀
      · have h := hfs.1 hv; exact ⟨fun hc => h.1 hc.1, fun hc => h.2.1 hc.1⟩
      · cases hσ : σ ℓ
        · have h := (hfs.2 hv).2 hσ; exact ⟨fun hc => h.1 hc.1, fun hc => h.2 hc.2⟩
        · have h := (hfs.2 hv).1 hσ; exact ⟨fun hc => h.2 hc.2, fun hc => h.1 hc.1⟩
    · push Not at hℓz
      exact ⟨fun hc => hnotB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hprod, ℓ, hℓ_pr, hℓz, Or.inl hc⟩)),
        fun hc => hnotB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hprod, ℓ, hℓ_pr, hℓz, Or.inr hc⟩))⟩
  exact ⟨r₁, r₂, hr1_pr, hr2_pr, hr_ne, hr1_gt, hr1_le, hr2_gt, hr2_le, hg1.1, hg2.1,
    hcop1, hcop2, hJeq, hforb_small, hno_opp⟩

/-! ### Part 3: Section 8.3 — Auxiliary prime `p₀`, modulus `M`, and Proposition 2.2 -/

/-- Prime count in a single reduced residue class `c mod q_A` inside `(P₀ / 2, P₀]`,
specialized from `char_class_prime_vs_model_diff` with `D₀ = 1` and `χ = 1`. -/
private lemma unit_class_prime_frac_diff
    {C_dir : ℝ} (hC_dir : 0 < C_dir)
    (hDir_bd : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod m)‖ ≤
        C_dir * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m : ℝ) * x))
    {P₀ q_A c : ℕ} [NeZero q_A]
    (hP₀ : 100 ≤ P₀) (hP₀_even : Even P₀)
    (hc : Nat.Coprime c q_A)
    (hq_lt : (q_A : ℝ) ≤ (P₀ : ℝ) / 2)
    (hP_pos : 0 < (((Finset.range (P₀ + 1)).filter Nat.Prime).filter
      (fun (p : ℕ) => (P₀ : ℝ) / 2 < (p : ℝ))).card) :
    let P_0 := ((Finset.range (P₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (P₀ : ℝ) / 2 < (p : ℝ))
    |((P_0.filter (fun p => p ≡ c [MOD q_A])).card : ℝ) / (P_0.card : ℝ) - (q_A.totient : ℝ)⁻¹| ≤
      (2 * C_dir * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 3 * Real.log ((q_A : ℝ) * (P₀ : ℝ)) +
        2 * Real.log (q_A : ℝ)) / (P_0.card : ℝ) := by
  intro P_0
  have hP_cop : ∀ p ∈ P_0, Nat.Coprime p q_A := fun p hp => by
    have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hgt : (P₀ : ℝ) / 2 < (p : ℝ) := (Finset.mem_filter.mp hp).2
    refine hpr.coprime_iff_not_dvd.mpr fun hd => ?_
    have hle : (p : ℝ) ≤ (q_A : ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q_A) hd
    linarith only [hgt, hle, hq_lt]
  have hdiff := char_class_prime_vs_model_diff (D₀ := 1) (M_mod := q_A) hC_dir hDir_bd
    hP₀ hP₀_even (one_dvd q_A) dvd_rfl hc hP_pos hP_cop (1 : DirichletCharacter ℂ 1)
  rw [Nat.lcm_one_left] at hdiff
  have h1_apply : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := fun n => by
    have hu : IsUnit (n : ZMod 1) := by
      rw [Subsingleton.elim (n : ZMod 1) 1]; exact isUnit_one
    exact MulChar.one_apply hu
  have hlhs_eq :
      ((P_0.card : ℝ) : ℂ)⁻¹ * (∑ p ∈ P_0, if p ≡ c [MOD q_A] then (1 : DirichletCharacter ℂ 1) (p : ZMod 1) else 0) =
      ((((P_0.filter (fun p => p ≡ c [MOD q_A])).card : ℝ) / (P_0.card : ℝ) : ℝ) : ℂ) := by
    simp_rw [h1_apply]
    simp only [Finset.sum_boole, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hrhs_eq :
      ((Fintype.card (ZMod q_A)ˣ : ℝ) : ℂ)⁻¹ *
        (∑ u : (ZMod q_A)ˣ, if (u : ZMod q_A).val ≡ c [MOD q_A]
          then (1 : DirichletCharacter ℂ 1) ((u : ZMod q_A).val : ZMod 1) else 0) =
      (((q_A.totient : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp_rw [h1_apply]
    let u₀ : (ZMod q_A)ˣ := ZMod.unitOfCoprime c hc
    have hsum1 : (∑ u : (ZMod q_A)ˣ, if (u : ZMod q_A).val ≡ c [MOD q_A] then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single u₀]
      · rw [if_pos]
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
      · intro u _ hu
        rw [if_neg]; intro hmod
        apply hu
        apply Units.ext
        rw [← ZMod.natCast_zmod_val (u : ZMod q_A), (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod,
          ZMod.coe_unitOfCoprime]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    rw [hsum1, mul_one, ZMod.card_units_eq_totient, Complex.ofReal_inv]
  dsimp only at hdiff
  rw [hlhs_eq, hrhs_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
  exact hdiff

/-- **Section 8.3 auxiliary prime selection (`choose_auxiliary_prime`)**:
Given `D_aux > 0`, unit class `c_aux mod D_aux`, lower threshold `R₀ ≥ 100`, `x ≥ 100`,
and a set `v₀` of primes `f ∈ ((x + 1)/2, x]` coprime to `D_aux` with `|v₀| ≤ x / 16`,
there exists a prime `p₀ > R₀` with `p₀ ≡ c_aux [MOD D_aux]`, avoiding `±1 mod f` for every
`f ∈ v₀`, and satisfying `log p₀ ≤ 16 * log (max (max 1000 x_pnt) ((C_dir + 100) * D_aux * R₀ * x))`. -/
theorem choose_auxiliary_prime
    (hDir : HasDirichletCharBound) (hPM : HasPNTAndMertens) :
    ∃ K_aux : ℝ, 1000 ≤ K_aux ∧
      ∀ (D_aux c_aux R₀ : ℕ) (x : ℝ) (v₀ : Finset ℕ),
        0 < D_aux → Nat.Coprime c_aux D_aux → 100 ≤ R₀ → 100 ≤ x →
        (∀ f ∈ v₀, f.Prime ∧ (x + 1) / 2 < (f : ℝ) ∧ (f : ℝ) ≤ x ∧ Nat.Coprime f D_aux) →
        (v₀.card : ℝ) ≤ x / 16 →
        ∃ p₀ : ℕ,
          p₀.Prime ∧ R₀ < p₀ ∧ p₀ ≡ c_aux [MOD D_aux] ∧
          (∀ f ∈ v₀, ¬ f ∣ p₀ - 1 ∧ ¬ f ∣ p₀ + 1) ∧
          Real.log (p₀ : ℝ) ≤ 16 * Real.log (K_aux * (D_aux : ℝ) * (R₀ : ℝ) * x) := by
  obtain ⟨C_dir, hC_dir, hDir_bd⟩ := hDir
  obtain ⟨_, _, _, hPNT⟩ := hPM
  obtain ⟨x_pnt, hx_pnt, hPNT_eps⟩ := hPNT (1 / 10 : ℝ) (by norm_num)
  let K_aux : ℝ := max (max 1000 x_pnt) (C_dir + 100)
  have hK1000 : 1000 ≤ K_aux := (le_max_left _ _).trans (le_max_left _ _)
  have hK_pnt : x_pnt ≤ K_aux := (le_max_right _ _).trans (le_max_left _ _)
  have hK_dir : C_dir + 100 ≤ K_aux := le_max_right _ _
  refine ⟨K_aux, hK1000, fun D_aux c_aux R₀ x v₀ hD_pos hc_aux hR₀ hx100 hv₀ hv₀_card => ?_⟩
  haveI : NeZero D_aux := ⟨hD_pos.ne'⟩
  have hD_ge1 : (1 : ℝ) ≤ (D_aux : ℝ) := by exact_mod_cast hD_pos
  have hR_ge100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
  let U₀ : ℝ := K_aux * (D_aux : ℝ) * (R₀ : ℝ) * x
  have hDRx : (10000 : ℝ) ≤ (D_aux : ℝ) * (R₀ : ℝ) * x := by
    have h1 : (100 : ℝ) ≤ (D_aux : ℝ) * (R₀ : ℝ) := by nlinarith only [hD_ge1, hR_ge100]
    nlinarith only [h1, hx100]
  have hU_ge1000 : 1000 ≤ U₀ := by
    have hrew : U₀ = K_aux * ((D_aux : ℝ) * (R₀ : ℝ) * x) := by dsimp only [U₀]; ring
    rw [hrew]; nlinarith only [hK1000, hDRx]
  have hU_pos : 0 < U₀ := by linarith only [hU_ge1000]
  have hU_ge_pnt : x_pnt ≤ U₀ := by
    have hrew : U₀ = K_aux * ((D_aux : ℝ) * (R₀ : ℝ) * x) := by dsimp only [U₀]; ring
    rw [hrew]; nlinarith only [hK_pnt, hDRx, hK1000, hx_pnt]
  let P₀ : ℕ := 2 * ⌊U₀ ^ 16 / 2⌋₊
  have hP₀_even : Even P₀ := ⟨⌊U₀ ^ 16 / 2⌋₊, by dsimp only [P₀]; ring⟩
  have hU16_ge : (1000 : ℝ) ^ 16 ≤ U₀ ^ 16 := pow_le_pow_left₀ (by norm_num) hU_ge1000 16
  have hP₀_hi : (P₀ : ℝ) ≤ U₀ ^ 16 := by
    have h1 : (⌊U₀ ^ 16 / 2⌋₊ : ℝ) ≤ U₀ ^ 16 / 2 := Nat.floor_le (by positivity)
    dsimp only [P₀]; push_cast; linarith only [h1]
  have hP₀_lo : U₀ ^ 16 / 2 ≤ (P₀ : ℝ) := by
    have h1 : U₀ ^ 16 / 2 - 1 ≤ (⌊U₀ ^ 16 / 2⌋₊ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    dsimp only [P₀]; push_cast; linarith only [h1, hU16_ge]
  have hP₀_ge100 : 100 ≤ P₀ := by
    have : (100 : ℝ) ≤ (P₀ : ℝ) := by linarith only [hP₀_lo, hU16_ge]
    exact_mod_cast this
  have hP₀_half_ge_U : U₀ ≤ (P₀ : ℝ) / 2 := by
    have h1 : 4 * U₀ ≤ U₀ ^ 16 := by
      calc 4 * U₀ ≤ 1000 ^ 15 * U₀ := mul_le_mul_of_nonneg_right (by norm_num) hU_pos.le
        _ ≤ U₀ ^ 15 * U₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hU_ge1000 15) hU_pos.le
        _ = U₀ ^ 16 := by ring
    linarith only [h1, hP₀_lo]
  have hP₀_half_ge_pnt : x_pnt ≤ (P₀ : ℝ) / 2 := hU_ge_pnt.trans hP₀_half_ge_U
  have hP₀_ge_pnt : x_pnt ≤ (P₀ : ℝ) := by linarith only [hP₀_half_ge_pnt, hx_pnt]
  have hDx_le_U : (D_aux : ℝ) * x ≤ U₀ := by
    have h1 : (100000 : ℝ) ≤ K_aux * (R₀ : ℝ) := by nlinarith only [hK1000, hR_ge100]
    have hrew : U₀ = (K_aux * (R₀ : ℝ)) * ((D_aux : ℝ) * x) := by dsimp only [U₀]; ring
    have h2 : (100 : ℝ) ≤ (D_aux : ℝ) * x := by nlinarith only [hD_ge1, hx100]
    rw [hrew]; nlinarith only [h1, h2]
  have hR_le_half : (R₀ : ℝ) ≤ (P₀ : ℝ) / 2 := by
    have h1 : (100000 : ℝ) ≤ K_aux * ((D_aux : ℝ) * x) := by
      have h2 : (100 : ℝ) ≤ (D_aux : ℝ) * x := by nlinarith only [hD_ge1, hx100]
      nlinarith only [hK1000, h2]
    have hrew : U₀ = (K_aux * ((D_aux : ℝ) * x)) * (R₀ : ℝ) := by dsimp only [U₀]; ring
    exact (by rw [hrew]; nlinarith only [h1, hR_ge100] : (R₀ : ℝ) ≤ U₀).trans hP₀_half_ge_U
  have hlogP_ge20 : 20 ≤ Real.log (P₀ : ℝ) := by
    have h1 : Real.exp 20 ≤ (P₀ : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have he20 : Real.exp 20 ≤ 3 ^ 20 := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he 20
      have h3 : (3 : ℝ) ^ 20 ≤ (1000 : ℝ) ^ 16 / 2 := by norm_num
      linarith only [he20, h3, hU16_ge, hP₀_lo]
    calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
      _ ≤ Real.log (P₀ : ℝ) := Real.log_le_log (Real.exp_pos 20) h1
  have hlogP_pos : 0 < Real.log (P₀ : ℝ) := by linarith only [hlogP_ge20]
  set P_0 := ((Finset.range (P₀ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => (P₀ : ℝ) / 2 < (p : ℝ))
  -- Lower bound |P_0| ≥ (1/4) P₀ / log P₀ via PNT
  have hP0_card_lo : (1 / 4 : ℝ) * (P₀ : ℝ) / Real.log (P₀ : ℝ) ≤ (P_0.card : ℝ) := by
    obtain ⟨k, hk⟩ := hP₀_even
    have hfl_half : ⌊(P₀ : ℝ) / 2⌋₊ = k := by
      have : (P₀ : ℝ) / 2 = (k : ℝ) := by rw [hk]; push_cast; ring
      rw [this, Nat.floor_natCast]
    have hfl_P₀ : ⌊(P₀ : ℝ)⌋₊ = P₀ := Nat.floor_natCast P₀
    have hsub : (Finset.range (k + 1)).filter Nat.Prime ⊆ (Finset.range (P₀ + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hP0_eq : P_0 = (Finset.range (P₀ + 1)).filter Nat.Prime \ (Finset.range (k + 1)).filter Nat.Prime := by
      ext p; simp only [P_0, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
      have hcast : (P₀ : ℝ) / 2 = (k : ℝ) := by rw [hk]; push_cast; ring
      rw [hcast]
      constructor
      · rintro ⟨⟨h1, h2⟩, hgt⟩; have hkp : k < p := by exact_mod_cast hgt
        exact ⟨⟨h1, h2⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        have hkp : k < p := by by_contra hle; exact hnot ⟨by omega, h2⟩
        exact ⟨⟨h1, h2⟩, by exact_mod_cast hkp⟩
    have hcard_diff : (P_0.card : ℝ) =
        (((Finset.range (P₀ + 1)).filter Nat.Prime).card : ℝ) -
        (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) := by
      rw [hP0_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h1 := hPNT_eps (P₀ : ℝ) hP₀_ge_pnt; rw [hfl_P₀, abs_le] at h1
    have h2 := hPNT_eps ((P₀ : ℝ) / 2) hP₀_half_ge_pnt; rw [hfl_half, abs_le] at h2
    have hlogP2_pos : 0 < Real.log ((P₀ : ℝ) / 2) := Real.log_pos (by linarith only [hP₀_lo, hU16_ge])
    have hpi1 : (9 / 10 : ℝ) * ((P₀ : ℝ) / Real.log (P₀ : ℝ)) ≤
        (((Finset.range (P₀ + 1)).filter Nat.Prime).card : ℝ) :=
      (le_div_iff₀ (div_pos (by positivity) hlogP_pos)).mp (by linarith only [h1.1])
    have hpi2 : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤
        (11 / 10 : ℝ) * (((P₀ : ℝ) / 2) / Real.log ((P₀ : ℝ) / 2)) :=
      (div_le_iff₀ (div_pos (by positivity) hlogP2_pos)).mp (by linarith only [h2.2])
    have hlog_cmp : (9 / 10 : ℝ) * Real.log (P₀ : ℝ) ≤ Real.log ((P₀ : ℝ) / 2) := by
      rw [Real.log_div (by positivity) (by norm_num)]
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [hlog2, hlogP_ge20]
    have hpi2' : (11 / 10 : ℝ) * (((P₀ : ℝ) / 2) / Real.log ((P₀ : ℝ) / 2)) ≤
        (11 / 18 : ℝ) * ((P₀ : ℝ) / Real.log (P₀ : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (P₀ : ℝ) / 2) (by positivity) hlog_cmp
      calc (11 / 10 : ℝ) * (((P₀ : ℝ) / 2) / Real.log ((P₀ : ℝ) / 2))
          ≤ (11 / 10 : ℝ) * (((P₀ : ℝ) / 2) / ((9 / 10 : ℝ) * Real.log (P₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (11 / 18 : ℝ) * ((P₀ : ℝ) / Real.log (P₀ : ℝ)) := by ring
    have hq_pos : 0 < (P₀ : ℝ) / Real.log (P₀ : ℝ) := div_pos (by positivity) hlogP_pos
    rw [hcard_diff, mul_div_assoc]; linarith only [hpi1, hpi2, hpi2', hq_pos]
  have hP0_pos : 0 < P_0.card := by
    have : (0 : ℝ) < (P_0.card : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hlogP_pos) hP0_card_lo
    exact_mod_cast this
  -- Uniform error bound E_max for any modulus q_A ≤ D_aux * x
  let E_max : ℝ := (24 * (C_dir + 1) * (20 : ℝ) ^ 5) / (U₀ ^ 4 / 2)
  have hE_class : ∀ (q_A c : ℕ) [NeZero q_A], Nat.Coprime c q_A → (q_A : ℝ) ≤ (D_aux : ℝ) * x →
      |((P_0.filter (fun p => p ≡ c [MOD q_A])).card : ℝ) / (P_0.card : ℝ) - (q_A.totient : ℝ)⁻¹| ≤ E_max := by
    intro q_A c _ hc hq_le
    have hq_half : (q_A : ℝ) ≤ (P₀ : ℝ) / 2 := hq_le.trans (hDx_le_U.trans hP₀_half_ge_U)
    have hraw := unit_class_prime_frac_diff hC_dir hDir_bd hP₀_ge100 hP₀_even hc hq_half hP0_pos
    have hq_pos : (0 : ℝ) < (q_A : ℝ) := Nat.cast_pos.mpr (NeZero.pos q_A)
    have hq_le_P : (q_A : ℝ) ≤ (P₀ : ℝ) := by linarith only [hq_half, hP₀_lo, hU16_ge]
    have hlog_q : Real.log (q_A : ℝ) ≤ Real.log (P₀ : ℝ) := Real.log_le_log hq_pos hq_le_P
    have hlog_qP : Real.log ((q_A : ℝ) * (P₀ : ℝ)) ≤ 2 * Real.log (P₀ : ℝ) := by
      rw [Real.log_mul hq_pos.ne' (by positivity)]; linarith only [hlog_q]
    have hP_posR : (0 : ℝ) < (P₀ : ℝ) := by positivity
    have hlogP_le_rpow : Real.log (P₀ : ℝ) ≤ 20 * (P₀ : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hP_posR (1 / 20 : ℝ))
      rw [Real.log_rpow hP_posR] at h1; linarith only [h1]
    have hlogP5 : (Real.log (P₀ : ℝ)) ^ 5 ≤ (20 : ℝ) ^ 5 * (P₀ : ℝ) ^ (1 / 4 : ℝ) := by
      calc (Real.log (P₀ : ℝ)) ^ 5 ≤ (20 * (P₀ : ℝ) ^ (1 / 20 : ℝ)) ^ 5 :=
            pow_le_pow_left₀ hlogP_pos.le hlogP_le_rpow 5
        _ = (20 : ℝ) ^ 5 * ((P₀ : ℝ) ^ (1 / 20 : ℝ)) ^ (5 : ℕ) := by rw [mul_pow]
        _ = (20 : ℝ) ^ 5 * (P₀ : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast ((P₀ : ℝ) ^ (1 / 20 : ℝ)) 5, ← Real.rpow_mul hP_posR.le]; norm_num
    have hP_fourth : U₀ ^ 4 / 2 ≤ (P₀ : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (U₀ ^ 4 / 2) ^ 4 ≤ (P₀ : ℝ) := by
        have : (U₀ ^ 4 / 2) ^ 4 = U₀ ^ 16 / 16 := by ring
        rw [this]; linarith only [hP₀_lo, hU16_ge]
      calc U₀ ^ 4 / 2 = ((U₀ ^ 4 / 2) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (U₀ ^ 4 / 2) 4, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (P₀ : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hnum_le : 2 * C_dir * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 3 * Real.log ((q_A : ℝ) * (P₀ : ℝ)) +
        2 * Real.log (q_A : ℝ) ≤ 6 * (C_dir + 1) * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (P₀ : ℝ) := by
        simpa using Real.sqrt_le_sqrt (by linarith only [hP₀_lo, hU16_ge] : (1 : ℝ) ≤ (P₀ : ℝ))
      have hlog3 : (1 : ℝ) ≤ (Real.log (P₀ : ℝ)) ^ 3 := one_le_pow₀ (by linarith only [hlogP_ge20])
      have h1 : 2 * C_dir * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 3 * Real.log ((q_A : ℝ) * (P₀ : ℝ)) ≤
          4 * C_dir * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hlog_qP (by positivity : 0 ≤ 2 * C_dir * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 3)
        linarith only [this]
      have h2 : 2 * Real.log (q_A : ℝ) ≤ 2 * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 4 := by
        have h2a : Real.log (P₀ : ℝ) ≤ Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 4 := by
          have : 1 * Real.log (P₀ : ℝ) ≤ (Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 3) * Real.log (P₀ : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hsq1, hlog3]) hlogP_pos.le
          linarith only [this]
        linarith only [hlog_q, h2a]
      have h3 : 0 ≤ Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 4 := by positivity
      nlinarith only [h1, h2, h3, hC_dir]
    have hP_split : Real.sqrt (P₀ : ℝ) * (P₀ : ℝ) ^ (1 / 4 : ℝ) / (P₀ : ℝ) = ((P₀ : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP_posR, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
      conv_lhs => rhs; rw [← Real.rpow_one (P₀ : ℝ)]
      rw [← Real.rpow_sub hP_posR, show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hP_posR.le]
    refine hraw.trans ?_
    calc (2 * C_dir * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 3 * Real.log ((q_A : ℝ) * (P₀ : ℝ)) +
            2 * Real.log (q_A : ℝ)) / (P_0.card : ℝ)
        ≤ (6 * (C_dir + 1) * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 4) /
            ((1 / 4 : ℝ) * (P₀ : ℝ) / Real.log (P₀ : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hP0_card_lo
      _ = 24 * (C_dir + 1) * Real.sqrt (P₀ : ℝ) * (Real.log (P₀ : ℝ)) ^ 5 / (P₀ : ℝ) := by
          field_simp [hlogP_pos.ne', hP_posR.ne']; ring
      _ ≤ 24 * (C_dir + 1) * Real.sqrt (P₀ : ℝ) * ((20 : ℝ) ^ 5 * (P₀ : ℝ) ^ (1 / 4 : ℝ)) / (P₀ : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogP5 (by positivity)) hP_posR.le
      _ = 24 * (C_dir + 1) * (20 : ℝ) ^ 5 * (Real.sqrt (P₀ : ℝ) * (P₀ : ℝ) ^ (1 / 4 : ℝ) / (P₀ : ℝ)) := by ring
      _ = 24 * (C_dir + 1) * (20 : ℝ) ^ 5 / (P₀ : ℝ) ^ (1 / 4 : ℝ) := by rw [hP_split, ← div_eq_mul_inv]
      _ ≤ E_max := div_le_div_of_nonneg_left (by positivity) (by positivity) hP_fourth
  -- Union bound over Bad = ⋃_{f ∈ v₀} {p ∈ P_0 : p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1)}
  set Good := P_0.filter (fun p => p ≡ c_aux [MOD D_aux])
  set Bad := v₀.biUnion (fun f => P_0.filter (fun p => p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1)))
  have hGood_lo : (D_aux.totient : ℝ)⁻¹ - E_max ≤ (Good.card : ℝ) / (P_0.card : ℝ) := by
    have h1 := (abs_le.mp (hE_class D_aux c_aux hc_aux (by nlinarith only [hD_ge1, hx100]))).1
    linarith only [h1]
  have hBad_hi : (Bad.card : ℝ) / (P_0.card : ℝ) ≤
      (1 / 2 : ℝ) * (D_aux.totient : ℝ)⁻¹ + 2 * (v₀.card : ℝ) * E_max := by
    have hfib : ∀ f ∈ v₀,
        ((P_0.filter (fun p => p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1))).card : ℝ) / (P_0.card : ℝ) ≤
          2 / ((D_aux.totient : ℝ) * ((f : ℝ) - 1)) + 2 * E_max := by
      intro f hf
      obtain ⟨hf_pr, _, hf_le, hf_cop⟩ := hv₀ f hf
      haveI : NeZero (D_aux * f) := ⟨(Nat.mul_pos hD_pos hf_pr.pos).ne'⟩
      have hDf_le : ((D_aux * f : ℕ) : ℝ) ≤ (D_aux : ℝ) * x := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hf_le (Nat.cast_nonneg _)
      have hφ_Df : ((D_aux * f).totient : ℝ) = (D_aux.totient : ℝ) * ((f : ℝ) - 1) := by
        rw [Nat.totient_mul hf_cop.symm, Nat.totient_prime hf_pr, Nat.cast_mul, Nat.cast_sub hf_pr.one_lt.le, Nat.cast_one]
      -- Branch 1: f ∣ p - 1 ↔ p ≡ 1 [MOD f]
      obtain ⟨c₁, hc1_D, hc1_f⟩ := Nat.chineseRemainder hf_cop.symm c_aux 1
      have hc1_cop : Nat.Coprime c₁ (D_aux * f) :=
        Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr (hc1_D.gcd_eq.trans hc_aux.gcd_eq_one))
          (Nat.coprime_iff_gcd_eq_one.mpr (hc1_f.gcd_eq.trans (Nat.coprime_one_left f).gcd_eq_one))
      -- Branch 2: f ∣ p + 1 ↔ p ≡ f - 1 [MOD f]
      obtain ⟨c₂, hc2_D, hc2_f⟩ := Nat.chineseRemainder hf_cop.symm c_aux (f - 1)
      have hfm1_cop : Nat.Coprime (f - 1) f := by
        refine hf_pr.coprime_iff_not_dvd.mpr (fun hd => ?_) |>.symm
        have hf2 := hf_pr.two_le
        have hle := Nat.le_of_dvd (by omega) hd; omega
      have hc2_cop : Nat.Coprime c₂ (D_aux * f) :=
        Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr (hc2_D.gcd_eq.trans hc_aux.gcd_eq_one))
          (Nat.coprime_iff_gcd_eq_one.mpr (hc2_f.gcd_eq.trans hfm1_cop.gcd_eq_one))
      have hsub : P_0.filter (fun p => p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1)) ⊆
          P_0.filter (fun p => p ≡ c₁ [MOD D_aux * f]) ∪ P_0.filter (fun p => p ≡ c₂ [MOD D_aux * f]) := by
        intro p hp
        obtain ⟨hp0, hpD, hfd⟩ := Finset.mem_filter.mp hp
        have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp0).1).2
        rcases hfd with h1 | h2
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp0, ?_⟩)
          have hpf : p ≡ 1 [MOD f] := ((Nat.modEq_iff_dvd' hp_pr.one_lt.le).mpr h1).symm
          exact (Nat.modEq_and_modEq_iff_modEq_mul hf_cop.symm).mp ⟨hpD.trans hc1_D.symm, hpf.trans hc1_f.symm⟩
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp0, ?_⟩)
          have hpf : p ≡ f - 1 [MOD f] := by
            obtain ⟨q, hq⟩ := h2
            have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
            have hp_eq : p = (f - 1) + f * (q - 1) := by
              have : f * q = f * (q - 1) + f := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
              have := hf_pr.two_le; omega
            change p % f = (f - 1) % f; rw [hp_eq, Nat.add_mul_mod_self_left]
          exact (Nat.modEq_and_modEq_iff_modEq_mul hf_cop.symm).mp ⟨hpD.trans hc2_D.symm, hpf.trans hc2_f.symm⟩
      have hcard_le : ((P_0.filter (fun p => p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1))).card : ℝ) ≤
          ((P_0.filter (fun p => p ≡ c₁ [MOD D_aux * f])).card : ℝ) +
          ((P_0.filter (fun p => p ≡ c₂ [MOD D_aux * f])).card : ℝ) := by
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact (Nat.cast_le.mpr this).trans_eq (Nat.cast_add _ _)
      have h1 := (abs_le.mp (hE_class (D_aux * f) c₁ hc1_cop hDf_le)).2
      have h2 := (abs_le.mp (hE_class (D_aux * f) c₂ hc2_cop hDf_le)).2
      rw [hφ_Df] at h1 h2
      have hdiv_le : ((P_0.filter (fun p => p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1))).card : ℝ) / (P_0.card : ℝ) ≤
          ((P_0.filter (fun p => p ≡ c₁ [MOD D_aux * f])).card : ℝ) / (P_0.card : ℝ) +
          ((P_0.filter (fun p => p ≡ c₂ [MOD D_aux * f])).card : ℝ) / (P_0.card : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
      have hinv2 : ((D_aux.totient : ℝ) * ((f : ℝ) - 1))⁻¹ + ((D_aux.totient : ℝ) * ((f : ℝ) - 1))⁻¹ =
          2 / ((D_aux.totient : ℝ) * ((f : ℝ) - 1)) := by ring
      linarith only [hdiv_le, h1, h2, hinv2]
    have hbi : (Bad.card : ℝ) / (P_0.card : ℝ) ≤
        ∑ f ∈ v₀, ((P_0.filter (fun p => p ≡ c_aux [MOD D_aux] ∧ (f ∣ p - 1 ∨ f ∣ p + 1))).card : ℝ) / (P_0.card : ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact (Nat.cast_le.mpr Finset.card_biUnion_le).trans_eq (Nat.cast_sum _ _)
    have hsum_main : (∑ f ∈ v₀, (2 : ℝ) / ((D_aux.totient : ℝ) * ((f : ℝ) - 1))) ≤
        (1 / 2 : ℝ) * (D_aux.totient : ℝ)⁻¹ := by
      have hφ_pos : (0 : ℝ) < (D_aux.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD_pos)
      calc ∑ f ∈ v₀, (2 : ℝ) / ((D_aux.totient : ℝ) * ((f : ℝ) - 1))
          ≤ ∑ _f ∈ v₀, (8 / x) * (D_aux.totient : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hf1 : x / 4 ≤ (f : ℝ) - 1 := by linarith only [(hv₀ f hf).2.1, hx100]
            have h1 : 2 / ((D_aux.totient : ℝ) * ((f : ℝ) - 1)) ≤ 2 / ((D_aux.totient : ℝ) * (x / 4)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hf1 hφ_pos.le)
            exact h1.trans_eq (by field_simp [hφ_pos.ne', (show (0 : ℝ) < x by linarith only [hx100]).ne']; ring)
        _ = (v₀.card : ℝ) * ((8 / x) * (D_aux.totient : ℝ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (x / 16) * ((8 / x) * (D_aux.totient : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hv₀_card (by positivity)
        _ = (1 / 2 : ℝ) * (D_aux.totient : ℝ)⁻¹ := by
            have hx_ne : x ≠ 0 := by linarith only [hx100]
            field_simp [hx_ne]; ring
    calc (Bad.card : ℝ) / (P_0.card : ℝ)
        ≤ ∑ f ∈ v₀, (2 / ((D_aux.totient : ℝ) * ((f : ℝ) - 1)) + 2 * E_max) := hbi.trans (Finset.sum_le_sum hfib)
      _ = (∑ f ∈ v₀, 2 / ((D_aux.totient : ℝ) * ((f : ℝ) - 1))) + 2 * (v₀.card : ℝ) * E_max := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1 / 2 : ℝ) * (D_aux.totient : ℝ)⁻¹ + 2 * (v₀.card : ℝ) * E_max := add_le_add hsum_main le_rfl
  -- Check (1 + 2 * |v₀|) * E_max < (1 / 2) * (D_aux.totient)⁻¹!
  have hE_small : (1 + 2 * (v₀.card : ℝ)) * E_max < (1 / 2 : ℝ) * (D_aux.totient : ℝ)⁻¹ := by
    have h12 : 1 + 2 * (v₀.card : ℝ) ≤ x := by linarith only [hv₀_card, hx100]
    have hU4_ge : (1000 : ℝ) ^ 3 * ((C_dir + 1) * (D_aux : ℝ) * 100 * x) ≤ U₀ ^ 4 := by
      have hU3 : (1000 : ℝ) ^ 3 ≤ U₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hU_ge1000 3
      have hU1 : (C_dir + 1) * (D_aux : ℝ) * 100 * x ≤ U₀ := by
        dsimp only [U₀]
        have h1 : (C_dir + 1) * (D_aux : ℝ) ≤ K_aux * (D_aux : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hK_dir]) (by linarith only [hD_ge1])
        have h2 : (C_dir + 1) * (D_aux : ℝ) * 100 ≤ K_aux * (D_aux : ℝ) * (R₀ : ℝ) :=
          mul_le_mul h1 hR_ge100 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (by linarith only [hx100])
      calc (1000 : ℝ) ^ 3 * ((C_dir + 1) * (D_aux : ℝ) * 100 * x)
          ≤ U₀ ^ 3 * U₀ := mul_le_mul hU3 hU1 (by positivity) (by positivity)
        _ = U₀ ^ 4 := by ring
    have hφ_le_D : (D_aux.totient : ℝ) ≤ (D_aux : ℝ) := by exact_mod_cast Nat.totient_le D_aux
    have hφ_pos : (0 : ℝ) < (D_aux.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD_pos)
    have hD_inv : (D_aux : ℝ)⁻¹ ≤ (D_aux.totient : ℝ)⁻¹ := inv_anti₀ hφ_pos hφ_le_D
    have hnum_lt : x * (24 * (C_dir + 1) * (20 : ℝ) ^ 5) < (1 / 2 : ℝ) * (D_aux : ℝ)⁻¹ * (U₀ ^ 4 / 2) := by
      have hpos_f : 0 < (C_dir + 1) * x := by positivity
      have hD_ne : (D_aux : ℝ) ≠ 0 := by positivity
      have h1 : (1 / 4 : ℝ) * (1000 : ℝ) ^ 3 * 100 * ((C_dir + 1) * x) ≤ (1 / 2 : ℝ) * (D_aux : ℝ)⁻¹ * (U₀ ^ 4 / 2) := by
        have := mul_le_mul_of_nonneg_left hU4_ge (by positivity : 0 ≤ (1 / 4 : ℝ) * (D_aux : ℝ)⁻¹)
        have hrew : (1 / 4 : ℝ) * (D_aux : ℝ)⁻¹ * ((1000 : ℝ) ^ 3 * ((C_dir + 1) * (D_aux : ℝ) * 100 * x)) =
            (1 / 4 : ℝ) * (1000 : ℝ) ^ 3 * 100 * ((C_dir + 1) * x) := by field_simp [hD_ne]
        linarith only [this, hrew]
      have h2 : 24 * (20 : ℝ) ^ 5 < (1 / 4 : ℝ) * (1000 : ℝ) ^ 3 * 100 := by norm_num
      nlinarith only [h1, h2, hpos_f]
    calc (1 + 2 * (v₀.card : ℝ)) * E_max
        ≤ x * E_max := mul_le_mul_of_nonneg_right h12 (by dsimp only [E_max]; positivity)
      _ = x * (24 * (C_dir + 1) * (20 : ℝ) ^ 5) / (U₀ ^ 4 / 2) := by dsimp only [E_max]; ring
      _ < ((1 / 2 : ℝ) * (D_aux : ℝ)⁻¹ * (U₀ ^ 4 / 2)) / (U₀ ^ 4 / 2) :=
          div_lt_div_of_pos_right hnum_lt (by positivity)
      _ = (1 / 2 : ℝ) * (D_aux : ℝ)⁻¹ := mul_div_cancel_right₀ _ (by positivity)
      _ ≤ (1 / 2 : ℝ) * (D_aux.totient : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hD_inv (by norm_num)
  have hlt_card : Bad.card < Good.card := by
    have h1 : (Bad.card : ℝ) / (P_0.card : ℝ) < (Good.card : ℝ) / (P_0.card : ℝ) := by
      linarith only [hGood_lo, hBad_hi, hE_small]
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hP0_pos)).mp h1)
  have hne : (Good \ Bad).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.card_sdiff_add_card_inter Good Bad
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Good) (s₂ := Bad))
    omega
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨hG, hnotB⟩ := Finset.mem_sdiff.mp hp₀
  obtain ⟨hp0_P, hp0_mod⟩ := Finset.mem_filter.mp hG
  have hp0_pr : p₀.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp0_P).1).2
  have hp0_gt : (P₀ : ℝ) / 2 < (p₀ : ℝ) := (Finset.mem_filter.mp hp0_P).2
  have hp0_le : p₀ ≤ P₀ := by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp0_P).1).1; omega
  have hp0_gt_R₀ : R₀ < p₀ := Nat.cast_lt.mp (lt_of_le_of_lt hR_le_half hp0_gt)
  have hp0_avoid : ∀ f ∈ v₀, ¬ f ∣ p₀ - 1 ∧ ¬ f ∣ p₀ + 1 := fun f hf => by
    constructor <;> intro hd <;> apply hnotB <;>
      exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hp0_P, hp0_mod, by tauto⟩⟩
  have hp0_log : Real.log (p₀ : ℝ) ≤ 16 * Real.log U₀ := by
    calc Real.log (p₀ : ℝ) ≤ Real.log (U₀ ^ 16) :=
          Real.log_le_log (Nat.cast_pos.mpr hp0_pr.pos) ((Nat.cast_le.mpr hp0_le).trans hP₀_hi)
      _ = 16 * Real.log U₀ := by rw [Real.log_pow]; push_cast; rfl
  exact ⟨p₀, hp0_pr, hp0_gt_R₀, hp0_mod, hp0_avoid, hp0_log⟩

/-- For any odd prime `ℓ` and odd integer `a ≥ 3`, `ℓ` divides at most one of `a - 1` and `a + 1`,
and `a ≡ 1 [MOD ℓ^((a^2 - 1).factorization ℓ)]` when `ℓ ∤ a + 1`, while
`a ≡ ℓ^e - 1 [MOD ℓ^((a^2 - 1).factorization ℓ)]` for any `e ≥ (a^2 - 1).factorization ℓ` when `ℓ ∤ a - 1`. -/
lemma odd_prime_sq_sub_one_mod_sign {ℓ a v e : ℕ} (hℓ : ℓ.Prime) (_hℓ_odd : 2 < ℓ) (ha : 3 ≤ a)
    (hv : v ≤ (a ^ 2 - 1).factorization ℓ) (he : v ≤ e) :
    (¬ ℓ ∣ a + 1 → a ≡ 1 [MOD ℓ ^ v]) ∧
    (¬ ℓ ∣ a - 1 → a ≡ ℓ ^ e - 1 [MOD ℓ ^ v]) := by
  have ha2_ge : 9 ≤ a ^ 2 := by nlinarith only [ha]
  have ha2_ne : a ^ 2 - 1 ≠ 0 := by omega
  have hfac_split : (a ^ 2 - 1).factorization ℓ = (a - 1).factorization ℓ + (a + 1).factorization ℓ := by
    rw [← Williams.Local.prod_neighbors (by omega : 1 ≤ a),
      Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
  constructor
  · intro hnp
    have h0 : (a + 1).factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnp
    rw [hfac_split, h0, add_zero] at hv
    exact (((Nat.modEq_iff_dvd' (by omega : 1 ≤ a)).mpr (Nat.ordProj_dvd (a - 1) ℓ)).symm).of_dvd (pow_dvd_pow ℓ hv)
  · intro hnm
    have h0 : (a - 1).factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnm
    rw [hfac_split, h0, zero_add] at hv
    have hv_dvd : ℓ ^ v ∣ a + 1 := (pow_dvd_pow ℓ hv).trans (Nat.ordProj_dvd (a + 1) ℓ)
    have hv_le : ℓ ^ v ∣ ℓ ^ e := pow_dvd_pow ℓ he
    have hpos_e : 1 ≤ ℓ ^ e := Nat.one_le_pow e ℓ hℓ.pos
    rw [Nat.modEq_iff_dvd]
    obtain ⟨k₁, hk1⟩ := hv_dvd
    obtain ⟨k₂, hk2⟩ := hv_le
    refine ⟨(k₂ : ℤ) - (k₁ : ℤ), ?_⟩
    rw [Int.ofNat_sub hpos_e]
    have h1 : (a : ℤ) + 1 = (ℓ ^ v : ℕ) * k₁ := by exact_mod_cast hk1
    have h2 : (ℓ ^ e : ℕ) = (ℓ ^ v : ℕ) * k₂ := by exact_mod_cast hk2
    push_cast at h1 h2 ⊢
    linarith only [h1, h2]

/-- **Section 8.3 auxiliary congruence construction (`build_aux_congruence`)**:
Combines `p₀ ≡ lp.c₀ b [MOD lp.H]`, `p₀ ≡ 2 [MOD r₁]`, `p₀ ≡ 2 [MOD r₂]`, and the
consistent sign prescriptions modulo the highest prime powers dividing
`L_* * (r₁^2 - 1) * (r₂^2 - 1)` outside `loc = lp.B.primeFactors` into a single unit
congruence `c_aux mod D_aux` coprime to every `f ∈ v₀`. -/
private lemma build_aux_congruence
    {ν k : ℕ} (lp : LocalPrescription ν k) {b : ℕ} (hb : b ∈ lp.Ω)
    {x : ℝ} (hx100 : 100 ≤ x)
    {rd : ReserveData x lp.g (lp.B / lp.g) (gamma0 / 4) gamma0 40 false 0}
    {R₀ : ℕ} {z₀ : ℝ} (hR₀_even : Even R₀) (hx_lt_R₀2 : x + 1 < (R₀ : ℝ) / 2)
    (hx_le_z₀ : x + 1 ≤ z₀)
    {r₁ r₂ : ℕ} (hr1_pr : r₁.Prime) (hr2_pr : r₂.Prime) (hr_ne : r₁ ≠ r₂)
    (hr1_gt : (R₀ : ℝ) / 2 < (r₁ : ℝ)) (hr1_le : r₁ ≤ R₀)
    (hr2_gt : (R₀ : ℝ) / 2 < (r₂ : ℝ)) (hr2_le : r₂ ≤ R₀)
    (hr1_copH : Nat.Coprime r₁ lp.H) (hr2_copH : Nat.Coprime r₂ lp.H)
    {v₀ : Finset ℕ} (hv₀_F : v₀ ⊆ rd.F) (hv₀_copH : ∀ f ∈ v₀, Nat.Coprime f lp.H)
    (hforb_small : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors → (ℓ : ℝ) ≤ z₀ →
      (ℓ ∈ v₀ → ¬ ℓ ∣ r₁ - 1 ∧ ¬ ℓ ∣ r₁ + 1 ∧ ¬ ℓ ∣ r₂ - 1 ∧ ¬ ℓ ∣ r₂ + 1) ∧
      (ℓ ∉ v₀ →
        (rd.σ ℓ = true → ¬ ℓ ∣ r₁ + 1 ∧ ¬ ℓ ∣ r₂ + 1) ∧
        (rd.σ ℓ = false → ¬ ℓ ∣ r₁ - 1 ∧ ¬ ℓ ∣ r₂ - 1)))
    (hno_opp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ¬ (ℓ ∣ r₁ - 1 ∧ ℓ ∣ r₂ + 1) ∧ ¬ (ℓ ∣ r₁ + 1 ∧ ℓ ∣ r₂ - 1)) :
    let loc := lp.B.primeFactors
    let Lstar := universalLcm x 40 gamma0 rd.F rd.P_rem
    let K_aux := Lstar * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)
    ∃ D_aux c_aux : ℕ,
      0 < D_aux ∧ Nat.Coprime c_aux D_aux ∧
      lp.H ∣ D_aux ∧ r₁ ∣ D_aux ∧ r₂ ∣ D_aux ∧
      c_aux ≡ lp.c₀ b [MOD lp.H] ∧ c_aux ≡ 2 [MOD r₁] ∧ c_aux ≡ 2 [MOD r₂] ∧
      (∀ ℓ ∈ K_aux.primeFactors, ℓ ∉ loc →
        ℓ ^ (K_aux.factorization ℓ) ∣ D_aux ∧
        (c_aux ≡ 1 [MOD ℓ ^ (K_aux.factorization ℓ)] ∨
         c_aux ≡ ℓ ^ (K_aux.factorization ℓ) - 1 [MOD ℓ ^ (K_aux.factorization ℓ)])) ∧
      (∀ p ∈ rd.F, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
        ℓ ^ ((p ^ 2 - 1).factorization ℓ) ∣ D_aux ∧
        c_aux ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)]) ∧
      (∀ p ∈ rd.P_rem, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
        ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ) ∣ D_aux ∧
        c_aux ≡ p [MOD ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ)]) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
        ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ) ∣ D_aux ∧
        c_aux ≡ r₁ [MOD ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ)] ∧
        ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ) ∣ D_aux ∧
        c_aux ≡ r₂ [MOD ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ)]) ∧
      (∀ f ∈ v₀, Nat.Coprime f D_aux) ∧
      Real.log (D_aux : ℝ) ≤
        Real.log (lp.H : ℝ) + Real.log (Lstar : ℝ) + 3 * Real.log (r₁ : ℝ) + 3 * Real.log (r₂ : ℝ) := by
  intro loc Lstar K_aux
  have hgD_eq : lp.g * (lp.B / lp.g) = lp.B := Nat.mul_div_cancel' lp.g_dvd_B
  have hloc_H : loc = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
  have h2_loc : 2 ∈ loc := by dsimp only [loc]; rw [← lp.S_eq_B]; exact lp.two_mem
  have hr1_ge50 : 50 ≤ r₁ := by
    have : (50 : ℝ) < (r₁ : ℝ) := by linarith only [hr1_gt, hx_lt_R₀2, hx100]
    exact_mod_cast this.le
  have hr2_ge50 : 50 ≤ r₂ := by
    have : (50 : ℝ) < (r₂ : ℝ) := by linarith only [hr2_gt, hx_lt_R₀2, hx100]
    exact_mod_cast this.le
  have hr1_sq_pos : 0 < r₁ ^ 2 - 1 := by
    have : 2500 ≤ r₁ ^ 2 := by nlinarith only [hr1_ge50]
    omega
  have hr2_sq_pos : 0 < r₂ ^ 2 - 1 := by
    have : 2500 ≤ r₂ ^ 2 := by nlinarith only [hr2_ge50]
    omega
  have hLstar_pos : 0 < Lstar := rd.hLstar_pos
  have hK_pos : 0 < K_aux := Nat.mul_pos (Nat.mul_pos hLstar_pos hr1_sq_pos) hr2_sq_pos
  -- Helper: prime dividing a finset lcm divides one of its elements
  have hprime_dvd_lcm : ∀ {s : Finset ℕ} {f : ℕ → ℕ} {ℓ : ℕ}, ℓ.Prime → ℓ ∣ s.lcm f → ∃ p ∈ s, ℓ ∣ f p := by
    intro s f ℓ hℓ hd
    induction s using Finset.induction_on with
    | empty => simp only [Finset.lcm_empty] at hd; exact absurd hd hℓ.not_dvd_one
    | @insert a t ha ih =>
      rw [Finset.lcm_insert] at hd
      change ℓ ∣ Nat.lcm (f a) (t.lcm f) at hd
      rcases hℓ.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t, h1⟩
      · obtain ⟨p, hp, hdp⟩ := ih h2
        exact ⟨p, Finset.mem_insert_of_mem hp, hdp⟩
  -- Helper: any odd prime dividing Lstar is ≤ (x + 1) / 2!
  have hLstar_prime_le : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ Lstar → (ℓ : ℝ) ≤ (x + 1) / 2 := by
    intro ℓ hℓ hℓ2 hd
    have hEx : ∃ p ∈ rd.F ∪ rd.P_rem, ℓ ∣ p ^ 2 - 1 := by
      rcases (Nat.Prime.dvd_mul hℓ).mp (hd.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
      · obtain ⟨p, hp, hdp⟩ := hprime_dvd_lcm hℓ h1
        exact ⟨p, Finset.mem_union_left _ hp, hdp⟩
      · obtain ⟨p, hp, hdp⟩ := hprime_dvd_lcm hℓ h2
        exact ⟨p, Finset.mem_union_right _ hp, hdp.trans (Nat.div_dvd_of_dvd
          ((bigPart_dvd x 40 gamma0 p).trans (by
            have hpm := (rd.hmem p (Finset.mem_union_right _ hp)).1
            rw [← Williams.Local.prod_neighbors hpm.one_lt.le]; exact dvd_mul_left _ _)))⟩
    obtain ⟨p, hp, hdp⟩ := hEx
    have hm := rd.hmem p hp
    have hp_odd : Odd p := hm.1.odd_of_ne_two (fun h2 => by rw [h2] at hm; linarith only [hm.2.1, hx100])
    rw [← Williams.Local.prod_neighbors hm.1.one_lt.le] at hdp
    have h2ℓ_le : 2 * ℓ ≤ p + 1 := by
      rcases hℓ.dvd_mul.mp hdp with hm1 | hp1
      · have h2 : 2 ∣ p - 1 := by obtain ⟨t, ht⟩ := hp_odd; omega
        have hcop : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).mpr (by omega)
        have hle := Nat.le_of_dvd (by have := hm.1.two_le; omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hm1)
        omega
      · have h2 : 2 ∣ p + 1 := by obtain ⟨t, ht⟩ := hp_odd; omega
        have hcop : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).mpr (by omega)
        exact Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2 hp1)
    have hcast : (2 * ℓ : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2ℓ_le
    linarith only [hcast, hm.2.2.1]
  -- Helper: any odd prime dividing r_i^2 - 1 is ≤ R₀ / 2!
  have hri_prime_le : ∀ {r : ℕ}, r.Prime → 50 ≤ r → r ≤ R₀ → ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ →
      ℓ ∣ r ^ 2 - 1 → (ℓ : ℝ) ≤ (R₀ : ℝ) / 2 := by
    intro r hr hr50 hrR ℓ hℓ hℓ2 hd
    have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
    have hr1_le : r + 1 ≤ R₀ := by obtain ⟨k, hk⟩ := hR₀_even; obtain ⟨t, ht⟩ := hr_odd; omega
    rw [← Williams.Local.prod_neighbors (by omega : 1 ≤ r)] at hd
    have hcop : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).mpr (by omega)
    have h2ℓ : 2 * ℓ ≤ r + 1 := by
      rcases hℓ.dvd_mul.mp hd with hm1 | hp1
      · have h2 : 2 ∣ r - 1 := by obtain ⟨t, ht⟩ := hr_odd; omega
        have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hm1)
        omega
      · have h2 : 2 ∣ r + 1 := by obtain ⟨t, ht⟩ := hr_odd; omega
        exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hp1)
    have hcast : (2 * ℓ : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast h2ℓ.trans hr1_le
    linarith only [hcast]
  -- Check r₁, r₂ ∉ loc and r₁, r₂ ∤ K_aux!
  have hr1_nloc : r₁ ∉ loc := fun h => hr1_pr.not_dvd_one
    ((Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors (hloc_H ▸ h))).trans (by rw [hr1_copH.gcd_eq_one]))
  have hr2_nloc : r₂ ∉ loc := fun h => hr2_pr.not_dvd_one
    ((Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors (hloc_H ▸ h))).trans (by rw [hr2_copH.gcd_eq_one]))
  have hr1_ndvd_K : ¬ r₁ ∣ K_aux := fun hd => by
    rcases hr1_pr.dvd_mul.mp hd with h1 | h2
    · rcases hr1_pr.dvd_mul.mp h1 with hL | hr1sq
      · linarith only [hLstar_prime_le r₁ hr1_pr (by omega) hL, hx_lt_R₀2, hr1_gt, hx100]
      · linarith only [hri_prime_le hr1_pr hr1_ge50 hr1_le r₁ hr1_pr (by omega) hr1sq, hr1_gt]
    · linarith only [hri_prime_le hr2_pr hr2_ge50 hr2_le r₁ hr1_pr (by omega) h2, hr1_gt]
  have hr2_ndvd_K : ¬ r₂ ∣ K_aux := fun hd => by
    rcases hr2_pr.dvd_mul.mp hd with h1 | h2
    · rcases hr2_pr.dvd_mul.mp h1 with hL | hr1sq
      · linarith only [hLstar_prime_le r₂ hr2_pr (by omega) hL, hx_lt_R₀2, hr2_gt, hx100]
      · linarith only [hri_prime_le hr1_pr hr1_ge50 hr1_le r₂ hr2_pr (by omega) hr1sq, hr2_gt]
    · linarith only [hri_prime_le hr2_pr hr2_ge50 hr2_le r₂ hr2_pr (by omega) h2, hr2_gt]
  -- Define S_aux, exponents e_aux, and CRT residues f_aux!
  set K_out : Finset ℕ := K_aux.primeFactors \ loc
  set S_aux : Finset ℕ := loc ∪ {r₁, r₂} ∪ K_out
  have hS_pr : ∀ ℓ ∈ S_aux, ℓ.Prime := fun ℓ hℓ => by
    rcases Finset.mem_union.mp hℓ with h1 | h2
    · rcases Finset.mem_union.mp h1 with hloc | hr12
      · exact Nat.prime_of_mem_primeFactors hloc
      · rcases Finset.mem_insert.mp hr12 with rfl | h2'
        · exact hr1_pr
        · rw [Finset.mem_singleton.mp h2']; exact hr2_pr
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h2).1
  let e_aux : ℕ → ℕ := fun ℓ =>
    if ℓ ∈ loc then lp.H.factorization ℓ
    else if ℓ = r₁ ∨ ℓ = r₂ then 1
    else K_aux.factorization ℓ
  let sign_aux : ℕ → Bool := fun ℓ =>
    if ℓ ∣ Lstar then rd.σ ℓ else decide (ℓ ∣ r₁ - 1 ∨ ℓ ∣ r₂ - 1)
  let f_aux : ℕ → ℕ := fun ℓ =>
    if ℓ ∈ loc then lp.c₀ b
    else if ℓ = r₁ ∨ ℓ = r₂ then 2
    else if sign_aux ℓ then 1 else ℓ ^ (K_aux.factorization ℓ) - 1
  set D_aux : ℕ := ∏ ℓ ∈ S_aux, ℓ ^ (e_aux ℓ)
  have hD_pos : 0 < D_aux := Finset.prod_pos fun ℓ hℓ => pow_pos (hS_pr ℓ hℓ).pos _
  obtain ⟨c_aux, _, hc_crt⟩ := crt_exists_unique hS_pr e_aux f_aux
  have he_pos : ∀ ℓ ∈ S_aux, 1 ≤ e_aux ℓ := fun ℓ hℓ => by
    dsimp only [e_aux]
    split_ifs with h1 h2
    · exact (hS_pr ℓ hℓ).factorization_pos_of_dvd lp.H_pos.ne' (Nat.dvd_of_mem_primeFactors (hloc_H ▸ h1))
    · exact le_rfl
    · have hKmem : ℓ ∈ K_aux.primeFactors := by
        rcases Finset.mem_union.mp hℓ with h12 | hK
        · rcases Finset.mem_union.mp h12 with hl | hr12
          · exact absurd hl h1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hr12; exact absurd hr12 h2
        · exact (Finset.mem_sdiff.mp hK).1
      exact (hS_pr ℓ hℓ).factorization_pos_of_dvd hK_pos.ne' (Nat.dvd_of_mem_primeFactors hKmem)
  have hD_pf : D_aux.primeFactors = S_aux := primeFactors_prod_prime_pow hS_pr he_pos
  have hD_fac : ∀ ℓ ∈ S_aux, D_aux.factorization ℓ = e_aux ℓ := fun ℓ hℓ => factorization_prod_prime_pow hS_pr hℓ
  -- Verify Coprime c_aux D_aux
  have hc_cop : Nat.Coprime c_aux D_aux := by
    dsimp only [D_aux]
    refine Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => Nat.Coprime.pow_right _ ?_
    have hpr := hS_pr ℓ hℓ
    have h1 := (hc_crt ℓ hℓ).of_dvd (dvd_pow_self ℓ (by have := he_pos ℓ hℓ; omega))
    refine (coprime_of_modEq hpr h1).mpr ?_
    dsimp only [f_aux]
    split_ifs with h1' h2' h3'
    · exact (lp.c₀_coprime b hb).coprime_dvd_right (Nat.dvd_of_mem_primeFactors (hloc_H ▸ h1'))
    · rcases h2' with rfl | rfl <;> exact (Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)
    · exact Nat.coprime_one_left ℓ
    · have he1 : 1 ≤ K_aux.factorization ℓ := by
        have := he_pos ℓ hℓ; dsimp only [e_aux] at this; rw [if_neg h1', if_neg h2'] at this; exact this
      refine (hpr.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      have hℓd : ℓ ∣ ℓ ^ K_aux.factorization ℓ := dvd_pow_self ℓ (by omega)
      have hsub := Nat.dvd_sub hℓd hd
      rw [show ℓ ^ K_aux.factorization ℓ - (ℓ ^ K_aux.factorization ℓ - 1) = 1 by
        have := pow_pos hpr.pos (K_aux.factorization ℓ); omega] at hsub
      exact hpr.not_dvd_one hsub
  -- Verify lp.H ∣ D_aux, r₁ ∣ D_aux, r₂ ∣ D_aux and congruences mod H, r₁, r₂
  have hH_prod : ∏ ℓ ∈ loc, ℓ ^ lp.H.factorization ℓ = lp.H := by
    rw [hloc_H]; simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self lp.H_pos.ne'
  have hH_dvd : lp.H ∣ D_aux := by
    rw [← hH_prod]
    have hloc_sub : loc ⊆ S_aux := Finset.subset_union_left.trans Finset.subset_union_left
    have hEq : (∏ ℓ ∈ loc, ℓ ^ lp.H.factorization ℓ) = ∏ ℓ ∈ loc, ℓ ^ e_aux ℓ :=
      Finset.prod_congr rfl fun ℓ hℓ => by dsimp only [e_aux]; rw [if_pos hℓ]
    rw [hEq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hloc_sub
  have hc_H : c_aux ≡ lp.c₀ b [MOD lp.H] := by
    rw [← hH_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓS : ℓ ∈ S_aux := Finset.mem_union_left _ (Finset.mem_union_left _ hℓ)
    have h1 := hc_crt ℓ hℓS
    dsimp only [e_aux, f_aux] at h1
    rw [if_pos hℓ, if_pos hℓ] at h1
    exact h1
  have hr1_S : r₁ ∈ S_aux := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hr2_S : r₂ ∈ S_aux := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hr1_dvd : r₁ ∣ D_aux := by
    have h1 := Finset.dvd_prod_of_mem (fun ℓ => ℓ ^ e_aux ℓ) hr1_S
    simpa only [e_aux, if_neg hr1_nloc, true_or, ↓reduceIte, pow_one] using h1
  have hr2_dvd : r₂ ∣ D_aux := by
    have h1 := Finset.dvd_prod_of_mem (fun ℓ => ℓ ^ e_aux ℓ) hr2_S
    simpa only [e_aux, if_neg hr2_nloc, or_true, ↓reduceIte, pow_one] using h1
  have hc_r1 : c_aux ≡ 2 [MOD r₁] := by
    simpa only [e_aux, f_aux, if_neg hr1_nloc, true_or, ↓reduceIte, pow_one] using hc_crt r₁ hr1_S
  have hc_r2 : c_aux ≡ 2 [MOD r₂] := by
    simpa only [e_aux, f_aux, if_neg hr2_nloc, or_true, ↓reduceIte, pow_one] using hc_crt r₂ hr2_S
  -- Verify K_aux prime-power divisibility and sign alignment
  have hK_out_spec : ∀ ℓ ∈ K_aux.primeFactors, ℓ ∉ loc →
      ℓ ^ (K_aux.factorization ℓ) ∣ D_aux ∧
      c_aux ≡ (if sign_aux ℓ then 1 else ℓ ^ (K_aux.factorization ℓ) - 1) [MOD ℓ ^ (K_aux.factorization ℓ)] := by
    intro ℓ hℓK hℓ_nloc
    have hℓS : ℓ ∈ S_aux := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hℓK, hℓ_nloc⟩)
    have hne12 : ¬ (ℓ = r₁ ∨ ℓ = r₂) := by
      rintro (rfl | rfl)
      · exact hr1_ndvd_K (Nat.dvd_of_mem_primeFactors hℓK)
      · exact hr2_ndvd_K (Nat.dvd_of_mem_primeFactors hℓK)
    have he_eq : e_aux ℓ = K_aux.factorization ℓ := by dsimp only [e_aux]; rw [if_neg hℓ_nloc, if_neg hne12]
    have hf_eq : f_aux ℓ = if sign_aux ℓ then 1 else ℓ ^ (K_aux.factorization ℓ) - 1 := by
      dsimp only [f_aux]; rw [if_neg hℓ_nloc, if_neg hne12]
    exact ⟨he_eq ▸ Finset.dvd_prod_of_mem (fun q => q ^ e_aux q) hℓS, by simpa only [he_eq, hf_eq] using hc_crt ℓ hℓS⟩
  -- Helper for any p ∈ F ∪ P_rem and any prime ℓ ∉ loc with ℓ^v ∣ Lstar (v ≤ (p^2 - 1).factorization ℓ)
  have hlist_align : ∀ (p : ℕ), p ∈ rd.F ∪ rd.P_rem → ∀ (v ℓ : ℕ), ℓ.Prime → ℓ ∉ loc →
      ℓ ^ v ∣ Lstar → v ≤ (p ^ 2 - 1).factorization ℓ →
      ℓ ^ v ∣ D_aux ∧ c_aux ≡ p [MOD ℓ ^ v] := by
    intro p hp v ℓ hℓ hℓ_nloc hℓv_L hv_le
    by_cases hv0 : v = 0
    · subst hv0; simp [Nat.modEq_one]
    have hℓ_L : ℓ ∣ Lstar := (dvd_pow_self ℓ hv0).trans hℓv_L
    have hℓ_K : ℓ ∈ K_aux.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_L.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _), hK_pos.ne'⟩
    have hv_K : v ≤ K_aux.factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization hK_pos.ne').mp (hℓv_L.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    have hℓ2 : 2 < ℓ := by have := hℓ.two_le; have hne2 : ℓ ≠ 2 := fun h => hℓ_nloc (h ▸ h2_loc); omega
    obtain ⟨hd_D, hc_s⟩ := hK_out_spec ℓ hℓ_K hℓ_nloc
    have hsig_eq : sign_aux ℓ = rd.σ ℓ := by dsimp only [sign_aux]; rw [if_pos hℓ_L]
    rw [hsig_eq] at hc_s
    have hm := rd.hmem p hp
    have hp3 : 3 ≤ p := by
      have : (3 : ℝ) < (p : ℝ) := by linarith only [hm.2.1, hx100]
      exact_mod_cast this.le
    have hℓ_ngD : ℓ ∉ (lp.g * (lp.B / lp.g)).primeFactors := by rwa [hgD_eq]
    have hmod_sign := odd_prime_sq_sub_one_mod_sign hℓ hℓ2 hp3 hv_le hv_K
    refine ⟨(pow_dvd_pow ℓ hv_K).trans hd_D, ?_⟩
    cases hσ : rd.σ ℓ
    · -- σ ℓ = false ⇒ ℓ ∤ p - 1
      have hnm : ¬ ℓ ∣ p - 1 := fun hd => by
        have := hm.2.2.2.2.1 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hd, by omega⟩) hℓ2 hℓ_ngD
        rw [hσ] at this; exact absurd this (by decide)
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hc_s
      exact (hc_s.of_dvd (pow_dvd_pow ℓ hv_K)).trans (hmod_sign.2 hnm).symm
    · -- σ ℓ = true ⇒ ℓ ∤ p + 1
      have hnp : ¬ ℓ ∣ p + 1 := fun hd => by
        have := hm.2.2.2.2.2.1 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hd, by omega⟩) hℓ2 hℓ_ngD
        rw [hσ] at this; exact absurd this (by decide)
      simp only [hσ, ↓reduceIte] at hc_s
      exact (hc_s.of_dvd (pow_dvd_pow ℓ hv_K)).trans (hmod_sign.1 hnp).symm
  -- Verify alignment for r₁ and r₂
  have hri_align : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
      ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ) ∣ D_aux ∧ c_aux ≡ r₁ [MOD ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ)] ∧
      ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ) ∣ D_aux ∧ c_aux ≡ r₂ [MOD ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ)] := by
    intro ℓ hℓ hℓ_nloc
    have hℓ2 : 2 < ℓ := by have := hℓ.two_le; have hne2 : ℓ ≠ 2 := fun h => hℓ_nloc (h ▸ h2_loc); omega
    have hsingle : ∀ (r : ℕ), (r = r₁ ∨ r = r₂) →
        ℓ ^ ((r ^ 2 - 1).factorization ℓ) ∣ D_aux ∧ c_aux ≡ r [MOD ℓ ^ ((r ^ 2 - 1).factorization ℓ)] := by
      intro r hr
      by_cases hdiv : ℓ ∣ r ^ 2 - 1
      · have hr_sq_dvd : r ^ 2 - 1 ∣ K_aux := by
          rcases hr with rfl | rfl
          · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          · exact dvd_mul_left _ _
        have hℓ_K : ℓ ∈ K_aux.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hdiv.trans hr_sq_dvd, hK_pos.ne'⟩
        have hv_K : (r ^ 2 - 1).factorization ℓ ≤ K_aux.factorization ℓ :=
          (Nat.factorization_le_iff_dvd (by rcases hr with rfl | rfl <;> omega) hK_pos.ne').mpr hr_sq_dvd ℓ
        obtain ⟨hd_D, hc_s⟩ := hK_out_spec ℓ hℓ_K hℓ_nloc
        have hr3 : 3 ≤ r := by rcases hr with rfl | rfl <;> omega
        have hmod_sign := odd_prime_sq_sub_one_mod_sign hℓ hℓ2 hr3 le_rfl hv_K
        refine ⟨(pow_dvd_pow ℓ hv_K).trans hd_D, ?_⟩
        by_cases hℓL : ℓ ∣ Lstar
        · have hℓz : (ℓ : ℝ) ≤ z₀ :=
            (hLstar_prime_le ℓ hℓ hℓ2 hℓL).trans (by linarith only [hx_le_z₀, hx100])
          have hfs := hforb_small ℓ hℓ hℓ_nloc hℓz
          have hsig_eq : sign_aux ℓ = rd.σ ℓ := by dsimp only [sign_aux]; rw [if_pos hℓL]
          rw [hsig_eq] at hc_s
          by_cases hv : ℓ ∈ v₀
          · exfalso
            have h1 := hfs.1 hv
            rw [← Williams.Local.prod_neighbors (by omega : 1 ≤ r)] at hdiv
            rcases hr with rfl | rfl <;> rcases hℓ.dvd_mul.mp hdiv with hm | hp
            · exact h1.1 hm
            · exact h1.2.1 hp
            · exact h1.2.2.1 hm
            · exact h1.2.2.2 hp
          · cases hσ : rd.σ ℓ
            · have hnm : ¬ ℓ ∣ r - 1 := by
                have h := (hfs.2 hv).2 hσ; rcases hr with rfl | rfl; exact h.1; exact h.2
              simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hc_s
              exact (hc_s.of_dvd (pow_dvd_pow ℓ hv_K)).trans (hmod_sign.2 hnm).symm
            · have hnp : ¬ ℓ ∣ r + 1 := by
                have h := (hfs.2 hv).1 hσ; rcases hr with rfl | rfl; exact h.1; exact h.2
              simp only [hσ, ↓reduceIte] at hc_s
              exact (hc_s.of_dvd (pow_dvd_pow ℓ hv_K)).trans (hmod_sign.1 hnp).symm
        · have hsig_eq : sign_aux ℓ = decide (ℓ ∣ r₁ - 1 ∨ ℓ ∣ r₂ - 1) := by dsimp only [sign_aux]; rw [if_neg hℓL]
          rw [hsig_eq] at hc_s
          have hno := hno_opp ℓ hℓ hℓ_nloc
          by_cases hm12 : ℓ ∣ r₁ - 1 ∨ ℓ ∣ r₂ - 1
          · simp only [decide_eq_true hm12, ↓reduceIte] at hc_s
            have hnp : ¬ ℓ ∣ r + 1 := fun hp => by
              rcases hm12 with hm1 | hm2 <;> rcases hr with hr1 | hr2
              · rw [hr1] at hp
                have h2 : ℓ ∣ (r₁ + 1) - (r₁ - 1) := Nat.dvd_sub hp hm1
                rw [show r₁ + 1 - (r₁ - 1) = 2 by omega] at h2
                exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
              · rw [hr2] at hp; exact hno.1 ⟨hm1, hp⟩
              · rw [hr1] at hp; exact hno.2 ⟨hp, hm2⟩
              · rw [hr2] at hp
                have h2 : ℓ ∣ (r₂ + 1) - (r₂ - 1) := Nat.dvd_sub hp hm2
                rw [show r₂ + 1 - (r₂ - 1) = 2 by omega] at h2
                exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
            exact (hc_s.of_dvd (pow_dvd_pow ℓ hv_K)).trans (hmod_sign.1 hnp).symm
          · simp only [decide_eq_false hm12, Bool.false_eq_true, ↓reduceIte] at hc_s
            have hnm : ¬ ℓ ∣ r - 1 := fun hm => hm12 (by rcases hr with rfl | rfl; exact Or.inl hm; exact Or.inr hm)
            exact (hc_s.of_dvd (pow_dvd_pow ℓ hv_K)).trans (hmod_sign.2 hnm).symm
      · rw [Nat.factorization_eq_zero_of_not_dvd hdiv, pow_zero]
        exact ⟨one_dvd _, Nat.modEq_one⟩
    exact ⟨(hsingle r₁ (Or.inl rfl)).1, (hsingle r₁ (Or.inl rfl)).2,
      (hsingle r₂ (Or.inr rfl)).1, (hsingle r₂ (Or.inr rfl)).2⟩
  -- Verify Coprime f D_aux for every f ∈ v₀
  have hv₀_copD : ∀ f ∈ v₀, Nat.Coprime f D_aux := fun f hf => by
    have hm := rd.hmem f (Finset.mem_union_left _ (hv₀_F hf))
    have hf_pr := hm.1
    refine hf_pr.coprime_iff_not_dvd.mpr fun hd => ?_
    have hf_S : f ∈ S_aux := hD_pf ▸ Nat.mem_primeFactors.mpr ⟨hf_pr, hd, hD_pos.ne'⟩
    have hf_nloc : f ∉ loc := fun hl => hf_pr.not_dvd_one
      ((Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors (hloc_H ▸ hl))).trans (by rw [(hv₀_copH f hf).gcd_eq_one]))
    rcases Finset.mem_union.mp hf_S with h1 | hK
    · rcases Finset.mem_union.mp h1 with hl | hr12
      · exact hf_nloc hl
      · rcases Finset.mem_insert.mp hr12 with rfl | h2
        · linarith only [hm.2.2.1, hx_lt_R₀2, hr1_gt]
        · rw [Finset.mem_singleton.mp h2] at hm; linarith only [hm.2.2.1, hx_lt_R₀2, hr2_gt]
    · have hf_K : f ∣ K_aux := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hK).1
      have hf2 : 2 < f := by
        have : (2 : ℝ) < (f : ℝ) := by linarith only [hm.2.1, hx100]
        exact_mod_cast this
      have hfz : (f : ℝ) ≤ z₀ := hm.2.2.1.trans (by linarith only [hx_le_z₀])
      have hfs := (hforb_small f hf_pr hf_nloc hfz).1 hf
      rcases hf_pr.dvd_mul.mp hf_K with h1 | hr2sq
      · rcases hf_pr.dvd_mul.mp h1 with hL | hr1sq
        · linarith only [hLstar_prime_le f hf_pr hf2 hL, hm.2.1]
        · rw [← Williams.Local.prod_neighbors (by omega : 1 ≤ r₁)] at hr1sq
          rcases hf_pr.dvd_mul.mp hr1sq with hm1 | hp1
          · exact hfs.1 hm1
          · exact hfs.2.1 hp1
      · rw [← Williams.Local.prod_neighbors (by omega : 1 ≤ r₂)] at hr2sq
        rcases hf_pr.dvd_mul.mp hr2sq with hm2 | hp2
        · exact hfs.2.2.1 hm2
        · exact hfs.2.2.2 hp2
  -- Bound log D_aux ≤ log H + log Lstar + 3 log r₁ + 3 log r₂!
  have hD_log : Real.log (D_aux : ℝ) ≤
      Real.log (lp.H : ℝ) + Real.log (Lstar : ℝ) + 3 * Real.log (r₁ : ℝ) + 3 * Real.log (r₂ : ℝ) := by
    have hHr1_pos : 0 < lp.H * r₁ := Nat.mul_pos lp.H_pos hr1_pr.pos
    have hHr12_pos : 0 < lp.H * r₁ * r₂ := Nat.mul_pos hHr1_pos hr2_pr.pos
    have hprod_pos : 0 < lp.H * r₁ * r₂ * K_aux := Nat.mul_pos hHr12_pos hK_pos
    have hD_dvd_prod : D_aux ∣ lp.H * r₁ * r₂ * K_aux := by
      rw [← Nat.factorization_le_iff_dvd hD_pos.ne' hprod_pos.ne']
      intro ℓ
      by_cases hℓ : ℓ ∈ S_aux
      · rw [hD_fac ℓ hℓ, Nat.factorization_mul hHr12_pos.ne' hK_pos.ne',
          Nat.factorization_mul hHr1_pos.ne' hr2_pr.ne_zero,
          Nat.factorization_mul lp.H_pos.ne' hr1_pr.ne_zero,
          Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
        dsimp only [e_aux]
        split_ifs with h1 h2
        · omega
        · rcases h2 with rfl | rfl
          · rw [hr1_pr.factorization, Finsupp.single_eq_same]; omega
          · rw [hr2_pr.factorization, Finsupp.single_eq_same]; omega
        · omega
      · by_cases hpr : ℓ.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hℓ (hD_pf ▸ Nat.mem_primeFactors.mpr ⟨hpr, hd, hD_pos.ne'⟩)]
          exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]
          exact Nat.zero_le _
    have hK_le : (K_aux : ℝ) ≤ (Lstar : ℝ) * (r₁ : ℝ) ^ 2 * (r₂ : ℝ) ^ 2 := by
      have h1 : K_aux ≤ Lstar * r₁ ^ 2 * r₂ ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Lstar (Nat.sub_le _ 1)) (Nat.sub_le _ 1)
      exact_mod_cast h1
    have hD_le : (D_aux : ℝ) ≤ (lp.H : ℝ) * (Lstar : ℝ) * (r₁ : ℝ) ^ 3 * (r₂ : ℝ) ^ 3 := by
      have h1 : (D_aux : ℝ) ≤ (lp.H : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) * (K_aux : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hprod_pos hD_dvd_prod
      have hnn : 0 ≤ (lp.H : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hK_le hnn
      linarith only [h1, h2]
    have hH_neR : (lp.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr lp.H_pos.ne'
    have hL_neR : (Lstar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLstar_pos.ne'
    have hr1_neR : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1_pr.ne_zero
    have hr2_neR : (r₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr2_pr.ne_zero
    calc Real.log (D_aux : ℝ)
        ≤ Real.log ((lp.H : ℝ) * (Lstar : ℝ) * (r₁ : ℝ) ^ 3 * (r₂ : ℝ) ^ 3) :=
          Real.log_le_log (Nat.cast_pos.mpr hD_pos) hD_le
      _ = Real.log (lp.H : ℝ) + Real.log (Lstar : ℝ) + 3 * Real.log (r₁ : ℝ) + 3 * Real.log (r₂ : ℝ) := by
          rw [Real.log_mul (mul_ne_zero (mul_ne_zero hH_neR hL_neR) (pow_ne_zero 3 hr1_neR)) (pow_ne_zero 3 hr2_neR),
            Real.log_mul (mul_ne_zero hH_neR hL_neR) (pow_ne_zero 3 hr1_neR),
            Real.log_mul hH_neR hL_neR, Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨D_aux, c_aux, hD_pos, hc_cop, hH_dvd, hr1_dvd, hr2_dvd, hc_H, hc_r1, hc_r2,
    fun ℓ hℓK hℓ_nloc => ⟨(hK_out_spec ℓ hℓK hℓ_nloc).1, by
      have h := (hK_out_spec ℓ hℓK hℓ_nloc).2
      cases hsg : sign_aux ℓ
      · right; simpa only [hsg, Bool.false_eq_true, ↓reduceIte] using h
      · left; simpa only [hsg, ↓reduceIte] using h⟩,
    fun p hp ℓ hℓ hℓ_nloc => hlist_align p (Finset.mem_union_left _ hp) ((p ^ 2 - 1).factorization ℓ) ℓ hℓ hℓ_nloc
      ((Nat.ordProj_dvd (p ^ 2 - 1) ℓ).trans ((Finset.dvd_lcm hp).trans (Nat.dvd_lcm_left _ _))) le_rfl,
    fun p hp ℓ hℓ hℓ_nloc => hlist_align p (Finset.mem_union_right _ hp)
      (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ) ℓ hℓ hℓ_nloc
      ((Nat.ordProj_dvd _ ℓ).trans ((Finset.dvd_lcm hp).trans (Nat.dvd_lcm_right _ _)))
      ((Nat.factorization_le_iff_dvd
        (Nat.div_pos (Nat.le_of_dvd (by
            have h2 := (rd.hmem p (Finset.mem_union_right _ hp)).1.two_le
            have h4 : 4 ≤ p ^ 2 := by nlinarith
            omega)
          ((bigPart_dvd x 40 gamma0 p).trans (by
            have hpm := (rd.hmem p (Finset.mem_union_right _ hp)).1
            rw [← Williams.Local.prod_neighbors hpm.one_lt.le]; exact dvd_mul_left _ _)))
          (bigPart_pos x 40 gamma0 p)).ne'
        (by
          have h2 := (rd.hmem p (Finset.mem_union_right _ hp)).1.two_le
          have h4 : 4 ≤ p ^ 2 := by nlinarith
          omega)).mpr
        (Nat.div_dvd_of_dvd ((bigPart_dvd x 40 gamma0 p).trans (by
          have hpm := (rd.hmem p (Finset.mem_union_right _ hp)).1
          rw [← Williams.Local.prod_neighbors hpm.one_lt.le]; exact dvd_mul_left _ _))) ℓ),
    hri_align, hv₀_copD, hD_log⟩

/-- **Section 8.3 actual modulus `M` (`aux_modulus_props`)**:
Given `p₀` from `choose_auxiliary_prime` satisfying `p₀ ≡ c_aux [MOD D_aux]`, defines
`M = lp.H * ∏_{ℓ ∣ p₀^2 - 1, ℓ ∉ loc} ℓ^(v_ℓ(p₀^2 - 1))` (eq. (8.5)) and proves
`sPart loc M = lp.H`, `rd.L ∣ M`, `Coprime r₁ M`, `Coprime r₂ M`, `Coprime f M` (`f ∈ v₀`),
`log M ≤ log H + 2 log p₀`, and alignment of `p₀` with every `p ∈ F ∪ P_rem ∪ {r₁, r₂}`
modulo every non-`loc` prime power of `(p^2 - 1)` or `(p^2 - 1) / Q_p`. -/
private lemma aux_modulus_props
    {ν k : ℕ} (lp : LocalPrescription ν k)
    {x : ℝ} {rd : ReserveData x lp.g (lp.B / lp.g) (gamma0 / 4) gamma0 40 false 0}
    (hr_eq1 : rd.r = 1)
    {D_aux c_aux r₁ r₂ p₀ : ℕ} {v₀ : Finset ℕ}
    (hr1_pr : r₁.Prime) (hr2_pr : r₂.Prime) (hr1_ge50 : 50 ≤ r₁) (hr2_ge50 : 50 ≤ r₂)
    (hr1_copH : Nat.Coprime r₁ lp.H) (hr2_copH : Nat.Coprime r₂ lp.H)
    (hv₀_pr : ∀ f ∈ v₀, f.Prime) (hv₀_copH : ∀ f ∈ v₀, Nat.Coprime f lp.H)
    (_hD_pos : 0 < D_aux) (_hH_D : lp.H ∣ D_aux) (hr1_D : r₁ ∣ D_aux) (hr2_D : r₂ ∣ D_aux)
    (hc_r1 : c_aux ≡ 2 [MOD r₁]) (hc_r2 : c_aux ≡ 2 [MOD r₂])
    (hK_out : ∀ ℓ ∈ (universalLcm x 40 gamma0 rd.F rd.P_rem * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)).primeFactors,
      ℓ ∉ lp.B.primeFactors →
      ℓ ^ ((universalLcm x 40 gamma0 rd.F rd.P_rem * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)).factorization ℓ) ∣ D_aux ∧
      (c_aux ≡ 1 [MOD ℓ ^ ((universalLcm x 40 gamma0 rd.F rd.P_rem * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)).factorization ℓ)] ∨
       c_aux ≡ ℓ ^ ((universalLcm x 40 gamma0 rd.F rd.P_rem * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)).factorization ℓ) - 1
         [MOD ℓ ^ ((universalLcm x 40 gamma0 rd.F rd.P_rem * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)).factorization ℓ)]))
    (hF_align : ∀ p ∈ rd.F, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ ((p ^ 2 - 1).factorization ℓ) ∣ D_aux ∧ c_aux ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)])
    (hP_align : ∀ p ∈ rd.P_rem, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ) ∣ D_aux ∧
      c_aux ≡ p [MOD ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ)])
    (hri_align : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ) ∣ D_aux ∧ c_aux ≡ r₁ [MOD ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ)] ∧
      ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ) ∣ D_aux ∧ c_aux ≡ r₂ [MOD ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ)])
    (_hp₀_pr : p₀.Prime) (hp₀_ge50 : 50 ≤ p₀) (hp₀_mod : p₀ ≡ c_aux [MOD D_aux])
    (hp₀_avoid : ∀ f ∈ v₀, ¬ f ∣ p₀ - 1 ∧ ¬ f ∣ p₀ + 1) :
    let loc := lp.B.primeFactors
    let M_out := ∏ ℓ ∈ (p₀ ^ 2 - 1).primeFactors.filter (· ∉ loc), ℓ ^ ((p₀ ^ 2 - 1).factorization ℓ)
    let M := lp.H * M_out
    0 < M ∧ lp.H ∣ M ∧ M / lp.H = M_out ∧ sPart loc M = lp.H ∧ rd.L ∣ M ∧
    Nat.Coprime r₁ M ∧ Nat.Coprime r₂ M ∧ (∀ f ∈ v₀, Nat.Coprime f M) ∧
    Real.log (M : ℝ) ≤ Real.log (lp.H : ℝ) + 2 * Real.log (p₀ : ℝ) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc → ℓ ^ ((p₀ ^ 2 - 1).factorization ℓ) ∣ M_out) ∧
    (∀ p ∈ rd.F, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
      ℓ ^ ((p ^ 2 - 1).factorization ℓ) ∣ M_out ∧ p₀ ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)]) ∧
    (∀ p ∈ rd.P_rem, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
      ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ) ∣ M_out ∧
      p₀ ≡ p [MOD ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ)]) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc →
      ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ) ∣ M_out ∧ p₀ ≡ r₁ [MOD ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ)] ∧
      ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ) ∣ M_out ∧ p₀ ≡ r₂ [MOD ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ)]) := by
  intro loc M_out M
  have hloc_H : loc = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
  have hgD_eq : lp.g * (lp.B / lp.g) = lp.B := Nat.mul_div_cancel' lp.g_dvd_B
  have hp0_sq_ge : 2500 ≤ p₀ ^ 2 := by nlinarith only [hp₀_ge50]
  have hp0_sq_pos : 0 < p₀ ^ 2 - 1 := by omega
  have hMout_pos : 0 < M_out := Finset.prod_pos fun ℓ hℓ => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos _
  have hM_pos : 0 < M := Nat.mul_pos lp.H_pos hMout_pos
  have hM_div : M / lp.H = M_out := Nat.mul_div_cancel_left M_out lp.H_pos
  have hMout_dvd_p0 : M_out ∣ p₀ ^ 2 - 1 := by
    have h1 : (∏ ℓ ∈ (p₀ ^ 2 - 1).primeFactors, ℓ ^ ((p₀ ^ 2 - 1).factorization ℓ)) = p₀ ^ 2 - 1 := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hp0_sq_pos.ne'
    rw [← h1]; exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hMout_fac_loc : ∀ ℓ ∈ loc, M_out.factorization ℓ = 0 := fun ℓ hℓ => by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hpr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    obtain ⟨q, hq, hℓq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hd
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hEq := (Nat.prime_dvd_prime_iff_eq hpr hqp).mp (hpr.dvd_of_dvd_pow hℓq)
    exact (Finset.mem_filter.mp hq).2 (hEq ▸ hℓ)
  have hsPart_M : sPart loc M = lp.H := by
    apply Nat.eq_of_factorization_eq (sPart_pos loc M).ne' lp.H_pos.ne'
    intro ℓ
    by_cases hℓ : ℓ ∈ loc
    · have hpr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      rw [sPart_factorization_eq hℓ hpr, Nat.factorization_mul lp.H_pos.ne' hMout_pos.ne',
        Finsupp.add_apply, hMout_fac_loc ℓ hℓ, add_zero]
    · rw [sPart_factorization_eq_zero hℓ]
      by_cases hpr : ℓ.Prime
      · exact (Nat.factorization_eq_zero_of_not_dvd fun hd => hℓ (hloc_H ▸ Nat.mem_primeFactors.mpr ⟨hpr, hd, lp.H_pos.ne'⟩)).symm
      · exact (Nat.factorization_eq_zero_of_not_prime lp.H hpr).symm
  -- Every non-loc prime power of p₀^2 - 1 divides M_out
  have hp0_nonloc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ loc → ℓ ^ ((p₀ ^ 2 - 1).factorization ℓ) ∣ M_out := by
    intro ℓ hℓ hℓ_nloc
    by_cases hd : ℓ ∣ p₀ ^ 2 - 1
    · exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ, hd, hp0_sq_pos.ne'⟩, hℓ_nloc⟩)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]; exact one_dvd _
  -- Every non-loc prime power of K_aux divides M_out (since p₀ ≡ ±1 [MOD ℓ^e] ⇒ ℓ^e ∣ p₀^2 - 1)!
  set K_aux := universalLcm x 40 gamma0 rd.F rd.P_rem * (r₁ ^ 2 - 1) * (r₂ ^ 2 - 1)
  have hr1_sq_ge : 2500 ≤ r₁ ^ 2 := by nlinarith only [hr1_ge50]
  have hr2_sq_ge : 2500 ≤ r₂ ^ 2 := by nlinarith only [hr2_ge50]
  have hK_pos : 0 < K_aux := Nat.mul_pos (Nat.mul_pos rd.hLstar_pos (by omega)) (by omega)
  have hK_nonloc_Mout : ∀ ℓ ∈ K_aux.primeFactors, ℓ ∉ loc → ℓ ^ (K_aux.factorization ℓ) ∣ M_out := by
    intro ℓ hℓK hℓ_nloc
    have hℓ := Nat.prime_of_mem_primeFactors hℓK
    obtain ⟨hd_D, hpm⟩ := hK_out ℓ hℓK hℓ_nloc
    have hp0_e : p₀ ≡ c_aux [MOD ℓ ^ (K_aux.factorization ℓ)] := hp₀_mod.of_dvd hd_D
    have hdiv_sq : ℓ ^ (K_aux.factorization ℓ) ∣ p₀ ^ 2 - 1 := by
      have hp0_sq_1 : p₀ ^ 2 ≡ 1 [MOD ℓ ^ (K_aux.factorization ℓ)] := by
        rcases hpm with h1 | hm1
        · simpa using (hp0_e.trans h1).pow 2
        · have h1 := (hp0_e.trans hm1).pow 2
          have h2 : (ℓ ^ (K_aux.factorization ℓ) - 1) ^ 2 ≡ 1 [MOD ℓ ^ (K_aux.factorization ℓ)] := by
            rw [Nat.modEq_iff_dvd]
            have hge1 : 1 ≤ ℓ ^ (K_aux.factorization ℓ) := Nat.one_le_pow _ ℓ hℓ.pos
            refine ⟨2 - (ℓ ^ (K_aux.factorization ℓ) : ℤ), ?_⟩
            rw [Nat.cast_pow, Int.ofNat_sub hge1]; push_cast; ring
          exact h1.trans h2
      exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ p₀ ^ 2)).mp hp0_sq_1.symm
    have hle := (hℓ.pow_dvd_iff_le_factorization hp0_sq_pos.ne').mp hdiv_sq
    exact (pow_dvd_pow ℓ hle).trans (hp0_nonloc ℓ hℓ hℓ_nloc)
  -- Deduce rd.L ∣ M!
  have hL_dvd_M : rd.L ∣ M := by
    have hL_eq : rd.L = rd.A₀ := by rw [rd.hL_eq, hr_eq1, mul_one]
    have hL_dvd_K : rd.L ∣ K_aux :=
      hL_eq ▸ rd.hA₀_dvd_Lstar.trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hL_cop_B : Nat.Coprime rd.L lp.B := by simpa only [hgD_eq] using rd.hL_cop
    have hL_dvd_Mout : rd.L ∣ M_out := by
      rw [← Nat.factorization_le_iff_dvd rd.hL_pos.ne' hMout_pos.ne']
      intro ℓ
      by_cases hℓ_L : ℓ ∣ rd.L
      · by_cases hℓ_pr : ℓ.Prime
        · have hℓ_nloc : ℓ ∉ loc := fun hl => hℓ_pr.not_dvd_one
            ((Nat.dvd_gcd hℓ_L (Nat.dvd_of_mem_primeFactors hl)).trans (by rw [hL_cop_B.gcd_eq_one]))
          have hℓ_K : ℓ ∈ K_aux.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_L.trans hL_dvd_K, hK_pos.ne'⟩
          have hle1 := (Nat.factorization_le_iff_dvd rd.hL_pos.ne' hK_pos.ne').mpr hL_dvd_K ℓ
          have hle2 := (hℓ_pr.pow_dvd_iff_le_factorization hMout_pos.ne').mp (hK_nonloc_Mout ℓ hℓ_K hℓ_nloc)
          exact hle1.trans hle2
        · rw [Nat.factorization_eq_zero_of_not_prime _ hℓ_pr]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_dvd hℓ_L]; exact Nat.zero_le _
    exact hL_dvd_Mout.trans (dvd_mul_left _ _)
  -- Coprimality of r₁, r₂, v₀ with M
  have hr1_copM : Nat.Coprime r₁ M := by
    refine hr1_copH.mul_right (hr1_pr.coprime_iff_not_dvd.mpr fun hd => ?_)
    have hd_sq : r₁ ∣ p₀ ^ 2 - 1 := hd.trans hMout_dvd_p0
    have hmod : p₀ ≡ 2 [MOD r₁] := (hp₀_mod.of_dvd hr1_D).trans hc_r1
    have hsq : p₀ ^ 2 - 1 ≡ 3 [MOD r₁] := by
      have h1 := hmod.pow 2
      rw [Nat.modEq_iff_dvd] at h1 ⊢
      rw [Int.ofNat_sub (by omega : 1 ≤ p₀ ^ 2)]
      convert h1 using 1; push_cast; ring
    have hr3 : r₁ ∣ 3 := Nat.modEq_zero_iff_dvd.mp (hsq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd_sq))
    exact absurd (Nat.le_of_dvd (by decide) hr3) (by omega)
  have hr2_copM : Nat.Coprime r₂ M := by
    refine hr2_copH.mul_right (hr2_pr.coprime_iff_not_dvd.mpr fun hd => ?_)
    have hd_sq : r₂ ∣ p₀ ^ 2 - 1 := hd.trans hMout_dvd_p0
    have hmod : p₀ ≡ 2 [MOD r₂] := (hp₀_mod.of_dvd hr2_D).trans hc_r2
    have hsq : p₀ ^ 2 - 1 ≡ 3 [MOD r₂] := by
      have h1 := hmod.pow 2
      rw [Nat.modEq_iff_dvd] at h1 ⊢
      rw [Int.ofNat_sub (by omega : 1 ≤ p₀ ^ 2)]
      convert h1 using 1; push_cast; ring
    have hr3 : r₂ ∣ 3 := Nat.modEq_zero_iff_dvd.mp (hsq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd_sq))
    exact absurd (Nat.le_of_dvd (by decide) hr3) (by omega)
  have hv₀_copM : ∀ f ∈ v₀, Nat.Coprime f M := fun f hf => by
    refine (hv₀_copH f hf).mul_right ((hv₀_pr f hf).coprime_iff_not_dvd.mpr fun hd => ?_)
    have hd_sq : f ∣ p₀ ^ 2 - 1 := hd.trans hMout_dvd_p0
    rw [← Williams.Local.prod_neighbors (by omega : 1 ≤ p₀)] at hd_sq
    rcases (hv₀_pr f hf).dvd_mul.mp hd_sq with hm | hp
    · exact (hp₀_avoid f hf).1 hm
    · exact (hp₀_avoid f hf).2 hp
  -- Bound log M ≤ log H + 2 log p₀
  have hM_log : Real.log (M : ℝ) ≤ Real.log (lp.H : ℝ) + 2 * Real.log (p₀ : ℝ) := by
    have hMout_le : (M_out : ℝ) ≤ (p₀ : ℝ) ^ 2 := by
      have h1 : M_out ≤ p₀ ^ 2 := (Nat.le_of_dvd hp0_sq_pos hMout_dvd_p0).trans (Nat.sub_le _ 1)
      exact_mod_cast h1
    have hM_le : (M : ℝ) ≤ (lp.H : ℝ) * (p₀ : ℝ) ^ 2 := by
      rw [show (M : ℝ) = (lp.H : ℝ) * (M_out : ℝ) by dsimp only [M]; push_cast; rfl]
      exact mul_le_mul_of_nonneg_left hMout_le (Nat.cast_nonneg _)
    calc Real.log (M : ℝ) ≤ Real.log ((lp.H : ℝ) * (p₀ : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hM_pos) hM_le
      _ = Real.log (lp.H : ℝ) + 2 * Real.log (p₀ : ℝ) := by
          rw [Real.log_mul (Nat.cast_ne_zero.mpr lp.H_pos.ne') (by positivity), Real.log_pow]; push_cast; rfl
  -- Alignment transfer helper: whenever ℓ^v ∣ D_aux, ℓ^v ∣ K_aux, and c_aux ≡ p [MOD ℓ^v], we get ℓ^v ∣ M_out ∧ p₀ ≡ p [MOD ℓ^v]
  have htrans : ∀ {v p ℓ : ℕ}, ℓ.Prime → ℓ ∉ loc → ℓ ^ v ∣ D_aux → ℓ ^ v ∣ K_aux → c_aux ≡ p [MOD ℓ ^ v] →
      ℓ ^ v ∣ M_out ∧ p₀ ≡ p [MOD ℓ ^ v] := by
    intro v p ℓ hℓ hℓ_nloc hD hK hc
    refine ⟨?_, (hp₀_mod.of_dvd hD).trans hc⟩
    by_cases hv0 : v = 0
    · subst hv0; simp
    have hℓ_K : ℓ ∈ K_aux.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, (dvd_pow_self ℓ hv0).trans hK, hK_pos.ne'⟩
    have hle := (hℓ.pow_dvd_iff_le_factorization hK_pos.ne').mp hK
    exact (pow_dvd_pow ℓ hle).trans (hK_nonloc_Mout ℓ hℓ_K hℓ_nloc)
  refine ⟨hM_pos, dvd_mul_right _ _, hM_div, hsPart_M, hL_dvd_M, hr1_copM, hr2_copM, hv₀_copM, hM_log, hp0_nonloc,
    fun p hp ℓ hℓ hℓ_nloc => htrans hℓ hℓ_nloc (hF_align p hp ℓ hℓ hℓ_nloc).1
      ((Nat.ordProj_dvd (p ^ 2 - 1) ℓ).trans (((Finset.dvd_lcm hp).trans (Nat.dvd_lcm_left _ _)).trans
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
      (hF_align p hp ℓ hℓ hℓ_nloc).2,
    fun p hp ℓ hℓ hℓ_nloc => htrans hℓ hℓ_nloc (hP_align p hp ℓ hℓ hℓ_nloc).1
      ((Nat.ordProj_dvd _ ℓ).trans (((Finset.dvd_lcm hp).trans (Nat.dvd_lcm_right _ _)).trans
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
      (hP_align p hp ℓ hℓ hℓ_nloc).2,
    fun ℓ hℓ hℓ_nloc => ⟨
      (htrans hℓ hℓ_nloc (hri_align ℓ hℓ hℓ_nloc).1
        ((Nat.ordProj_dvd (r₁ ^ 2 - 1) ℓ).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
        (hri_align ℓ hℓ hℓ_nloc).2.1).1,
      (htrans hℓ hℓ_nloc (hri_align ℓ hℓ hℓ_nloc).1
        ((Nat.ordProj_dvd (r₁ ^ 2 - 1) ℓ).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
        (hri_align ℓ hℓ hℓ_nloc).2.1).2,
      (htrans hℓ hℓ_nloc (hri_align ℓ hℓ hℓ_nloc).2.2.1
        ((Nat.ordProj_dvd (r₂ ^ 2 - 1) ℓ).trans (dvd_mul_left _ _))
        (hri_align ℓ hℓ hℓ_nloc).2.2.2).1,
      (htrans hℓ hℓ_nloc (hri_align ℓ hℓ hℓ_nloc).2.2.1
        ((Nat.ordProj_dvd (r₂ ^ 2 - 1) ℓ).trans (dvd_mul_left _ _))
        (hri_align ℓ hℓ hℓ_nloc).2.2.2).2⟩⟩

/-- **Section 8.3 output verification (`verify_williams_output`)**:
Purely arithmetic verification that `n = lp.d * p₀ * r₁ * r₂ * (∏ v_set) * (∏ u_set)`
assembled from `aux_modulus_props` and `prop_assembly` lies in `InW ν`, has exact prime
length `k`, satisfies `lp.d ∣ n`, `n / lp.d ≡ lp.U b [MOD lp.H]`, carries the exact prime-class
decomposition, and has `n.primeFactors ∩ B_pool ⊆ v₀` with `(v₀ \ (n.primeFactors ∩ B_pool)).card = (v₀ \ v_set).card`. -/
private lemma verify_williams_output
    {ν k : ℕ} (hν : ν = 1 ∨ ν = 2) (lp : LocalPrescription ν k) {b : ℕ} (hb : b ∈ lp.Ω)
    {x : ℝ} (hx100 : 100 ≤ x)
    {M M_out p₀ r₁ r₂ : ℕ} {v_set u_set B_pool v₀ : Finset ℕ}
    (hM_pos : 0 < M) (hH_M : lp.H ∣ M) (hM_div : M / lp.H = M_out)
    (hsPart_M : sPart lp.B.primeFactors M = lp.H)
    (hd_lt_half : ∀ q ∈ lp.d.primeFactors, (q : ℝ) ≤ x / 2)
    (hp₀_pr : p₀.Prime) (hr1_pr : r₁.Prime) (hr2_pr : r₂.Prime)
    (hr_ne : r₁ ≠ r₂) (hr1_gt_x : x < (r₁ : ℝ)) (hr2_gt_x : x < (r₂ : ℝ))
    (hp₀_gt_r1 : r₁ < p₀) (hp₀_gt_r2 : r₂ < p₀)
    (hp₀_H : p₀ ≡ lp.c₀ b [MOD lp.H]) (hr1_B : r₁ ≡ lp.a₁ b [MOD lp.B]) (hr2_B : r₂ ≡ lp.a₂ b [MOD lp.B])
    (hr1_copM : Nat.Coprime r₁ M) (hr2_copM : Nat.Coprime r₂ M)
    (hv_pr : ∀ p ∈ v_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B])
    (hu_pr : ∀ p ∈ u_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B])
    (hdisj_vu : Disjoint v_set u_set)
    (hB_pool_range : ∀ p ∈ B_pool, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x) (hB_pool_disj_u : Disjoint B_pool u_set)
    (hv_diff_out : Disjoint (v_set \ v₀) B_pool)
    (hv₀_sub_B : v₀ ⊆ B_pool)
    (hlen : lp.d.primeFactors.card + 3 + v_set.card + u_set.card = k)
    (hp0_nonloc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors → ℓ ^ ((p₀ ^ 2 - 1).factorization ℓ) ∣ M_out)
    (hv_align : ∀ p ∈ v_set, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ ((p ^ 2 - 1).factorization ℓ) ∣ M_out ∧ p₀ ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)])
    (hu_align : ∀ p ∈ u_set, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ) ∣ M_out ∧
      p₀ ≡ p [MOD ℓ ^ (((p ^ 2 - 1) / bigPart x 40 gamma0 p).factorization ℓ)])
    (hu_Q_sqfree : ∀ p ∈ u_set, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ bigPart x 40 gamma0 p → 2 < ℓ ∧ ¬ ℓ ^ 2 ∣ p + 1)
    (hri_align : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ) ∣ M_out ∧ p₀ ≡ r₁ [MOD ℓ ^ ((r₁ ^ 2 - 1).factorization ℓ)] ∧
      ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ) ∣ M_out ∧ p₀ ≡ r₂ [MOD ℓ ^ ((r₂ ^ 2 - 1).factorization ℓ)])
    (hvu_modM :
      letI : NeZero M := ⟨hM_pos.ne'⟩
      let hloc_H : lp.B.primeFactors = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
      let hd_pos : 0 < lp.d := Nat.pos_of_ne_zero lp.d_sf.ne_zero
      let Y_M := targetUnit lp.H_pos hM_pos hloc_H hsPart_M (lp.S_eq_B ▸ lp.d_sub_S) hd_pos (lp.U_coprime b hb) (lp.c₀_coprime b hb)
      let r₁₂_M : (ZMod M)ˣ := ZMod.unitOfCoprime (r₁ * r₂) (hr1_copM.mul_left hr2_copM)
      (∏ p ∈ v_set, (p : ZMod M)) * (∏ p ∈ u_set, (p : ZMod M)) = ((Y_M * r₁₂_M⁻¹ : (ZMod M)ˣ) : ZMod M))
    (hu_Q_dvd : ∀ p ∈ u_set, bigPart x 40 gamma0 p ∣
      lp.d * p₀ * r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) + 1) :
    let n := lp.d * p₀ * r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q)
    InW ν n ∧ n.primeFactors.card = k ∧
    lp.d ∣ n ∧ n / lp.d ≡ lp.U b [MOD lp.H] ∧ Nat.Coprime lp.d (n / lp.d) ∧
    p₀ ∈ (n / lp.d).primeFactors ∧ r₁ ∈ (n / lp.d).primeFactors ∧ r₂ ∈ (n / lp.d).primeFactors ∧
    p₀ ≠ r₁ ∧ p₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
    (∀ p ∈ (n / lp.d).primeFactors, x / 2 < (p : ℝ) ∧
      (p ≠ p₀ → p ≠ r₁ → p ≠ r₂ → p ≡ b [MOD lp.B])) ∧
    n.primeFactors ∩ B_pool ⊆ v₀ ∧
    (v₀ \ (n.primeFactors ∩ B_pool)).card = (v₀ \ v_set).card := by
  intro n
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  haveI : NeZero lp.H := ⟨lp.H_pos.ne'⟩
  have hMout_pos : 0 < M_out := by
    rw [← hM_div]; exact Nat.div_pos (Nat.le_of_dvd hM_pos hH_M) lp.H_pos
  haveI : NeZero M_out := ⟨hMout_pos.ne'⟩
  have hloc_H : lp.B.primeFactors = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
  have hd_pos : 0 < lp.d := Nat.pos_of_ne_zero lp.d_sf.ne_zero
  have hd_sub : lp.d.primeFactors ⊆ lp.B.primeFactors := lp.S_eq_B ▸ lp.d_sub_S
  -- Step 1: Factorization, squarefreeness, oddness, and length of n
  set P_new : Finset ℕ := {p₀, r₁, r₂} ∪ v_set ∪ u_set
  have hp0_ne1 : p₀ ≠ r₁ := by omega
  have hp0_ne2 : p₀ ≠ r₂ := by omega
  have hnew_pr : ∀ p ∈ P_new, p.Prime ∧ x / 2 < (p : ℝ) := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | hu
    · rcases Finset.mem_union.mp h1 with h3 | hv
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with hp0 | hr1 | hr2
        · rw [hp0]; exact ⟨hp₀_pr, by
            have hlt : (r₁ : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_gt_r1
            linarith only [hlt, hr1_gt_x, hx100]⟩
        · rw [hr1]; exact ⟨hr1_pr, by linarith only [hr1_gt_x, hx100]⟩
        · rw [hr2]; exact ⟨hr2_pr, by linarith only [hr2_gt_x, hx100]⟩
      · exact ⟨(hv_pr p hv).1, (hv_pr p hv).2.1⟩
    · exact ⟨(hu_pr p hu).1, (hu_pr p hu).2.1⟩
  have hdisj_3v : Disjoint ({p₀, r₁, r₂} : Finset ℕ) v_set := Finset.disjoint_left.mpr fun p h3 hv => by
    have hle := (hv_pr p hv).2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with hp0 | hr1 | hr2
    · rw [hp0] at hle
      have hlt : (r₁ : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_gt_r1
      linarith only [hlt, hr1_gt_x, hle]
    · rw [hr1] at hle; linarith only [hr1_gt_x, hle]
    · rw [hr2] at hle; linarith only [hr2_gt_x, hle]
  have hdisj_3u : Disjoint ({p₀, r₁, r₂} : Finset ℕ) u_set := Finset.disjoint_left.mpr fun p h3 hu => by
    have hle := (hu_pr p hu).2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with hp0 | hr1 | hr2
    · rw [hp0] at hle
      have hlt : (r₁ : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_gt_r1
      linarith only [hlt, hr1_gt_x, hle]
    · rw [hr1] at hle; linarith only [hr1_gt_x, hle]
    · rw [hr2] at hle; linarith only [hr2_gt_x, hle]
  have hdisj_d_new : Disjoint lp.d.primeFactors P_new := Finset.disjoint_left.mpr fun p hpd hpn =>
    by linarith only [hd_lt_half p hpd, (hnew_pr p hpn).2]
  have hprod_new : ∏ p ∈ P_new, p = p₀ * r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) := by
    dsimp only [P_new]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_3u, hdisj_vu⟩),
      Finset.prod_union hdisj_3v,
      Finset.prod_insert (by simp [hp0_ne1, hp0_ne2]),
      Finset.prod_insert (by simp [hr_ne]), Finset.prod_singleton]
    ring
  have hn_eq : n = lp.d * ∏ p ∈ P_new, p := by rw [hprod_new]; dsimp only [n]; ring
  have hcop_d_new : Nat.Coprime lp.d (∏ p ∈ P_new, p) := by
    rw [← Nat.prod_primeFactors_of_squarefree lp.d_sf]
    refine Nat.Coprime.prod_left fun q hq => Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) (hnew_pr p hp).1).mpr fun hEq =>
        Finset.disjoint_left.mp hdisj_d_new hq (hEq ▸ hp)
  have hsf_new : Squarefree (∏ p ∈ P_new, p) := squarefree_prod_primes P_new fun p hp => (hnew_pr p hp).1
  have hpf_new : (∏ p ∈ P_new, p).primeFactors = P_new := primeFactors_prod_primes P_new fun p hp => (hnew_pr p hp).1
  have hn_sf : Squarefree n := hn_eq ▸ (Nat.squarefree_mul hcop_d_new).mpr ⟨lp.d_sf, hsf_new⟩
  have hn_div : n / lp.d = ∏ p ∈ P_new, p := by rw [hn_eq, Nat.mul_div_cancel_left _ hd_pos]
  have hn_pf : n.primeFactors = lp.d.primeFactors ∪ P_new := by
    rw [hn_eq, Nat.primeFactors_mul hd_pos.ne' hsf_new.ne_zero, hpf_new]
  have h3_card : ({p₀, r₁, r₂} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hp0_ne1, hp0_ne2]),
      Finset.card_insert_of_notMem (by simp [hr_ne]), Finset.card_singleton]
  have hPnew_card : P_new.card = 3 + v_set.card + u_set.card := by
    dsimp only [P_new]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_3u, hdisj_vu⟩),
      Finset.card_union_of_disjoint hdisj_3v, h3_card]
  have hn_card : n.primeFactors.card = k := by
    rw [hn_pf, Finset.card_union_of_disjoint hdisj_d_new, hPnew_card]; omega
  have hn_odd : Odd n := by
    rw [hn_eq]
    have hd_odd : Odd lp.d := Nat.coprime_two_right.mp (lp.d_cop6.coprime_dvd_right (by decide))
    refine hd_odd.mul (Nat.odd_iff.mpr ?_)
    by_contra hnot
    have h2 : 2 ∣ ∏ p ∈ P_new, p := by omega
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h2
    have hEq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hnew_pr p hp).1).mp h2p
    rw [← hEq] at hp; linarith only [(hnew_pr 2 hp).2, hx100]
  have hn_gt1 : 1 < n := by
    have h1 : 50 ≤ p₀ := by
      have : (50 : ℝ) < (p₀ : ℝ) := by
        have : (r₁ : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_gt_r1
        linarith only [this, hr1_gt_x, hx100]
      exact_mod_cast this.le
    have h2 : p₀ ∣ n := by dsimp only [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p₀ lp.d) r₁) r₂) _) _
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_sf.ne_zero
    have := Nat.le_of_dvd hn_pos h2; omega
  have hn_not_prime : ¬ n.Prime := fun hpr => by
    rw [hpr.primeFactors, Finset.card_singleton] at hn_card
    have := lp.k_large; omega
  -- Step 2: Congruences n / d ≡ U b [MOD H] and n ≡ p₀ [MOD M_out]
  let Y_M := targetUnit lp.H_pos hM_pos hloc_H hsPart_M hd_sub hd_pos (lp.U_coprime b hb) (lp.c₀_coprime b hb)
  have hprod_M : (((r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) : ℕ) : ZMod M)) = (Y_M : ZMod M) := by
    let r₁₂_M : (ZMod M)ˣ := ZMod.unitOfCoprime (r₁ * r₂) (hr1_copM.mul_left hr2_copM)
    have h1 : (r₁ : ZMod M) * (r₂ : ZMod M) = (r₁₂_M : ZMod M) := by
      rw [ZMod.coe_unitOfCoprime, Nat.cast_mul]
    have hvu' : (∏ q ∈ v_set, (q : ZMod M)) * (∏ q ∈ u_set, (q : ZMod M)) = ((Y_M * r₁₂_M⁻¹ : (ZMod M)ˣ) : ZMod M) :=
      hvu_modM
    calc (((r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) : ℕ) : ZMod M))
        = ((r₁ : ZMod M) * (r₂ : ZMod M)) * ((∏ q ∈ v_set, (q : ZMod M)) * (∏ q ∈ u_set, (q : ZMod M))) := by
            push_cast; ring
      _ = (r₁₂_M : ZMod M) * ((Y_M * r₁₂_M⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [h1, hvu']
      _ = ((r₁₂_M * (Y_M * r₁₂_M⁻¹) : (ZMod M)ˣ) : ZMod M) := (Units.val_mul _ _).symm
      _ = (Y_M : ZMod M) := by congr 1; rw [mul_left_comm, mul_inv_cancel, mul_one]
  have hnd_U : n / lp.d ≡ lp.U b [MOD lp.H] := by
    rw [← ZMod.natCast_eq_natCast_iff, hn_div, hprod_new]
    have hrew : (p₀ * r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) : ℕ) =
        p₀ * (r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q)) := by ring
    rw [hrew, Nat.cast_mul]
    have h1 : ((r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) : ℕ) : ZMod lp.H) =
        ZMod.castHom hH_M (ZMod lp.H) (Y_M : ZMod M) := by
      rw [← hprod_M, map_natCast]
    rw [h1, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp₀_H, mul_comm]
    exact targetUnit_mod_H lp.H_pos hM_pos hloc_H hsPart_M hd_sub hd_pos (lp.U_coprime b hb) (lp.c₀_coprime b hb)
  have hn_dU : n ≡ lp.d * lp.U b [MOD lp.H] := by
    have hmul : lp.d * (n / lp.d) = n := Nat.mul_div_cancel' (hn_eq ▸ dvd_mul_right _ _)
    rw [← hmul]; exact hnd_U.mul_left lp.d
  have hn_p0 : n ≡ p₀ [MOD M_out] := by
    have hMout_M : M_out ∣ M := ⟨lp.H, by rw [← hM_div, Nat.div_mul_cancel hH_M]⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hrew : n = p₀ * (lp.d * (r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q))) := by dsimp only [n]; ring
    rw [hrew, Nat.cast_mul, Nat.cast_mul]
    have h1 : ((r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) : ℕ) : ZMod M_out) =
        ZMod.castHom hMout_M (ZMod M_out) (Y_M : ZMod M) := by
      rw [← hprod_M, map_natCast]
    have h2 : ZMod.castHom hMout_M (ZMod M_out) (Y_M : ZMod M) * (lp.d : ZMod M_out) = 1 := by
      have h := targetUnit_mod_DH lp.H_pos hM_pos hloc_H hsPart_M hd_sub hd_pos (lp.U_coprime b hb) (lp.c₀_coprime b hb)
      subst hM_div; exact h
    rw [h1, mul_comm (lp.d : ZMod M_out), h2, mul_one]
  -- Step 3: Verify mNu ν p ∣ n - p for EVERY p ∈ n.primeFactors!
  have hcongr : ∀ p ∈ n.primeFactors, mNu ν p ∣ n - p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hple : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.modEq_iff_dvd' hple]
    symm
    rw [hn_pf] at hp
    rcases Finset.mem_union.mp hp with hpd | hpn
    · -- Case 1: p ∈ d.primeFactors
      exact (hn_dU.of_dvd (lp.d_mNu_dvd_H p hpd)).trans (lp.seed b hb p hpd)
    · -- Case 2: p ∈ P_new — check prime-by-prime!
      have hpo : Odd p := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hn_pf ▸ Finset.mem_union_right _ hpn))
      have hmNu_dvd_sq : mNu ν p ∣ p ^ 2 - 1 := by
        rcases hν with rfl | rfl
        · simp [mNu]
        · unfold mNu; apply Nat.div_dvd_of_dvd
          obtain ⟨t, rfl⟩ := hpo; refine ⟨2 * t ^ 2 + 2 * t, ?_⟩; ring_nf; omega
      have hmNu_pos : 0 < mNu ν p := by
        have hp3R : (3 : ℝ) < (p : ℝ) := by linarith only [(hnew_pr p hpn).2, hx100]
        have hp3 : 3 ≤ p := by exact_mod_cast hp3R.le
        have hp2ge : 9 ≤ p ^ 2 := by nlinarith only [hp3]
        rcases hν with rfl | rfl <;> unfold mNu <;> omega
      have hprod_m : ∏ ℓ ∈ (mNu ν p).primeFactors, ℓ ^ ((mNu ν p).factorization ℓ) = mNu ν p := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hmNu_pos.ne'
      rw [← hprod_m, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      by_cases hℓ_loc : ℓ ∈ lp.B.primeFactors
      · -- Local prime ℓ ∈ loc: use lp.permit!
        have hcl : p ≡ b [MOD lp.B] ∨ p ≡ lp.a₁ b [MOD lp.B] ∨ p ≡ lp.a₂ b [MOD lp.B] ∨ p ≡ lp.c₀ b [MOD lp.H] := by
          rcases Finset.mem_union.mp hpn with h1 | hu
          · rcases Finset.mem_union.mp h1 with h3 | hv
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
              rcases h3 with rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr hp₀_H))
              · exact Or.inr (Or.inl hr1_B)
              · exact Or.inr (Or.inr (Or.inl hr2_B))
            · exact Or.inl (hv_pr p hv).2.2.2
          · exact Or.inl (hu_pr p hu).2.2.2
        obtain ⟨hsp_H, hsp_mod⟩ := lp.permit b hb p hpp hcl
        have hℓS : ℓ ∈ lp.S := lp.S_eq_B.symm ▸ hℓ_loc
        have hℓ_dvd_sp : ℓ ^ ((mNu ν p).factorization ℓ) ∣ sPart lp.S (mNu ν p) := by
          rw [← sPart_factorization_eq hℓS hℓ_pr]; exact Nat.ordProj_dvd _ ℓ
        exact (hn_dU.of_dvd (hℓ_dvd_sp.trans hsp_H)).trans (hsp_mod.of_dvd hℓ_dvd_sp)
      · -- Non-local prime ℓ ∉ loc: bound factorization by (p^2 - 1).factorization ℓ!
        have hp2_ne : p ^ 2 - 1 ≠ 0 := by
          have hp2 := hpp.two_le
          have : 4 ≤ p ^ 2 := by nlinarith only [hp2]
          omega
        have hv_le : (mNu ν p).factorization ℓ ≤ (p ^ 2 - 1).factorization ℓ :=
          (Nat.factorization_le_iff_dvd hmNu_pos.ne' hp2_ne).mpr hmNu_dvd_sq ℓ
        suffices hfull : n ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)] from hfull.of_dvd (pow_dvd_pow ℓ hv_le)
        rcases Finset.mem_union.mp hpn with h1 | hu
        · rcases Finset.mem_union.mp h1 with h3 | hv
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
            rcases h3 with rfl | rfl | rfl
            · exact hn_p0.of_dvd (hp0_nonloc ℓ hℓ_pr hℓ_loc)
            · exact (hn_p0.of_dvd (hri_align ℓ hℓ_pr hℓ_loc).1).trans (hri_align ℓ hℓ_pr hℓ_loc).2.1
            · exact (hn_p0.of_dvd (hri_align ℓ hℓ_pr hℓ_loc).2.2.1).trans (hri_align ℓ hℓ_pr hℓ_loc).2.2.2
          · exact (hn_p0.of_dvd (hv_align p hv ℓ hℓ_pr hℓ_loc).1).trans (hv_align p hv ℓ hℓ_pr hℓ_loc).2
        · -- p ∈ u_set: split on whether ℓ ∣ Q_p!
          set Qp := bigPart x 40 gamma0 p
          have hQp_dvd_p1 : Qp ∣ p + 1 := bigPart_dvd x 40 gamma0 p
          have hQp_dvd_sq : Qp ∣ p ^ 2 - 1 := hQp_dvd_p1.trans (by
            rw [← Williams.Local.prod_neighbors hpp.one_lt.le]; exact dvd_mul_left _ _)
          by_cases hℓQ : ℓ ∣ Qp
          · -- ℓ ∣ Qp ⇒ v_ℓ(p^2 - 1) = 1 and n ≡ -1 ≡ p [MOD ℓ]!
            obtain ⟨hℓ2, hnsq⟩ := hu_Q_sqfree p hu ℓ hℓ_pr hℓQ
            have hℓ_p1 : ℓ ∣ p + 1 := hℓQ.trans hQp_dvd_p1
            have hℓ_np1 : ¬ ℓ ∣ p - 1 := fun hm => by
              have h2 := Nat.dvd_sub hℓ_p1 hm
              rw [show p + 1 - (p - 1) = 2 by have := hpp.two_le; omega] at h2
              exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
            have hv1 : (p ^ 2 - 1).factorization ℓ = 1 := by
              rw [← Williams.Local.prod_neighbors hpp.one_lt.le,
                Nat.factorization_mul (by have := hpp.two_le; omega) (by omega), Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd hℓ_np1, zero_add]
              have hge1 : 1 ≤ (p + 1).factorization ℓ :=
                (hℓ_pr.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hℓ_p1)
              have hlt2 : ¬ 2 ≤ (p + 1).factorization ℓ := fun h2 =>
                hnsq ((hℓ_pr.pow_dvd_iff_le_factorization (by omega)).mpr h2)
              omega
            rw [hv1, pow_one]
            have hℓ_n1 : ℓ ∣ n + 1 := hℓQ.trans (hu_Q_dvd p hu)
            have hsub : ℓ ∣ n - p := by
              have h := Nat.dvd_sub hℓ_n1 hℓ_p1
              rwa [show n + 1 - (p + 1) = n - p by omega] at h
            exact ((Nat.modEq_iff_dvd' hple).mpr hsub).symm
          · -- ℓ ∤ Qp ⇒ v_ℓ(p^2 - 1) = v_ℓ((p^2 - 1) / Qp)!
            have hfac_eq : (p ^ 2 - 1).factorization ℓ = ((p ^ 2 - 1) / Qp).factorization ℓ := by
              have hmul : (p ^ 2 - 1) / Qp * Qp = p ^ 2 - 1 := Nat.div_mul_cancel hQp_dvd_sq
              have hdiv_ne : (p ^ 2 - 1) / Qp ≠ 0 :=
                (Nat.div_pos (Nat.le_of_dvd (by omega) hQp_dvd_sq) (bigPart_pos x 40 gamma0 p)).ne'
              have h1 := congrArg (fun m => m.factorization ℓ) hmul
              rw [Nat.factorization_mul hdiv_ne (bigPart_pos x 40 gamma0 p).ne', Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd hℓQ, add_zero] at h1
              exact h1.symm
            rw [hfac_eq]
            exact (hn_p0.of_dvd (hu_align p hu ℓ hℓ_pr hℓ_loc).1).trans (hu_align p hu ℓ hℓ_pr hℓ_loc).2
  have hinW : InW ν n := by
    unfold InW
    rcases hν with rfl | rfl
    · rw [if_pos rfl, isFullWilliams_iff]
      exact ⟨hn_odd, hn_sf, hn_gt1, hn_not_prime, fun p hp => by simpa [mNu] using hcongr p hp⟩
    · rw [if_neg (by decide), isWilliams_iff_mNu]
      exact ⟨hn_odd, hn_sf, hn_gt1, hn_not_prime, hcongr⟩
  -- Step 4: Exact intersection n.primeFactors ∩ B_pool!
  have hinter_eq : n.primeFactors ∩ B_pool = v_set ∩ v₀ := by
    ext p
    simp only [hn_pf, P_new, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpd | (((hp0 | hr1 | hr2) | hv) | hu), hpB⟩
      · exfalso; linarith only [hd_lt_half p hpd, (hB_pool_range p hpB).1]
      · exfalso; rw [hp0] at hpB; have : (r₁ : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_gt_r1
        linarith only [this, hr1_gt_x, (hB_pool_range p₀ hpB).2]
      · exfalso; rw [hr1] at hpB; linarith only [hr1_gt_x, (hB_pool_range r₁ hpB).2]
      · exfalso; rw [hr2] at hpB; linarith only [hr2_gt_x, (hB_pool_range r₂ hpB).2]
      · refine ⟨hv, ?_⟩
        by_contra hnv
        exact Finset.disjoint_left.mp hv_diff_out (Finset.mem_sdiff.mpr ⟨hv, hnv⟩) hpB
      · exfalso; exact Finset.disjoint_left.mp hB_pool_disj_u hpB hu
    · rintro ⟨hv, hv0⟩
      exact ⟨Or.inr (Or.inl (Or.inr hv)), hv₀_sub_B hv0⟩
  have hdiff_eq : v₀ \ (n.primeFactors ∩ B_pool) = v₀ \ v_set := by
    rw [hinter_eq]; ext p; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  refine ⟨hinW, hn_card, hn_eq ▸ dvd_mul_right _ _, hnd_U, hn_div ▸ hcop_d_new,
    by rw [hn_div, hpf_new]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
    by rw [hn_div, hpf_new]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
    by rw [hn_div, hpf_new]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
    hp0_ne1, hp0_ne2, hr_ne, fun p hp => ?_,
    hinter_eq ▸ Finset.inter_subset_right, congrArg Finset.card hdiff_eq⟩
  rw [hn_div, hpf_new] at hp
  refine ⟨(hnew_pr p hp).2, fun h1 h2 h3 => ?_⟩
  rcases Finset.mem_union.mp hp with h12 | hu
  · rcases Finset.mem_union.mp h12 with h3' | hv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h3'
      rcases h3' with rfl | rfl | rfl <;> contradiction
    · exact (hv_pr p hv).2.2.2
  · exact (hu_pr p hu).2.2.2

/-- Helper for Proposition 2.2: verifies that the pre-modulus target unit
`y_* = Y_{D₀} / (v₀ * p_*^s)` reduces modulo `lp.B` to `lp.a₁ b * lp.a₂ b`. -/
private lemma y_star_mod_B
    {ν k : ℕ} (lp : LocalPrescription ν k) {b : ℕ} (hb : b ∈ lp.Ω)
    {D₀ p_star s : ℕ} (hD₀ : 0 < D₀) (hB_D₀ : lp.B ∣ D₀) (hH_D₀ : lp.H ∣ D₀)
    (hsPart_D₀ : sPart lp.B.primeFactors D₀ = lp.H)
    {v₀ : Finset ℕ} (hv₀_D₀ : ∀ f ∈ v₀, Nat.Coprime f D₀)
    (hv₀_B : ∀ f ∈ v₀, f ≡ b [MOD lp.B])
    (hp_star_D₀ : Nat.Coprime p_star D₀) (hp_star_B : p_star ≡ b [MOD lp.B])
    (hlen : v₀.card + s = k - lp.d.primeFactors.card - 3) :
    letI : NeZero lp.B := ⟨lp.B_pos.ne'⟩
    letI : NeZero D₀ := ⟨hD₀.ne'⟩
    let hloc_H : lp.B.primeFactors = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
    let hd_pos : 0 < lp.d := Nat.pos_of_ne_zero lp.d_sf.ne_zero
    let Y_D₀ := targetUnit lp.H_pos hD₀ hloc_H hsPart_D₀ (lp.S_eq_B ▸ lp.d_sub_S) hd_pos
      (lp.U_coprime b hb) (lp.c₀_coprime b hb)
    let v₀_D₀ : (ZMod D₀)ˣ := ZMod.unitOfCoprime (∏ f ∈ v₀, f) (Nat.Coprime.prod_left hv₀_D₀)
    let p_star_u : (ZMod D₀)ˣ := ZMod.unitOfCoprime p_star hp_star_D₀
    let y_star : (ZMod D₀)ˣ := Y_D₀ * (v₀_D₀ * p_star_u ^ s)⁻¹
    ZMod.castHom hB_D₀ (ZMod lp.B) (y_star : ZMod D₀) = (lp.a₁ b : ZMod lp.B) * (lp.a₂ b : ZMod lp.B) := by
  haveI : NeZero lp.B := ⟨lp.B_pos.ne'⟩
  haveI : NeZero lp.H := ⟨lp.H_pos.ne'⟩
  haveI : NeZero D₀ := ⟨hD₀.ne'⟩
  dsimp only
  set hloc_H : lp.B.primeFactors = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
  set hd_pos : 0 < lp.d := Nat.pos_of_ne_zero lp.d_sf.ne_zero
  set Y_D₀ := targetUnit lp.H_pos hD₀ hloc_H hsPart_D₀ (lp.S_eq_B ▸ lp.d_sub_S) hd_pos
    (lp.U_coprime b hb) (lp.c₀_coprime b hb)
  set v₀_D₀ : (ZMod D₀)ˣ := ZMod.unitOfCoprime (∏ f ∈ v₀, f) (Nat.Coprime.prod_left hv₀_D₀)
  set p_star_u : (ZMod D₀)ˣ := ZMod.unitOfCoprime p_star hp_star_D₀
  set y_star : (ZMod D₀)ˣ := Y_D₀ * (v₀_D₀ * p_star_u ^ s)⁻¹
  let φ := ZMod.castHom hB_D₀ (ZMod lp.B)
  have hY_B : φ (Y_D₀ : ZMod D₀) * (lp.c₀ b : ZMod lp.B) = (lp.U b : ZMod lp.B) := by
    have h1 := targetUnit_mod_H lp.H_pos hD₀ hloc_H hsPart_D₀ (lp.S_eq_B ▸ lp.d_sub_S) hd_pos
      (lp.U_coprime b hb) (lp.c₀_coprime b hb)
    have h2 := congrArg (ZMod.castHom lp.B_dvd_H (ZMod lp.B)) h1
    have hcomp : (ZMod.castHom lp.B_dvd_H (ZMod lp.B)).comp (ZMod.castHom hH_D₀ (ZMod lp.H)) = φ :=
      Subsingleton.elim _ _
    rw [map_mul, map_natCast, map_natCast, ← RingHom.comp_apply, hcomp] at h2
    exact h2
  have hvp_B : φ ((v₀_D₀ * p_star_u ^ s : (ZMod D₀)ˣ) : ZMod D₀) = (b : ZMod lp.B) ^ (k - lp.d.primeFactors.card - 3) := by
    have hprod_B : (∏ f ∈ v₀, f) * p_star ^ s ≡ b ^ (v₀.card + s) [MOD lp.B] := by
      have h1 : (∏ f ∈ v₀, f) ≡ b ^ v₀.card [MOD lp.B] := by
        simpa [Finset.prod_const] using Nat.ModEq.prod hv₀_B
      rw [pow_add]
      exact h1.mul (hp_star_B.pow s)
    have hval : ((v₀_D₀ * p_star_u ^ s : (ZMod D₀)ˣ) : ZMod D₀) = (((∏ f ∈ v₀, f) * p_star ^ s : ℕ) : ZMod D₀) := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
      push_cast; rfl
    rw [hval, map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hprod_B, hlen, Nat.cast_pow]
  have hmul_id : φ (y_star : ZMod D₀) * ((lp.c₀ b : ZMod lp.B) * (b : ZMod lp.B) ^ (k - lp.d.primeFactors.card - 3)) =
      (lp.a₁ b : ZMod lp.B) * (lp.a₂ b : ZMod lp.B) * ((lp.c₀ b : ZMod lp.B) * (b : ZMod lp.B) ^ (k - lp.d.primeFactors.card - 3)) := by
    have h1 : φ (y_star : ZMod D₀) * φ ((v₀_D₀ * p_star_u ^ s : (ZMod D₀)ˣ) : ZMod D₀) = φ (Y_D₀ : ZMod D₀) := by
      rw [← map_mul, ← Units.val_mul,
        show y_star * (v₀_D₀ * p_star_u ^ s) = Y_D₀ by dsimp only [y_star]; rw [mul_assoc, inv_mul_cancel, mul_one]]
    have hsp : (lp.U b : ZMod lp.B) =
        (lp.c₀ b : ZMod lp.B) * (lp.a₁ b : ZMod lp.B) * (lp.a₂ b : ZMod lp.B) * (b : ZMod lp.B) ^ (k - lp.d.primeFactors.card - 3) := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lp.smallproduct b hb)
    calc φ (y_star : ZMod D₀) * ((lp.c₀ b : ZMod lp.B) * (b : ZMod lp.B) ^ (k - lp.d.primeFactors.card - 3))
        = (φ (y_star : ZMod D₀) * φ ((v₀_D₀ * p_star_u ^ s : (ZMod D₀)ˣ) : ZMod D₀)) * (lp.c₀ b : ZMod lp.B) := by
            rw [hvp_B]; ring
      _ = φ (Y_D₀ : ZMod D₀) * (lp.c₀ b : ZMod lp.B) := by rw [h1]
      _ = (lp.U b : ZMod lp.B) := hY_B
      _ = _ := by rw [hsp]; ring
  have hu : IsUnit ((lp.c₀ b : ZMod lp.B) * (b : ZMod lp.B) ^ (k - lp.d.primeFactors.card - 3)) :=
    ((ZMod.isUnit_iff_coprime (lp.c₀ b) lp.B).mpr ((lp.c₀_coprime b hb).coprime_dvd_right lp.B_dvd_H)).mul
      (((ZMod.isUnit_iff_coprime b lp.B).mpr (lp.Ω_coprime b hb)).pow _)
  exact hu.mul_right_cancel hmul_id

/-- Pure real-analysis threshold lemma for Proposition 2.2 (`prop_local_main`). -/
private lemma prop_local_main_arith
    {c_w R₁ K_aux C_rep x_base : ℝ}
    (hc_w : 0 < c_w) (hR₁ : 2 ≤ R₁) (hK_aux : 1000 ≤ K_aux) (hC_rep : 0 < C_rep) (hx_base : 100 ≤ x_base) :
    let γ : ℝ := gamma0
    let C_Lstar : ℝ := 8 / γ + 202
    let C_M : ℝ := 32 * C_Lstar + 300
    ∃ x₀ : ℝ, x_base ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let k_r : ℝ := x ^ (24 * γ)
        100 ≤ x ∧
        2 ≤ Real.log x ∧
        2 ≤ x ^ (γ / 20) ∧
        (Real.log x) ^ (R₁ + 1) / c_w ≤ x ^ (γ / 500) ∧
        (Real.log x) ^ R₁ ≤ x ^ (40 * γ) ∧
        x ^ (40 * γ) ≤ x / 4 ∧
        2 * R₁ * Real.log (Real.log x) ≤ k_r / 300 ∧
        2 * x ^ (2 * γ) ≤ k_r / 300 ∧
        3 ≤ k_r / 300 ∧
        x ^ (22 * γ) ≤ (99 / 100 : ℝ) * k_r ∧
        Real.log (x ^ (1 / 7 : ℝ)) + x ^ γ + 32 * x ^ (γ / 100) * x ^ (5 * γ / 4) ≤ 35 * x ^ (2 * γ) ∧
        35 * x ^ (2 * γ) ≤ 100 * x ^ (1 / 5 : ℝ) ∧
        70 * x ^ (2 * γ) + x ^ (98 * γ) + 1 ≤ x ^ (99 * γ) - 1 ∧
        C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ x ^ (99 * γ) - x ^ (98 * γ) - 1 ∧
        Real.log (x ^ (1 / 7 : ℝ)) + R₁ * Real.log (Real.log x) +
          32 * x ^ (γ / 100) * Real.log (max 1 (32 * x ^ (γ / 100))) ≤ x ^ (γ / 50) ∧
        x + 2 ≤ Real.exp (x ^ (γ / 2)) / 2 - 1 ∧
        200 ≤ Real.exp (x ^ (γ / 2)) ∧
        x + 1 ≤ Real.exp (x ^ (γ / 8)) ∧
        Real.log K_aux + x ^ (γ / 2) + Real.log x ≤ x ^ γ ∧
        C_M * x ^ γ ≤ x ^ (5 * γ / 4) - 1 ∧
        k_r ≤ x / 16 ∧
        R₁ * Real.log (Real.log x) + 16 * (C_Lstar + 8) * x ^ γ + 2 * x ^ (γ / 2) + k_r * Real.log x ≤
          (10 ^ 99 : ℝ) * k_r * Real.log k_r ∧
        (1 / 2 : ℝ) * x ^ (98 * γ) ≤ x ^ (98 * γ) - 1 ∧
        Real.log 2 ≤ γ * Real.log x ∧
        (C_rep * x ^ (21 * γ)) * (99 * γ * Real.log x) ≤ (1 / 1000 : ℝ) * k_r * Real.log k_r ∧
        x ^ (98 * γ) + 1 ≤ x ^ (99 * γ) := by
  intro γ C_Lstar C_M
  have hγ0 : 0 < γ := gamma0_pos
  have hγ_eq : γ = ((10 : ℝ) ^ (100 : ℕ))⁻¹ := by dsimp only [γ]; unfold gamma0; rw [zpow_neg]; norm_cast
  have hγ_tiny : γ < 1 / 1000000 := by
    rw [hγ_eq]
    have h1 : (10 : ℝ) ^ (6 : ℕ) < (10 : ℝ) ^ (100 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2 : ((10 : ℝ) ^ (100 : ℕ))⁻¹ < ((10 : ℝ) ^ (6 : ℕ))⁻¹ := inv_strictAnti₀ (by positivity) h1
    norm_num at h2 ⊢
  have hCL_pos : 0 < C_Lstar := by dsimp only [C_Lstar]; positivity
  have hCM_pos : 0 < C_M := by dsimp only [C_M]; positivity
  -- Single master exponent ε = γ / 2000 and master constant K_m!
  set ε : ℝ := γ / 2000
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  let K_m : ℝ := max (max (max 100000 (1 / c_w + 100)) (max (C_M + C_Lstar + C_rep + Real.log K_aux + 100) (100 * R₁ / ε)))
    (((R₁ + 1) / ε) ^ (R₁ + 1) + 100)
  have hKm_pos : 0 < K_m := by
    have : (100000 : ℝ) ≤ K_m := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith
  let x₀ : ℝ := max x_base (K_m ^ (1 / ε))
  refine ⟨x₀, le_max_left _ _, fun x hx => ?_⟩
  have hx_base' : x_base ≤ x := (le_max_left _ _).trans hx
  have hx100 : 100 ≤ x := hx_base.trans hx_base'
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hxε : K_m ≤ x ^ ε := by
    have h1 : K_m ^ (1 / ε) ≤ x := (le_max_right _ _).trans hx
    calc K_m = (K_m ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hKm_pos.le, one_div_mul_cancel hε0.ne', Real.rpow_one]
      _ ≤ x ^ ε := Real.rpow_le_rpow (by positivity) h1 hε0.le
  have hKm_100k : (100000 : ℝ) ≤ K_m := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hKm_cw : 1 / c_w + 100 ≤ K_m := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hKm_C : C_M + C_Lstar + C_rep + Real.log K_aux + 100 ≤ K_m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKm_R : 100 * R₁ / ε ≤ K_m := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKm_pow : ((R₁ + 1) / ε) ^ (R₁ + 1) + 100 ≤ K_m := le_max_right _ _
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → x ^ a ≤ x ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hx_ge1 hab
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 2 ≤ 100 := by
      have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 2 = Real.exp (((2 : ℕ) : ℝ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le this 2
        _ ≤ 100 := by norm_num
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) (h1.trans hx100)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hlogx_le_xε : Real.log x ≤ (1 / ε) * x ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)
    rw [Real.log_rpow hxpos] at h1
    calc Real.log x = (1 / ε) * (ε * Real.log x) := by field_simp [hε0.ne']
      _ ≤ (1 / ε) * x ^ ε := mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
  have hlogx_le_2ε : Real.log x ≤ x ^ (2 * ε) := by
    have h1 : 1 / ε ≤ x ^ ε := by
      have : 1 / ε ≤ 100 * R₁ / ε := div_le_div_of_nonneg_right (by linarith only [hR₁]) hε0.le
      exact (this.trans hKm_R).trans hxε
    calc Real.log x ≤ (1 / ε) * x ^ ε := hlogx_le_xε
      _ ≤ x ^ ε * x ^ ε := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ^ (2 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hlogR1_le : (Real.log x) ^ (R₁ + 1) ≤ x ^ (3 * ε) := by
    have h1 : Real.log x ≤ ((R₁ + 1) / ε) * x ^ (ε / (R₁ + 1)) := by
      have ha := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (ε / (R₁ + 1)))
      rw [Real.log_rpow hxpos] at ha
      have hne : ε / (R₁ + 1) ≠ 0 := by positivity
      calc Real.log x = ((R₁ + 1) / ε) * ((ε / (R₁ + 1)) * Real.log x) := by field_simp [hε0.ne', (show R₁ + 1 ≠ 0 by linarith)]
        _ ≤ ((R₁ + 1) / ε) * x ^ (ε / (R₁ + 1)) := mul_le_mul_of_nonneg_left (by linarith only [ha]) (by positivity)
    calc (Real.log x) ^ (R₁ + 1)
        ≤ (((R₁ + 1) / ε) * x ^ (ε / (R₁ + 1))) ^ (R₁ + 1) :=
          Real.rpow_le_rpow hlogx_pos.le h1 (by linarith only [hR₁])
      _ = ((R₁ + 1) / ε) ^ (R₁ + 1) * (x ^ (ε / (R₁ + 1))) ^ (R₁ + 1) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((R₁ + 1) / ε) ^ (R₁ + 1) * x ^ ε := by
          rw [← Real.rpow_mul hxpos.le, div_mul_cancel₀ _ (by linarith only [hR₁])]
      _ ≤ x ^ ε * x ^ ε := mul_le_mul_of_nonneg_right ((by linarith only [hKm_pow] : ((R₁ + 1) / ε) ^ (R₁ + 1) ≤ K_m).trans hxε) (by positivity)
      _ = x ^ (2 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (3 * ε) := hpow_mono (by linarith only [hε0])
  have hlogR_le : (Real.log x) ^ R₁ ≤ x ^ (3 * ε) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) (by linarith : R₁ ≤ R₁ + 1)).trans hlogR1_le
  have hll_le : Real.log (Real.log x) ≤ x ^ (2 * ε) :=
    ((Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)).trans hlogx_le_2ε
  have hxε_100k : (100000 : ℝ) ≤ x ^ ε := hKm_100k.trans hxε
  have h1 : (Real.log x) ^ (R₁ + 1) / c_w ≤ x ^ (γ / 500) := by
    have hcw : 1 / c_w ≤ x ^ ε := (by linarith only [hKm_cw] : 1 / c_w ≤ K_m).trans hxε
    calc (Real.log x) ^ (R₁ + 1) / c_w
        = (Real.log x) ^ (R₁ + 1) * (1 / c_w) := by ring
      _ ≤ x ^ (3 * ε) * x ^ ε := mul_le_mul hlogR1_le hcw (by positivity) (by positivity)
      _ = x ^ (4 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ = x ^ (γ / 500) := by congr 1; dsimp only [ε]; ring
  have hlogx17 : Real.log (x ^ (1 / 7 : ℝ)) ≤ x ^ (2 * ε) := by
    rw [Real.log_rpow hxpos]; linarith only [hlogx_le_2ε, hlogx_pos]
  have hRll : 2 * R₁ * Real.log (Real.log x) ≤ x ^ (3 * ε) := by
    have hR : 2 * R₁ ≤ x ^ ε := by
      have : 2 * R₁ ≤ 100 * R₁ / ε := by
        rw [le_div_iff₀ hε0]
        have : ε ≤ 1 := by dsimp only [ε]; linarith only [hγ_tiny]
        nlinarith only [this, hR₁]
      exact (this.trans hKm_R).trans hxε
    calc 2 * R₁ * Real.log (Real.log x)
        ≤ x ^ ε * x ^ (2 * ε) := mul_le_mul hR hll_le (Real.log_nonneg (by linarith only [hlogx_ge2])) (by positivity)
      _ = x ^ (3 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have h40γ_le : x ^ (40 * γ) ≤ x / 4 := by
    have h4 : (4 : ℝ) ≤ x ^ (1 - 40 * γ) := (by linarith only [hxε_100k] : (4 : ℝ) ≤ x ^ ε).trans
      (hpow_mono (by dsimp only [ε]; linarith only [hγ_tiny]))
    have hmul : 4 * x ^ (40 * γ) ≤ x ^ (1 - 40 * γ) * x ^ (40 * γ) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    rw [← Real.rpow_add hxpos, show 1 - 40 * γ + 40 * γ = 1 by ring, Real.rpow_one] at hmul
    linarith only [hmul]
  have hkr_16 : x ^ (24 * γ) ≤ x / 16 := by
    have h16 : (16 : ℝ) ≤ x ^ (1 - 24 * γ) := (by linarith only [hxε_100k] : (16 : ℝ) ≤ x ^ ε).trans
      (hpow_mono (by dsimp only [ε]; linarith only [hγ_tiny]))
    have hmul : 16 * x ^ (24 * γ) ≤ x ^ (1 - 24 * γ) * x ^ (24 * γ) :=
      mul_le_mul_of_nonneg_right h16 (by positivity)
    rw [← Real.rpow_add hxpos, show 1 - 24 * γ + 24 * γ = 1 by ring, Real.rpow_one] at hmul
    linarith only [hmul]
  have h300_le : (100000 : ℝ) ≤ x ^ (2 * γ) := hxε_100k.trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0]))
  have hx22_ge : (100000 : ℝ) ≤ x ^ (22 * γ) := hxε_100k.trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0]))
  have hxγ_ge : (100000 : ℝ) ≤ x ^ γ := hxε_100k.trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0]))
  have hpow_sep : ∀ {a b : ℝ}, a + ε ≤ b → 100000 * x ^ a ≤ x ^ b := fun {a b} hab => by
    calc 100000 * x ^ a ≤ x ^ ε * x ^ a := mul_le_mul_of_nonneg_right hxε_100k (by positivity)
      _ = x ^ (a + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
      _ ≤ x ^ b := hpow_mono hab
  have h2γ_kr : 2 * x ^ (2 * γ) ≤ x ^ (24 * γ) / 300 := by
    have := hpow_sep (a := 2 * γ) (b := 24 * γ) (by dsimp only [ε]; linarith only [hγ0])
    linarith only [this, Real.rpow_pos_of_pos hxpos (2 * γ)]
  have hD₀_bd : Real.log (x ^ (1 / 7 : ℝ)) + x ^ γ + 32 * x ^ (γ / 100) * x ^ (5 * γ / 4) ≤ 35 * x ^ (2 * γ) := by
    have h1' : Real.log (x ^ (1 / 7 : ℝ)) ≤ x ^ (2 * γ) := hlogx17.trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0]))
    have h2' : x ^ γ ≤ x ^ (2 * γ) := hpow_mono (by linarith only [hγ0])
    have h3' : 32 * x ^ (γ / 100) * x ^ (5 * γ / 4) ≤ 32 * x ^ (2 * γ) := by
      rw [mul_assoc, ← Real.rpow_add hxpos]
      exact mul_le_mul_of_nonneg_left (hpow_mono (by linarith only [hγ0])) (by norm_num)
    linarith only [h1', h2', h3', Real.rpow_pos_of_pos hxpos (2 * γ)]
  have hJ_bd : Real.log (x ^ (1 / 7 : ℝ)) + R₁ * Real.log (Real.log x) +
      32 * x ^ (γ / 100) * Real.log (max 1 (32 * x ^ (γ / 100))) ≤ x ^ (γ / 50) := by
    have ha : Real.log (x ^ (1 / 7 : ℝ)) ≤ (1 / 3 : ℝ) * x ^ (γ / 50) := by
      have := hpow_sep (a := 2 * ε) (b := γ / 50) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [hlogx17, this, Real.rpow_pos_of_pos hxpos (2 * ε)]
    have hb : R₁ * Real.log (Real.log x) ≤ (1 / 3 : ℝ) * x ^ (γ / 50) := by
      have := hpow_sep (a := 3 * ε) (b := γ / 50) (by dsimp only [ε]; linarith only [hγ0])
      have hnn : 0 ≤ R₁ * Real.log (Real.log x) :=
        mul_nonneg (by linarith only [hR₁]) (Real.log_nonneg (by linarith only [hlogx_ge2]))
      linarith only [hRll, this, Real.rpow_pos_of_pos hxpos (3 * ε), hnn]
    have hc : 32 * x ^ (γ / 100) * Real.log (max 1 (32 * x ^ (γ / 100))) ≤ (1 / 3 : ℝ) * x ^ (γ / 50) := by
      have h32_ge : (1 : ℝ) ≤ 32 * x ^ (γ / 100) := by
        have : (1 : ℝ) ≤ x ^ (γ / 100) := Real.one_le_rpow hx_ge1 (by positivity)
        linarith only [this]
      rw [max_eq_right h32_ge]
      have hlog_32 : Real.log (32 * x ^ (γ / 100)) ≤ x ^ (3 * ε) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hxpos]
        have h32 : Real.log 32 ≤ 32 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have h1' : (γ / 100) * Real.log x ≤ x ^ (2 * ε) := by
          have : γ / 100 ≤ 1 := by linarith only [hγ_tiny]
          nlinarith only [this, hlogx_le_2ε, hlogx_pos]
        have h2' : 32 + x ^ (2 * ε) ≤ x ^ (3 * ε) := by
          have := hpow_sep (a := 2 * ε) (b := 3 * ε) (by linarith only [hε0])
          have hge1 : (1 : ℝ) ≤ x ^ (2 * ε) := Real.one_le_rpow hx_ge1 (by positivity)
          linarith only [this, hge1]
        linarith only [h32, h1', h2']
      have hprod : 32 * x ^ (γ / 100) * x ^ (3 * ε) ≤ (1 / 3 : ℝ) * x ^ (γ / 50) := by
        have hmul : x ^ (γ / 100) * x ^ (3 * ε) = x ^ (γ / 100 + 3 * ε) := (Real.rpow_add hxpos _ _).symm
        have := hpow_sep (a := γ / 100 + 3 * ε) (b := γ / 50) (by dsimp only [ε]; linarith only [hγ0])
        rw [mul_assoc, hmul]; linarith only [this, Real.rpow_pos_of_pos hxpos (γ / 100 + 3 * ε)]
      exact (mul_le_mul_of_nonneg_left hlog_32 (by positivity)).trans hprod
    linarith only [ha, hb, hc]
  have hexp_8 : x + 1 ≤ Real.exp (x ^ (γ / 8)) := by
    have hlog_le : Real.log (x + 1) ≤ x ^ (γ / 8) := by
      have h1 : Real.log (x + 1) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith only [hx100])
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : 1 + x ^ (2 * ε) ≤ x ^ (γ / 8) := by
        have := hpow_sep (a := 2 * ε) (b := γ / 8) (by dsimp only [ε]; linarith only [hγ0])
        have hge1 : (1 : ℝ) ≤ x ^ (2 * ε) := Real.one_le_rpow hx_ge1 (by positivity)
        linarith only [this, hge1]
      linarith only [h1, h2, hlogx_le_2ε, h3]
    calc x + 1 = Real.exp (Real.log (x + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (x ^ (γ / 8)) := Real.exp_le_exp.mpr hlog_le
  have hexp_2 : 2 * (x + 3) ≤ Real.exp (x ^ (γ / 2)) := by
    have hlog_le : Real.log (2 * (x + 3)) ≤ x ^ (γ / 2) := by
      have h1 : Real.log (2 * (x + 3)) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith only [hx100])
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
      have h4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : 4 + x ^ (2 * ε) ≤ x ^ (γ / 2) := by
        have := hpow_sep (a := 2 * ε) (b := γ / 2) (by dsimp only [ε]; linarith only [hγ0])
        have hge1 : (1 : ℝ) ≤ x ^ (2 * ε) := Real.one_le_rpow hx_ge1 (by positivity)
        linarith only [this, hge1]
      linarith only [h1, h4, hlogx_le_2ε, h3]
    calc 2 * (x + 3) = Real.exp (Real.log (2 * (x + 3))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (x ^ (γ / 2)) := Real.exp_le_exp.mpr hlog_le
  have hKaux_log : Real.log K_aux + x ^ (γ / 2) + Real.log x ≤ x ^ γ := by
    have h1 : Real.log K_aux ≤ x ^ ε := by
      have hnn : 0 ≤ C_M + C_Lstar + C_rep := by positivity
      exact (by linarith only [hKm_C, hnn] : Real.log K_aux ≤ K_m).trans hxε
    have h2 : x ^ ε ≤ (1 / 3 : ℝ) * x ^ γ := by
      have := hpow_sep (a := ε) (b := γ) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [this, Real.rpow_pos_of_pos hxpos ε]
    have h3 : x ^ (γ / 2) ≤ (1 / 3 : ℝ) * x ^ γ := by
      have := hpow_sep (a := γ / 2) (b := γ) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [this, Real.rpow_pos_of_pos hxpos (γ / 2)]
    have h4 : Real.log x ≤ (1 / 3 : ℝ) * x ^ γ := by
      have := hpow_sep (a := 2 * ε) (b := γ) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [hlogx_le_2ε, this, Real.rpow_pos_of_pos hxpos (2 * ε)]
    linarith only [h1, h2, h3, h4]
  have hCM_bd : C_M * x ^ γ ≤ x ^ (5 * γ / 4) - 1 := by
    have hCM_le : C_M ≤ x ^ ε := by
      have hnn : 0 ≤ C_Lstar + C_rep + Real.log K_aux :=
        add_nonneg (add_nonneg hCL_pos.le hC_rep.le) (Real.log_nonneg (by linarith only [hK_aux]))
      exact (by linarith only [hKm_C, hnn] : C_M ≤ K_m).trans hxε
    have hmul : C_M * x ^ γ ≤ x ^ (γ + ε) := by
      calc C_M * x ^ γ ≤ x ^ ε * x ^ γ := mul_le_mul_of_nonneg_right hCM_le (by positivity)
        _ = x ^ (γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hsep := hpow_sep (a := γ + ε) (b := 5 * γ / 4) (by dsimp only [ε]; linarith only [hγ0])
    have hge1 : (1 : ℝ) ≤ x ^ (γ + ε) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [hmul, hsep, hge1]
  have hF_bd1 : 70 * x ^ (2 * γ) + x ^ (98 * γ) + 1 ≤ x ^ (99 * γ) - 1 := by
    have h1 := hpow_sep (a := 98 * γ) (b := 99 * γ) (by dsimp only [ε]; linarith only [hγ0])
    have h2 : x ^ (2 * γ) ≤ x ^ (98 * γ) := hpow_mono (by linarith only [hγ0])
    have hge1 : (1 : ℝ) ≤ x ^ (98 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [h1, h2, hge1]
  have hF_bd2 : C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ x ^ (99 * γ) - x ^ (98 * γ) - 1 := by
    have hCrep_le : C_rep ≤ x ^ ε := by
      have hnn : 0 ≤ C_M + C_Lstar + Real.log K_aux :=
        add_nonneg (add_nonneg hCM_pos.le hCL_pos.le) (Real.log_nonneg (by linarith only [hK_aux]))
      exact (by linarith only [hKm_C, hnn] : C_rep ≤ K_m).trans hxε
    have hCM_le : C_M ≤ x ^ ε := by
      have hnn : 0 ≤ C_Lstar + C_rep + Real.log K_aux :=
        add_nonneg (add_nonneg hCL_pos.le hC_rep.le) (Real.log_nonneg (by linarith only [hK_aux]))
      exact (by linarith only [hKm_C, hnn] : C_M ≤ K_m).trans hxε
    have ha : C_rep * x ^ (21 * γ) ≤ x ^ (21 * γ + ε) := by
      calc C_rep * x ^ (21 * γ) ≤ x ^ ε * x ^ (21 * γ) := mul_le_mul_of_nonneg_right hCrep_le (by positivity)
        _ = x ^ (21 * γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hb : 2 * C_M * x ^ γ ≤ 2 * x ^ (γ + ε) := by
      have : C_M * x ^ γ ≤ x ^ (γ + ε) := by
        calc C_M * x ^ γ ≤ x ^ ε * x ^ γ := mul_le_mul_of_nonneg_right hCM_le (by positivity)
          _ = x ^ (γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
      linarith only [this]
    have h1 := hpow_sep (a := 98 * γ) (b := 99 * γ) (by dsimp only [ε]; linarith only [hγ0])
    have h2 : x ^ (21 * γ + ε) ≤ x ^ (98 * γ) := hpow_mono (by dsimp only [ε]; linarith only [hγ0])
    have h3 : x ^ (γ + ε) ≤ x ^ (98 * γ) := hpow_mono (by dsimp only [ε]; linarith only [hγ0])
    have hge1 : (1 : ℝ) ≤ x ^ (98 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [ha, hb, h1, h2, h3, hge1]
  have hlogkr : Real.log (x ^ (24 * γ)) = 24 * γ * Real.log x := Real.log_rpow hxpos _
  have h1099_eq : (10 ^ 99 : ℝ) * (24 * γ) = 24 / 10 := by
    rw [hγ_eq]
    have hpow : (10 : ℝ) ^ (100 : ℕ) = (10 : ℝ) ^ (99 : ℕ) * 10 := by rw [pow_succ]
    rw [hpow]; field_simp
  have hsize_bd : R₁ * Real.log (Real.log x) + 16 * (C_Lstar + 8) * x ^ γ + 2 * x ^ (γ / 2) +
      x ^ (24 * γ) * Real.log x ≤ (10 ^ 99 : ℝ) * x ^ (24 * γ) * Real.log (x ^ (24 * γ)) := by
    rw [hlogkr]
    have hrhs : (10 ^ 99 : ℝ) * x ^ (24 * γ) * (24 * γ * Real.log x) = (24 / 10 : ℝ) * (x ^ (24 * γ) * Real.log x) := by
      have : (10 ^ 99 : ℝ) * (24 * γ) = 24 / 10 := h1099_eq
      calc (10 ^ 99 : ℝ) * x ^ (24 * γ) * (24 * γ * Real.log x)
          = ((10 ^ 99 : ℝ) * (24 * γ)) * (x ^ (24 * γ) * Real.log x) := by ring
        _ = _ := by rw [this]
    rw [hrhs]
    have hCL8 : 16 * (C_Lstar + 8) ≤ 16 * x ^ ε := by
      have hnn : 0 ≤ C_M + C_rep + Real.log K_aux :=
        add_nonneg (add_nonneg hCM_pos.le hC_rep.le) (Real.log_nonneg (by linarith only [hK_aux]))
      have : C_Lstar + 8 ≤ K_m := by linarith only [hKm_C, hnn]
      linarith only [this.trans hxε]
    have h1' : 16 * (C_Lstar + 8) * x ^ γ ≤ 16 * x ^ (γ + ε) := by
      calc 16 * (C_Lstar + 8) * x ^ γ ≤ (16 * x ^ ε) * x ^ γ := mul_le_mul_of_nonneg_right hCL8 (by positivity)
        _ = 16 * (x ^ ε * x ^ γ) := by ring
        _ = 16 * x ^ (γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h2' := hpow_sep (a := γ + ε) (b := 24 * γ) (by dsimp only [ε]; linarith only [hγ0])
    have h3' : x ^ (γ / 2) ≤ x ^ (γ + ε) := hpow_mono (by dsimp only [ε]; linarith only [hγ0])
    have h4' : R₁ * Real.log (Real.log x) ≤ x ^ (γ + ε) := by
      have h5 : x ^ (3 * ε) ≤ x ^ (γ + ε) := hpow_mono (by dsimp only [ε]; linarith only [hγ0])
      have hnn : 0 ≤ R₁ * Real.log (Real.log x) :=
        mul_nonneg (by linarith only [hR₁]) (Real.log_nonneg (by linarith only [hlogx_ge2]))
      linarith only [hRll, h5, hnn]
    have hge2 : x ^ (24 * γ) ≤ x ^ (24 * γ) * Real.log x := by nlinarith only [hlogx_ge2, Real.rpow_pos_of_pos hxpos (24 * γ)]
    linarith only [h1', h2', h3', h4', hge2, Real.rpow_pos_of_pos hxpos (γ + ε)]
  have hlog2_γ : Real.log 2 ≤ γ * Real.log x := by
    have h1 : Real.exp 1 ≤ x ^ γ := Real.exp_one_lt_d9.le.trans (by linarith only [hxγ_ge])
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp, Real.log_rpow hxpos] at h2
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith only [hlog2, h2]
  have hcnt_err : C_rep * x ^ (21 * γ) * (99 * γ * Real.log x) ≤ (1 / 1000 : ℝ) * x ^ (24 * γ) * Real.log (x ^ (24 * γ)) := by
    rw [hlogkr]
    have hCrep_le : C_rep ≤ x ^ ε := by
      have hnn : 0 ≤ C_M + C_Lstar + Real.log K_aux :=
        add_nonneg (add_nonneg hCM_pos.le hCL_pos.le) (Real.log_nonneg (by linarith only [hK_aux]))
      exact (by linarith only [hKm_C, hnn] : C_rep ≤ K_m).trans hxε
    have ha : C_rep * x ^ (21 * γ) ≤ x ^ (21 * γ + ε) := by
      calc C_rep * x ^ (21 * γ) ≤ x ^ ε * x ^ (21 * γ) := mul_le_mul_of_nonneg_right hCrep_le (by positivity)
        _ = x ^ (21 * γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hsep := hpow_sep (a := 21 * γ + ε) (b := 24 * γ) (by dsimp only [ε]; linarith only [hγ0])
    have hγlog_pos : 0 < γ * Real.log x := mul_pos hγ0 hlogx_pos
    have h1' : 99 * (C_rep * x ^ (21 * γ)) ≤ (24 / 1000 : ℝ) * x ^ (24 * γ) := by
      linarith only [ha, hsep, Real.rpow_pos_of_pos hxpos (21 * γ + ε)]
    have hmul := mul_le_mul_of_nonneg_right h1' hγlog_pos.le
    linarith only [hmul]
  refine ⟨hx100, hlogx_ge2,
    (by linarith only [hxε_100k] : (2 : ℝ) ≤ x ^ ε).trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0])),
    h1, hlogR_le.trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0])), h40γ_le,
    hRll.trans (by
      have := hpow_sep (a := 3 * ε) (b := 24 * γ) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [this, Real.rpow_pos_of_pos hxpos (3 * ε)]),
    h2γ_kr,
    by have := hxε_100k.trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0] : ε ≤ 24 * γ)); linarith only [this],
    by have := hpow_sep (a := 22 * γ) (b := 24 * γ) (by dsimp only [ε]; linarith only [hγ0])
       linarith only [this, Real.rpow_pos_of_pos hxpos (22 * γ)],
    hD₀_bd,
    by have := hpow_sep (a := 2 * γ) (b := 1 / 5) (by dsimp only [ε]; linarith only [hγ_tiny])
       linarith only [this, Real.rpow_pos_of_pos hxpos (2 * γ)],
    hF_bd1, hF_bd2, hJ_bd,
    by linarith only [hexp_2],
    by linarith only [hexp_2, hx100],
    hexp_8, hKaux_log, hCM_bd, hkr_16, hsize_bd,
    by have : (2 : ℝ) ≤ x ^ (98 * γ) := (by linarith only [hxε_100k] : (2 : ℝ) ≤ x ^ ε).trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0]))
       linarith only [this],
    hlog2_γ, hcnt_err,
    by have := hpow_sep (a := 98 * γ) (b := 99 * γ) (by dsimp only [ε]; linarith only [hγ0])
       have hge1 : (1 : ℝ) ≤ x ^ (98 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
       linarith only [this, hge1]⟩

/-- Clean counting step (Step 5) of Proposition 2.2 (`prop_local_main`):
deduces `k ^ (3 * k) ≤ ((B_pool.powersetCard h).image out).card` from `count_reference_choices`. -/
private lemma prop_local_main_count
    {x γ C_rep : ℝ} {k h B₀ : ℕ} {B_pool : Finset ℕ} {out : Finset ℕ → ℕ}
    (hxpos : 0 < x) (_hγ0 : 0 < γ) (hC_rep : 0 < C_rep)
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hlogk_pos : 0 < Real.log (k : ℝ))
    (hx_kr : x ^ (24 * γ) = (k : ℝ))
    (hB_pool_card : B_pool.card = B₀) (hB₀_eq : B₀ = ⌊x ^ (98 * γ)⌋₊)
    (hh_pos : 1 ≤ h) (hh_le_B0 : h ≤ B_pool.card)
    (hh_ge99 : (99 / 100 : ℝ) * (k : ℝ) ≤ (h : ℝ)) (hh_le_k : (h : ℝ) ≤ (k : ℝ))
    (hB0_half : (1 / 2 : ℝ) * x ^ (98 * γ) ≤ x ^ (98 * γ) - 1)
    (hlog2_γ : Real.log 2 ≤ γ * Real.log x)
    (hcnt_err : (C_rep * x ^ (21 * γ)) * (99 * γ * Real.log x) ≤ (1 / 1000 : ℝ) * (k : ℝ) * Real.log (k : ℝ))
    (hB0_le_99 : x ^ (98 * γ) + 1 ≤ x ^ (99 * γ))
    (hsub : ∀ v₀ ∈ B_pool.powersetCard h, (out v₀).primeFactors ∩ B_pool ⊆ v₀)
    (hcost : ∀ v₀ ∈ B_pool.powersetCard h,
      (v₀ \ ((out v₀).primeFactors ∩ B_pool)).card ≤ ⌊C_rep * x ^ (21 * γ)⌋₊) :
    k ^ (3 * k) ≤ ((B_pool.powersetCard h).image out).card := by
  set m_rep : ℕ := ⌊C_rep * x ^ (21 * γ)⌋₊
  set N_out : Finset ℕ := (B_pool.powersetCard h).image out
  have hlog_cnt := count_reference_choices B_pool h m_rep hh_pos hh_le_B0 out hsub hcost
  have hN_pos : 0 < N_out.card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.powersetCard_nonempty.mpr hh_le_B0) out)
  have hlog_B0_h : 73 * γ * Real.log x ≤ Real.log ((B_pool.card : ℝ) / (h : ℝ)) := by
    have hB_lo : (1 / 2 : ℝ) * x ^ (98 * γ) ≤ (B_pool.card : ℝ) := by
      rw [hB_pool_card, hB₀_eq]
      exact hB0_half.trans (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
    have hdiv_ge : (1 / 2 : ℝ) * x ^ (74 * γ) ≤ (B_pool.card : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hh_pos)]
      calc (1 / 2 : ℝ) * x ^ (74 * γ) * (h : ℝ)
          ≤ (1 / 2 : ℝ) * x ^ (74 * γ) * x ^ (24 * γ) :=
            mul_le_mul_of_nonneg_left (hx_kr ▸ hh_le_k) (by positivity)
        _ = (1 / 2 : ℝ) * x ^ (98 * γ) := by rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ (B_pool.card : ℝ) := hB_lo
    have hlog1 := Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hxpos,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog1
    linarith only [hlog1, hlog2_γ]
  have hmain : (99 / 100 : ℝ) * (73 / 24 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) ≤
      (h : ℝ) * Real.log ((B_pool.card : ℝ) / (h : ℝ)) := by
    have hlogk_eq : Real.log (k : ℝ) = 24 * γ * Real.log x := by rw [← hx_kr, Real.log_rpow hxpos]
    have h1 : (73 : ℝ) * γ * Real.log x = (73 / 24 : ℝ) * Real.log (k : ℝ) := by rw [hlogk_eq]; ring
    rw [h1] at hlog_B0_h
    calc (99 / 100 : ℝ) * (73 / 24 : ℝ) * ((k : ℝ) * Real.log (k : ℝ))
        = ((99 / 100 : ℝ) * (k : ℝ)) * ((73 / 24 : ℝ) * Real.log (k : ℝ)) := by ring
      _ ≤ (h : ℝ) * Real.log ((B_pool.card : ℝ) / (h : ℝ)) :=
          mul_le_mul hh_ge99 hlog_B0_h (by positivity) (Nat.cast_nonneg h)
  have herr : (m_rep : ℝ) * Real.log ((B_pool.card : ℝ) + 1) ≤
      (1 / 1000 : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := by
    have hm_le : (m_rep : ℝ) ≤ C_rep * x ^ (21 * γ) := Nat.floor_le (by positivity)
    have hB1_le : (B_pool.card : ℝ) + 1 ≤ x ^ (99 * γ) := by
      rw [hB_pool_card, hB₀_eq]
      exact (add_le_add (Nat.floor_le (by positivity)) le_rfl).trans hB0_le_99
    have hlogB1 : Real.log ((B_pool.card : ℝ) + 1) ≤ 99 * γ * Real.log x :=
      (Real.log_le_log (by positivity) hB1_le).trans_eq (Real.log_rpow hxpos _)
    have h1 := mul_le_mul hm_le hlogB1
      (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) B_pool.card])) (by positivity)
    linarith only [h1, hcnt_err]
  have hlog_ge : Real.log ((k ^ (3 * k) : ℕ) : ℝ) ≤ Real.log (N_out.card : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hkk_pos : 0 < (k : ℝ) * Real.log (k : ℝ) := mul_pos hk_pos hlogk_pos
    linarith only [hlog_cnt, hmain, herr, hkk_pos]
  exact_mod_cast (Real.log_le_log_iff (by rw [Nat.cast_pow]; exact pow_pos hk_pos _) (Nat.cast_pos.mpr hN_pos)).mp hlog_ge

/-- **Proposition 2.2 (`prop_local_main`)**:
Conditional on `AnalyticInputs`, for any fixed `R₁ ≥ 2` and `0 < κ' < 1/2`, there exists
`k₀ ≥ 100` such that for every `ν ∈ {1, 2}`, every `k ≥ k₀`, and every `LocalPrescription ν k`
with `B ≤ (log k)^R₁`, `B / |Ω| ≤ (log k)^κ'`, and `log H ≤ k^(1/24)`, there exist `b ∈ Ω`
and a set `N_out` of at least `k^(3k)` integers `n ∈ InW ν` satisfying:
* `n.primeFactors.card = k` and `n ≤ k^(10^99 * k)`,
* `lp.d ∣ n`, `n / lp.d ≡ lp.U b [MOD lp.H]`, and `Nat.Coprime lp.d (n / lp.d)`,
* exact prime-class decomposition with 3 distinct primes `p₀ ≡ c₀ b [MOD H]`, `r₁ ≡ a₁ b [MOD B]`,
  `r₂ ≡ a₂ b [MOD B]` and all other prime factors of `n / lp.d` exceeding `k` and congruent to `b mod B`. -/
theorem prop_local_main
    (hA : AnalyticInputs)
    {R₁ κ' : ℝ} (hR₁ : 2 ≤ R₁) (hκ'0 : 0 < κ') (hκ'1 : κ' < 1 / 2) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧
      ∀ {ν k : ℕ}, (ν = 1 ∨ ν = 2) → ∀ (lp : LocalPrescription ν k),
        k₀ ≤ k →
        (lp.B : ℝ) ≤ (Real.log (k : ℝ)) ^ R₁ →
        (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log (k : ℝ)) ^ κ' →
        Real.log (lp.H : ℝ) ≤ (k : ℝ) ^ (1 / 24 : ℝ) →
        ∃ b ∈ lp.Ω, ∃ N_out : Finset ℕ,
          k ^ (3 * k) ≤ N_out.card ∧
          ∀ n ∈ N_out,
            InW ν n ∧
            n.primeFactors.card = k ∧
            n ≤ k ^ (10 ^ 99 * k) ∧
            lp.d ∣ n ∧
            n / lp.d ≡ lp.U b [MOD lp.H] ∧
            Nat.Coprime lp.d (n / lp.d) ∧
            ∃ p₀ r₁ r₂ : ℕ,
              p₀ ∈ (n / lp.d).primeFactors ∧ r₁ ∈ (n / lp.d).primeFactors ∧ r₂ ∈ (n / lp.d).primeFactors ∧
              p₀ ≠ r₁ ∧ p₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
              p₀ ≡ lp.c₀ b [MOD lp.H] ∧ r₁ ≡ lp.a₁ b [MOD lp.B] ∧ r₂ ≡ lp.a₂ b [MOD lp.B] ∧
              ∀ p ∈ (n / lp.d).primeFactors,
                k < p ∧ (p ≠ p₀ → p ≠ r₁ → p ≠ r₂ → p ≡ b [MOD lp.B]) := by
  set γ : ℝ := gamma0
  have hγ0 : 0 < γ := gamma0_pos
  have hγ_tiny : γ < 1 / 400000 := by
    dsimp only [γ]; unfold gamma0; rw [zpow_neg]
    have h1 : (10 : ℝ) ^ (6 : ℕ) < (10 : ℝ) ^ (100 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2 : ((10 : ℝ) ^ (100 : ℕ))⁻¹ < ((10 : ℝ) ^ (6 : ℕ))⁻¹ := inv_strictAnti₀ (by positivity) h1
    norm_num at h2 ⊢
  have h40γ_lt_b0 : 40 * γ < b0 := by
    dsimp only [γ]; unfold gamma0 b0; rw [zpow_neg]
    have h1 : (10 : ℝ) ^ (6 : ℕ) < (10 : ℝ) ^ (100 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2 : ((10 : ℝ) ^ (100 : ℕ))⁻¹ < ((10 : ℝ) ^ (6 : ℕ))⁻¹ := inv_strictAnti₀ (by positivity) h1
    norm_num at h2 ⊢
  set C_Lstar : ℝ := 8 / γ + 202
  set C_M : ℝ := 32 * C_Lstar + 300
  have hCM_pos : 0 < C_M := by dsimp only [C_M, C_Lstar]; positivity
  -- Collect all 7 analytic thresholds (fixed independent of k and lp)
  obtain ⟨c_w, hc_w, x₁, hx₁, hwin⟩ :=
    localPrescription_window_i hA.smoothMass hA.hughes hA.pntMertens (by linarith only [hR₁]) hκ'0 hκ'1
  obtain ⟨x₂, hx₂, hres⟩ := lem_reserve hA.pntMertens false 0 (α := γ / 4) (γ := γ) (H₀ := 40)
    (R₁ := R₁) (δ₀ := γ / 500) (δ := γ / 100)
    (by positivity) hγ0 (by linarith only [hγ0]) le_rfl h40γ_lt_b0 (fun _ => rfl) (fun h => absurd h (by decide))
    (by linarith only [hR₁]) (by positivity) (by linarith only [hγ0]) (by linarith only [hγ0])
  obtain ⟨x₃, hx₃, hpm_thm⟩ := preModulus_group hA.dirichletChar hγ0 hγ_tiny
  obtain ⟨x₄, hx₄, hextras_thm⟩ := lem_extras hA.dirichletChar hA.pntMertens hγ0 (by linarith only [hγ_tiny]) hR₁
  obtain ⟨K_aux, hK_aux, hchoose_thm⟩ := choose_auxiliary_prime hA.dirichletChar hA.pntMertens
  obtain ⟨x₅, hx₅, hprune_thm⟩ := lem_prune_ratio_group hA.dirichletChar hγ0 hγ_tiny le_rfl
    (by positivity : (0 : ℝ) < γ / 100) (by linarith only [hγ0] : γ / 100 < γ / 40) hCM_pos
  obtain ⟨C_rep, x₆, hC_rep, hx₆, hassem_thm⟩ := prop_assembly hA.primeIdeal hγ0 (by linarith only [hγ_tiny])
    le_rfl (by positivity : (0 : ℝ) < γ / 100) (by linarith only [hγ0] : γ / 100 < γ / 40) hCM_pos
  let x_base : ℝ := max (max (max x₁ x₂) (max x₃ x₄)) (max x₅ x₆)
  have hx_base100 : 100 ≤ x_base :=
    hx₁.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  obtain ⟨x₀, hx₀_base, harith⟩ := prop_local_main_arith hc_w hR₁ hK_aux hC_rep hx_base100
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by linarith only [hx_base100]) hx₀_base
  let k₀ : ℕ := ⌈x₀ ^ (24 * γ)⌉₊ + 100
  refine ⟨k₀, by omega, fun {ν k} hν lp hk hB_k hratio_k hH_k => ?_⟩
  have hk100 : 100 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Set x = k^(1 / (24 γ)) so x^(24 γ) = k!
  set x : ℝ := (k : ℝ) ^ (1 / (24 * γ))
  have hx_ge_x₀ : x₀ ≤ x := by
    have hk_ge : x₀ ^ (24 * γ) ≤ (k : ℝ) := by
      have h1 : (⌈x₀ ^ (24 * γ)⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show ⌈x₀ ^ (24 * γ)⌉₊ ≤ k by omega)
      exact (Nat.le_ceil _).trans h1
    calc x₀ = (x₀ ^ (24 * γ)) ^ (1 / (24 * γ)) := by
          rw [← Real.rpow_mul hx₀_pos.le, mul_one_div_cancel (by positivity : 24 * γ ≠ 0), Real.rpow_one]
      _ ≤ x := Real.rpow_le_rpow (by positivity) hk_ge (by positivity)
  have hx_kr : x ^ (24 * γ) = (k : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_mul hk_pos.le, one_div_mul_cancel (by positivity : 24 * γ ≠ 0), Real.rpow_one]
  have hx_γ : x ^ γ = (k : ℝ) ^ (1 / 24 : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_mul hk_pos.le]
    congr 1; field_simp [hγ0.ne']
  -- Unpack all arithmetic inequalities at x
  obtain ⟨hx100, hlogx_ge2, hxγ20, hcw_bd, hlogR1_40, h40_qtr, h2Rll, h2x2γ, h3_kr, hx22_99,
    hD₀_35, h35_100, hF_pool_ok, hF_free_ok, hJ_bd, hR₀_gt_x, hR₀_200, hz₀_ge,
    hKaux_bd, hCM_Qmax, hkr_16, hsize_bd, hB0_half, hlog2_γ, hcnt_err, hB0_le_99⟩ := harith x hx_ge_x₀
  have hγ_rfl : gamma0 = γ := rfl
  have hCL_rfl : 8 / γ + 202 = C_Lstar := rfl
  have hCM_rfl : 32 * C_Lstar + 300 = C_M := rfl
  simp only [hγ_rfl, hCL_rfl, hCM_rfl] at hxγ20 hcw_bd hlogR1_40 h40_qtr h2Rll h2x2γ h3_kr hx22_99 hD₀_35 h35_100 hF_pool_ok hF_free_ok hJ_bd hR₀_gt_x hR₀_200 hz₀_ge hKaux_bd hCM_Qmax hkr_16 hsize_bd hB0_half hlog2_γ hcnt_err hB0_le_99
  rw [hx_kr] at h2Rll h2x2γ h3_kr hx22_99 hkr_16 hsize_bd hcnt_err
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hlogk_le_logx : Real.log (k : ℝ) ≤ Real.log x := by
    rw [← hx_kr, Real.log_rpow hxpos]
    have : 24 * γ ≤ 1 := by linarith only [hγ_tiny]
    nlinarith only [this, hlogx_pos]
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hB_x : (lp.B : ℝ) ≤ (Real.log x) ^ R₁ :=
    hB_k.trans (Real.rpow_le_rpow hlogk_pos.le hlogk_le_logx (by linarith only [hR₁]))
  have hratio_x : (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log x) ^ κ' :=
    hratio_k.trans (Real.rpow_le_rpow hlogk_pos.le hlogk_le_logx hκ'0.le)
  have hH_xγ : Real.log (lp.H : ℝ) ≤ x ^ γ := hx_γ ▸ hH_k
  -- Step 1: Window primes (Proposition 4.1(i)) & reserve (Lemma 4.2)
  have hx1 : x₁ ≤ x := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx₀_base).trans hx_ge_x₀
  have hx2 : x₂ ≤ x := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx₀_base).trans hx_ge_x₀
  have hx3 : x₃ ≤ x := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx₀_base).trans hx_ge_x₀
  have hx4 : x₄ ≤ x := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx₀_base).trans hx_ge_x₀
  have hx5 : x₅ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans (hx₀_base.trans hx_ge_x₀)
  have hx6 : x₆ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans (hx₀_base.trans hx_ge_x₀)
  obtain ⟨b, hb, a, _, wp, hcw_wp, hwp_B⟩ := hwin x hx1 lp hB_x hratio_x
  have hD_pos : 0 < lp.B / lp.g := Nat.div_pos (Nat.le_of_dvd lp.B_pos lp.g_dvd_B) lp.g_pos
  have hgD_eq : lp.g * (lp.B / lp.g) = lp.B := Nat.mul_div_cancel' lp.g_dvd_B
  have hgD_bd : ((lp.g * (lp.B / lp.g) : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ := by rwa [hgD_eq]
  have hwp_r1 : wp.r = 1 := by have h := wp.hr_spec; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h.1
  have hwp_card : x ^ (1 - γ / 500) / (wp.r : ℝ) ≤ (wp.S.card : ℝ) := by
    rw [hwp_r1, Nat.cast_one, div_one]
    have hgφ_le : (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) ≤ (Real.log x) ^ R₁ := by
      have h1 : lp.g * (lp.B / lp.g).totient ≤ lp.g * (lp.B / lp.g) := Nat.mul_le_mul_left _ (Nat.totient_le _)
      rw [hgD_eq] at h1
      exact (by exact_mod_cast h1 : (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) ≤ (lp.B : ℝ)).trans hB_x
    have hden_le : (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) * (wp.r : ℝ) * Real.log x ≤ (Real.log x) ^ (R₁ + 1) := by
      rw [hwp_r1, Nat.cast_one, mul_one, Real.rpow_add hlogx_pos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hgφ_le hlogx_pos.le
    have hden_pos : 0 < (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) * (wp.r : ℝ) * Real.log x :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr lp.g_pos) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD_pos)))
        (by rw [hwp_r1]; norm_num)) hlogx_pos
    have hlo1 : c_w * x / (Real.log x) ^ (R₁ + 1) ≤ (wp.S.card : ℝ) := by
      have h1 := wp.hcard
      have h2 : c_w * x / (Real.log x) ^ (R₁ + 1) ≤
          wp.c_prop * x / ((lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) * (wp.r : ℝ) * Real.log x) :=
        div_le_div₀ (mul_nonneg (hc_w.le.trans hcw_wp) hxpos.le) (mul_le_mul_of_nonneg_right hcw_wp hxpos.le) hden_pos hden_le
      exact h2.trans h1
    have hlo2 : x ^ (1 - γ / 500) ≤ c_w * x / (Real.log x) ^ (R₁ + 1) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _), Real.rpow_sub hxpos, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc_w).mp hcw_bd) (Real.rpow_pos_of_pos hxpos (1 - γ / 500)).le
      have hrew : x / x ^ (γ / 500) * (Real.log x) ^ (R₁ + 1) ≤ c_w * x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
        have h3 := (div_le_iff₀ hc_w).mp hcw_bd
        calc x * (Real.log x) ^ (R₁ + 1) ≤ x * (x ^ (γ / 500) * c_w) := mul_le_mul_of_nonneg_left h3 hxpos.le
          _ = c_w * x * x ^ (γ / 500) := by ring
      exact hrew
    exact hlo2.trans hlo1
  obtain ⟨rd, hrd_r, hrd_sub, hrd_Prem_card⟩ := hres x hx2 lp.g (lp.B / lp.g) a lp.g_pos hD_pos hgD_bd wp wp.S Subset.rfl hwp_card
  have hrd_r1 : rd.r = 1 := hrd_r.trans hwp_r1
  have hrd_L_copB : Nat.Coprime rd.L lp.B := by simpa only [hgD_eq] using rd.hL_cop
  have hloc_H : lp.B.primeFactors = lp.H.primeFactors := lp.S_eq_B.symm.trans lp.S_eq_H
  -- Step 2: Pre-modulus character group (Section 8.1)
  have hhtL : Nat.Coprime rd.t rd.L := by
    refine Nat.coprime_of_dvd fun q hq hqt hqL => ?_
    have h1 : q ∣ rd.t ^ 4 := dvd_pow hqt (by decide)
    have hmod : rd.t ^ 4 ≡ 1 [MOD q] := rd.ht_ord4.of_dvd hqL
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1)))
  set Q_max : ℕ := ⌊Real.exp (x ^ (5 * γ / 4))⌋₊
  obtain ⟨pm, hpm_lmax⟩ := hpm_thm x hx3 rd.L rd.t lp.B lp.H rd.hL_pos rd.hL_le hhtL lp.B_pos lp.H_pos
    lp.B_dvd_H hloc_H hrd_L_copB (by linarith only [hH_xγ, Real.rpow_pos_of_pos hxpos γ]) rd.P_rem
    (fun p hp => let hm := rd.hmem p (Finset.mem_union_right _ hp); ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1⟩)
    hrd_Prem_card
  -- Step 3: Reserve B_pool ⊆ rd.F.filter (Coprime · pm.D₀) of size B₀ = ⌊x^(98 γ)⌋₊!
  have hpm_lmaxR : (pm.l_max : ℝ) ≤ 32 * x ^ (γ / 100) :=
    (Nat.cast_le.mpr hpm_lmax).trans (Nat.floor_le (by positivity))
  have hD₀_log_35 : Real.log (pm.D₀ : ℝ) ≤ 35 * x ^ (2 * γ) := by
    have hlogL : Real.log (rd.L : ℝ) ≤ Real.log (x ^ (1 / 7 : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr rd.hL_pos) rd.hL_le
    have hmul : (pm.l_max : ℝ) * x ^ (5 * γ / 4) ≤ 32 * x ^ (γ / 100) * x ^ (5 * γ / 4) :=
      mul_le_mul_of_nonneg_right hpm_lmaxR (by positivity)
    linarith only [pm.hD₀_log, hlogL, hH_xγ, hmul, hD₀_35]
  set B₀ : ℕ := ⌊x ^ (98 * γ)⌋₊
  have hF_copD₀_ge : B₀ ≤ (rd.F.filter (fun p => Nat.Coprime p pm.D₀)).card := by
    have hbad_sub : rd.F.filter (fun p => ¬ Nat.Coprime p pm.D₀) ⊆ pm.D₀.primeFactors := fun p hp => by
      obtain ⟨hpF, hnc⟩ := Finset.mem_filter.mp hp
      have hpr := (rd.hmem p (Finset.mem_union_left _ hpF)).1
      exact Nat.mem_primeFactors.mpr ⟨hpr, by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), pm.hD₀_pos.ne'⟩
    have hbad_le : ((rd.F.filter (fun p => ¬ Nat.Coprime p pm.D₀)).card : ℝ) ≤ 70 * x ^ (2 * γ) := by
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hbad_sub)).trans (primeFactors_card_le_two_log pm.hD₀_pos)
      linarith only [h1, hD₀_log_35]
    have hsum := Finset.card_filter_add_card_filter_not (s := rd.F) (p := fun p => Nat.Coprime p pm.D₀)
    have hF_eq : rd.F.card = ⌊x ^ (99 * γ)⌋₊ := by simpa using rd.hF_card
    have hF_lo : x ^ (99 * γ) - 1 ≤ (rd.F.card : ℝ) := by
      rw [hF_eq]; exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have hB0_hi : (B₀ : ℝ) ≤ x ^ (98 * γ) := Nat.floor_le (by positivity)
    have hcast : ((rd.F.filter (fun p => Nat.Coprime p pm.D₀)).card : ℝ) +
        ((rd.F.filter (fun p => ¬ Nat.Coprime p pm.D₀)).card : ℝ) = (rd.F.card : ℝ) := by exact_mod_cast hsum
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hcast, hbad_le, hF_lo, hB0_hi, hF_pool_ok])
  obtain ⟨B_pool, hB_pool_sub_filt, hB_pool_card⟩ := Finset.exists_subset_card_eq hF_copD₀_ge
  have hB_pool_sub_F : B_pool ⊆ rd.F := hB_pool_sub_filt.trans (Finset.filter_subset _ _)
  have hB_pool_copD₀ : ∀ p ∈ B_pool, Nat.Coprime p pm.D₀ := fun p hp => (Finset.mem_filter.mp (hB_pool_sub_filt hp)).2
  have hB_pool_B : ∀ p ∈ B_pool, p ≡ b [MOD lp.B] := fun p hp => hwp_B p (hrd_sub (Finset.mem_union_left _ (hB_pool_sub_F hp)))
  -- Basic bounds on lp.d (using lp.d ∣ lp.B!)
  have hd_pos : 0 < lp.d := Nat.pos_of_ne_zero lp.d_sf.ne_zero
  have hd_dvd_B : lp.d ∣ lp.B := by
    rw [← Nat.prod_primeFactors_of_squarefree lp.d_sf]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (lp.S_eq_B ▸ lp.d_sub_S)).trans (Nat.prod_primeFactors_dvd lp.B)
  have hd_le_B : (lp.d : ℝ) ≤ (lp.B : ℝ) := by exact_mod_cast Nat.le_of_dvd lp.B_pos hd_dvd_B
  have hd_primes_le : ∀ q ∈ lp.d.primeFactors, (q : ℝ) ≤ x ^ (40 * γ) := fun q hq =>
    ((by exact_mod_cast Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hq) : (q : ℝ) ≤ (lp.d : ℝ)).trans hd_le_B).trans
      (hB_x.trans hlogR1_40)
  have hw_le : (lp.d.primeFactors.card : ℝ) ≤ (k : ℝ) / 300 := by
    have h1 : (lp.d.primeFactors.card : ℝ) ≤ 2 * Real.log (lp.d : ℝ) := primeFactors_card_le_two_log hd_pos
    have h2 : Real.log (lp.d : ℝ) ≤ R₁ * Real.log (Real.log x) := by
      calc Real.log (lp.d : ℝ) ≤ Real.log ((Real.log x) ^ R₁) := Real.log_le_log (Nat.cast_pos.mpr hd_pos) (hd_le_B.trans hB_x)
        _ = R₁ * Real.log (Real.log x) := Real.log_rpow hlogx_pos R₁
    linarith only [h1, h2, h2Rll]
  -- Fix s = ⌈x^(2 γ)⌉₊ and h = k - w - 3 - s!
  set s : ℕ := ⌈x ^ (2 * γ)⌉₊
  have hs_lo : x ^ (2 * γ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_hi : (s : ℝ) ≤ 2 * x ^ (2 * γ) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le (2 * γ))
    have h2 : (1 : ℝ) ≤ x ^ (2 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [h1, h2]
  have hs_kr : (s : ℝ) ≤ (k : ℝ) / 300 := hs_hi.trans h2x2γ
  set w : ℕ := lp.d.primeFactors.card
  set h : ℕ := k - w - 3 - s
  have hsum_ws : w + 3 + s ≤ k := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith only [hw_le, h3_kr, hs_kr, hk_pos])
  have hh_cast : (h : ℝ) = (k : ℝ) - (w : ℝ) - 3 - (s : ℝ) := by
    have : w + 3 + s ≤ k := hsum_ws
    dsimp only [h]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hh_ge99 : (99 / 100 : ℝ) * (k : ℝ) ≤ (h : ℝ) := by linarith only [hh_cast, hw_le, h3_kr, hs_kr]
  have hh_le_k : (h : ℝ) ≤ (k : ℝ) := by linarith only [hh_cast, Nat.cast_nonneg (α := ℝ) w, Nat.cast_nonneg (α := ℝ) s]
  have hh_ge_x22 : x ^ (22 * γ) ≤ (h : ℝ) := hx22_99.trans hh_ge99
  have hh_pos : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_rpow hx_ge1 (by positivity)).trans hh_ge_x22
    exact_mod_cast this
  have hh_le_B0 : h ≤ B_pool.card := by
    rw [hB_pool_card]
    have h1 : (h : ℝ) ≤ x ^ (98 * γ) - 1 := by
      have h2 : x ^ (24 * γ) ≤ x ^ (98 * γ) / 2 := by
        have h4 : (2 : ℝ) ≤ x ^ (74 * γ) := hxγ20.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
        have hmul := mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hxpos (24 * γ)).le
        rw [← Real.rpow_add hxpos, show 74 * γ + 24 * γ = 98 * γ by ring] at hmul
        linarith only [hmul]
      linarith only [hh_le_k, hx_kr, h2, hB0_half]
    have h2 : x ^ (98 * γ) - 1 ≤ (B₀ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    exact Nat.cast_le.mp (h1.trans h2)
  -- Check B_pool reserve slack for prop_assembly
  have hF_diff_card : C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ ((rd.F \ B_pool).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hB_pool_sub_F, Nat.cast_sub (Finset.card_le_card hB_pool_sub_F), hB_pool_card]
    have hF_eq : rd.F.card = ⌊x ^ (99 * γ)⌋₊ := by simpa using rd.hF_card
    have hF_lo : x ^ (99 * γ) - 1 ≤ (rd.F.card : ℝ) := by
      rw [hF_eq]; exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have hB0_hi : (B₀ : ℝ) ≤ x ^ (98 * γ) := Nat.floor_le (by positivity)
    linarith only [hF_lo, hB0_hi, hF_free_ok]
  -- Check J card log bound for lem_extras
  haveI : NeZero lp.B := ⟨lp.B_pos.ne'⟩
  haveI : NeZero pm.D₀ := ⟨pm.hD₀_pos.ne'⟩
  have hJ_log : Real.log (Fintype.card pm.J : ℝ) ≤ x ^ (γ / 50) := by
    have hJ_pos : 0 < Fintype.card pm.J := Fintype.card_pos_iff.mpr ⟨⟨1, pm.J.one_mem⟩⟩
    have hLφ_pos : 0 < rd.L.totient := Nat.totient_pos.mpr rd.hL_pos
    have hBφ_pos : 0 < lp.B.totient := Nat.totient_pos.mpr lp.B_pos
    have hm1_pos : 0 < max 1 pm.l_max := lt_of_lt_of_le one_pos (le_max_left 1 pm.l_max)
    have h1 : Real.log (Fintype.card pm.J : ℝ) ≤
        Real.log (rd.L.totient : ℝ) + Real.log (lp.B.totient : ℝ) +
          (pm.l_max : ℝ) * Real.log ((max 1 pm.l_max : ℕ) : ℝ) := by
      calc Real.log (Fintype.card pm.J : ℝ)
          ≤ Real.log ((rd.L.totient : ℝ) * (lp.B.totient : ℝ) * ((max 1 pm.l_max : ℕ) : ℝ) ^ pm.l_max) :=
            Real.log_le_log (Nat.cast_pos.mpr hJ_pos) (by exact_mod_cast pm.hJ_card)
        _ = Real.log (rd.L.totient : ℝ) + Real.log (lp.B.totient : ℝ) +
              (pm.l_max : ℝ) * Real.log ((max 1 pm.l_max : ℕ) : ℝ) := by
            rw [Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hLφ_pos.ne') (Nat.cast_ne_zero.mpr hBφ_pos.ne'))
                (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm1_pos.ne')),
              Real.log_mul (Nat.cast_ne_zero.mpr hLφ_pos.ne') (Nat.cast_ne_zero.mpr hBφ_pos.ne'),
              Real.log_pow]
    have hLφ_le : Real.log (rd.L.totient : ℝ) ≤ Real.log (x ^ (1 / 7 : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hLφ_pos) ((by exact_mod_cast Nat.totient_le rd.L : (rd.L.totient : ℝ) ≤ (rd.L : ℝ)).trans rd.hL_le)
    have hBφ_le : Real.log (lp.B.totient : ℝ) ≤ R₁ * Real.log (Real.log x) := by
      calc Real.log (lp.B.totient : ℝ)
          ≤ Real.log ((Real.log x) ^ R₁) := Real.log_le_log (Nat.cast_pos.mpr hBφ_pos)
            ((by exact_mod_cast Nat.totient_le lp.B : (lp.B.totient : ℝ) ≤ (lp.B : ℝ)).trans hB_x)
        _ = R₁ * Real.log (Real.log x) := Real.log_rpow hlogx_pos R₁
    have hmax_le : ((max 1 pm.l_max : ℕ) : ℝ) ≤ max 1 (32 * x ^ (γ / 100)) := by
      rw [Nat.cast_max, Nat.cast_one]; exact max_le_max_left 1 hpm_lmaxR
    have hml_le : (pm.l_max : ℝ) * Real.log ((max 1 pm.l_max : ℕ) : ℝ) ≤
        32 * x ^ (γ / 100) * Real.log (max 1 (32 * x ^ (γ / 100))) :=
      mul_le_mul hpm_lmaxR (Real.log_le_log (Nat.cast_pos.mpr hm1_pos) hmax_le)
        (Real.log_nonneg (by exact_mod_cast hm1_pos)) (by positivity)
    linarith only [h1, hLφ_le, hBφ_le, hml_le, hJ_bd]
  have h30B : 30 ∣ lp.B := by
    have h2 : 2 ∣ lp.B := Nat.dvd_of_mem_primeFactors (lp.S_eq_B ▸ lp.two_mem)
    have h3 : 3 ∣ lp.B := Nat.dvd_of_mem_primeFactors (lp.S_eq_B ▸ lp.three_mem)
    have h5 : 5 ∣ lp.B := Nat.dvd_of_mem_primeFactors (lp.S_eq_B ▸ lp.five_mem)
    exact (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3) h5
  -- Step 4: For EVERY v₀ ∈ B_pool.powersetCard h, assemble n(v₀)!
  have hbuild_one : ∀ v₀ ∈ B_pool.powersetCard h,
      ∃ n : ℕ,
        InW ν n ∧ n.primeFactors.card = k ∧ n ≤ k ^ (10 ^ 99 * k) ∧
        lp.d ∣ n ∧ n / lp.d ≡ lp.U b [MOD lp.H] ∧ Nat.Coprime lp.d (n / lp.d) ∧
        (∃ p₀ r₁ r₂ : ℕ,
          p₀ ∈ (n / lp.d).primeFactors ∧ r₁ ∈ (n / lp.d).primeFactors ∧ r₂ ∈ (n / lp.d).primeFactors ∧
          p₀ ≠ r₁ ∧ p₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
          p₀ ≡ lp.c₀ b [MOD lp.H] ∧ r₁ ≡ lp.a₁ b [MOD lp.B] ∧ r₂ ≡ lp.a₂ b [MOD lp.B] ∧
          ∀ p ∈ (n / lp.d).primeFactors,
            k < p ∧ (p ≠ p₀ → p ≠ r₁ → p ≠ r₂ → p ≡ b [MOD lp.B])) ∧
        n.primeFactors ∩ B_pool ⊆ v₀ ∧
        (v₀ \ (n.primeFactors ∩ B_pool)).card ≤ ⌊C_rep * x ^ (21 * γ)⌋₊ := by
    intro v₀ hv₀_pow
    obtain ⟨hv₀_sub_B, hv₀_card⟩ := Finset.mem_powersetCard.mp hv₀_pow
    have hv₀_F : v₀ ⊆ rd.F := hv₀_sub_B.trans hB_pool_sub_F
    have hv₀_D₀ : ∀ f ∈ v₀, Nat.Coprime f pm.D₀ := fun f hf => hB_pool_copD₀ f (hv₀_sub_B hf)
    have hv₀_H : ∀ f ∈ v₀, Nat.Coprime f lp.H := fun f hf => (hv₀_D₀ f hf).coprime_dvd_right pm.hH_dvd
    have hv₀_B : ∀ f ∈ v₀, f ≡ b [MOD lp.B] := fun f hf => hB_pool_B f (hv₀_sub_B hf)
    have hp_star_B : pm.p_star ≡ b [MOD lp.B] := hwp_B pm.p_star (hrd_sub (Finset.mem_union_right _ pm.hp_star_mem))
    -- 4a: Lemma 8.1 -> r₁, r₂
    set Y_D₀ := targetUnit lp.H_pos pm.hD₀_pos hloc_H pm.hsPart_eq (lp.S_eq_B ▸ lp.d_sub_S) hd_pos
      (lp.U_coprime b hb) (lp.c₀_coprime b hb)
    set v₀_D₀ : (ZMod pm.D₀)ˣ := ZMod.unitOfCoprime (∏ f ∈ v₀, f) (Nat.Coprime.prod_left hv₀_D₀)
    set p_star_u : (ZMod pm.D₀)ˣ := ZMod.unitOfCoprime pm.p_star pm.hp_star_cop
    set y_star : (ZMod pm.D₀)ˣ := Y_D₀ * (v₀_D₀ * p_star_u ^ s)⁻¹
    have hy_modB : ZMod.castHom pm.hB_dvd (ZMod lp.B) (y_star : ZMod pm.D₀) =
        (lp.a₁ b : ZMod lp.B) * (lp.a₂ b : ZMod lp.B) :=
      y_star_mod_B lp hb pm.hD₀_pos pm.hB_dvd pm.hH_dvd pm.hsPart_eq hv₀_D₀ hv₀_B pm.hp_star_cop hp_star_B
        (by rw [hv₀_card]; dsimp only [h, w]; omega)
    have hv₀_card25 : (v₀.card : ℝ) ≤ x ^ (25 * γ) := by
      rw [hv₀_card]; exact hh_le_k.trans (hx_kr ▸ Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
    obtain ⟨r₁, r₂, hr1_pr, hr2_pr, hr_ne, hr1_gt, hr1_le, hr2_gt, hr2_le, hr1_B, hr2_B,
        hr1_D₀, hr2_D₀, hr12_J, hforb_small, hno_opp⟩ :=
      hextras_thm x hx4 lp.B pm.D₀ h30B pm.hB_dvd hB_x (hD₀_log_35.trans h35_100) pm.J pm.hJ_B hJ_log
        rd.σ v₀ (fun f hf => let hm := rd.hmem f (Finset.mem_union_left _ (hv₀_F hf)); ⟨hm.1, hm.2.1, hm.2.2.1⟩)
        hv₀_card25 (lp.a₁ b) (lp.a₂ b) (lp.a₁_coprime b hb) (lp.a₂_coprime b hb) y_star hy_modB
    set R₀ : ℕ := 2 * ⌊Real.exp (x ^ (γ / 2)) / 2⌋₊
    set z₀ : ℝ := Real.exp (x ^ (γ / 8))
    have hR₀_even : Even R₀ := ⟨⌊Real.exp (x ^ (γ / 2)) / 2⌋₊, by dsimp only [R₀]; ring⟩
    have hR₀_hi : (R₀ : ℝ) ≤ Real.exp (x ^ (γ / 2)) := by
      have h1 : (⌊Real.exp (x ^ (γ / 2)) / 2⌋₊ : ℝ) ≤ Real.exp (x ^ (γ / 2)) / 2 := Nat.floor_le (by positivity)
      dsimp only [R₀]; push_cast; linarith only [h1]
    have hR₀_half_lo : Real.exp (x ^ (γ / 2)) / 2 - 1 ≤ (R₀ : ℝ) / 2 := by
      have h1 : Real.exp (x ^ (γ / 2)) / 2 - 1 ≤ (⌊Real.exp (x ^ (γ / 2)) / 2⌋₊ : ℝ) :=
        sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
      dsimp only [R₀]; push_cast; linarith only [h1]
    have hx_lt_R₀2 : x + 1 < (R₀ : ℝ) / 2 := by linarith only [hR₀_gt_x, hR₀_half_lo]
    have hR₀_ge100 : 100 ≤ R₀ := by
      have : (100 : ℝ) ≤ (R₀ : ℝ) := by linarith only [hx_lt_R₀2, hx100]
      exact_mod_cast this
    -- 4b: Auxiliary congruence c_aux mod D_aux & auxiliary prime p₀
    obtain ⟨D_aux, c_aux, hD_aux_pos, hc_aux_cop, hH_Daux, hr1_Daux, hr2_Daux, hc_H, hc_r1, hc_r2,
        hK_out, hF_align, hP_align, hri_align, hv₀_copDaux, hDaux_log⟩ :=
      build_aux_congruence lp hb hx100 hR₀_even hx_lt_R₀2 hz₀_ge hr1_pr hr2_pr hr_ne hr1_gt hr1_le hr2_gt hr2_le
        (hr1_D₀.coprime_dvd_right pm.hH_dvd) (hr2_D₀.coprime_dvd_right pm.hH_dvd) hv₀_F hv₀_H hforb_small hno_opp
    have hv₀_card16 : (v₀.card : ℝ) ≤ x / 16 := by rw [hv₀_card]; exact hh_le_k.trans hkr_16
    obtain ⟨p₀, hp₀_pr, hp₀_gt_R₀, hp₀_mod, hp₀_avoid, hp₀_log⟩ :=
      hchoose_thm D_aux c_aux R₀ x v₀ hD_aux_pos hc_aux_cop hR₀_ge100 hx100
        (fun f hf => let hm := rd.hmem f (Finset.mem_union_left _ (hv₀_F hf)); ⟨hm.1, hm.2.1, hm.2.2.1, hv₀_copDaux f hf⟩)
        hv₀_card16
    -- 4c: Actual modulus M & its bounds
    have hr1_ge50 : 50 ≤ r₁ := by
      have h : (50 : ℝ) < (r₁ : ℝ) := by linarith only [hr1_gt, hx_lt_R₀2, hx100]
      exact_mod_cast h.le
    have hr2_ge50 : 50 ≤ r₂ := by
      have h : (50 : ℝ) < (r₂ : ℝ) := by linarith only [hr2_gt, hx_lt_R₀2, hx100]
      exact_mod_cast h.le
    have hp₀_ge50 : 50 ≤ p₀ := by omega
    obtain ⟨hM_pos, hH_M, hM_div, hsPart_M, hL_M, hr1_M, hr2_M, hv₀_M, hM_log_p0,
        hp0_nonloc, hF_align_M, hP_align_M, hri_align_M⟩ :=
      aux_modulus_props lp hrd_r1 hr1_pr hr2_pr hr1_ge50 hr2_ge50
        (hr1_D₀.coprime_dvd_right pm.hH_dvd) (hr2_D₀.coprime_dvd_right pm.hH_dvd)
        (fun f hf => (rd.hmem f (Finset.mem_union_left _ (hv₀_F hf))).1) hv₀_H
        hD_aux_pos hH_Daux hr1_Daux hr2_Daux hc_r1 hc_r2 hK_out hF_align hP_align hri_align
        hp₀_pr hp₀_ge50 hp₀_mod hp₀_avoid
    set M_out : ℕ := ∏ ℓ ∈ (p₀ ^ 2 - 1).primeFactors.filter (fun ℓ => ℓ ∉ lp.B.primeFactors), ℓ ^ ((p₀ ^ 2 - 1).factorization ℓ)
    set M : ℕ := lp.H * M_out
    have hlog_r1 : Real.log (r₁ : ℝ) ≤ x ^ (γ / 2) :=
      (Real.log_le_log (Nat.cast_pos.mpr hr1_pr.pos) ((Nat.cast_le.mpr hr1_le).trans hR₀_hi)).trans_eq (Real.log_exp _)
    have hlog_r2 : Real.log (r₂ : ℝ) ≤ x ^ (γ / 2) :=
      (Real.log_le_log (Nat.cast_pos.mpr hr2_pr.pos) ((Nat.cast_le.mpr hr2_le).trans hR₀_hi)).trans_eq (Real.log_exp _)
    have hlog_R0 : Real.log (R₀ : ℝ) ≤ x ^ (γ / 2) :=
      (Real.log_le_log (by positivity) hR₀_hi).trans_eq (Real.log_exp _)
    have hlog_Lstar : Real.log (universalLcm x 40 γ rd.F rd.P_rem : ℝ) ≤ C_Lstar * x ^ γ := by
      have h := rd.hLstar_log; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h.trans_eq (by dsimp only [C_Lstar]; ring)
    have hlog_Daux_bd : Real.log (D_aux : ℝ) ≤ (C_Lstar + 7) * x ^ γ := by
      have hx2_le : x ^ (γ / 2) ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
      linarith only [hDaux_log, hH_xγ, hlog_Lstar, hlog_r1, hlog_r2, hx2_le]
    have hlog_p0_bd : Real.log (p₀ : ℝ) ≤ 16 * (C_Lstar + 8) * x ^ γ := by
      have h1 : Real.log (K_aux * (D_aux : ℝ) * (R₀ : ℝ) * x) =
          Real.log K_aux + Real.log (D_aux : ℝ) + Real.log (R₀ : ℝ) + Real.log x := by
        rw [Real.log_mul (by positivity) hxpos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by linarith only [hK_aux]) (Nat.cast_ne_zero.mpr hD_aux_pos.ne')]
      rw [h1] at hp₀_log
      linarith only [hp₀_log, hKaux_bd, hlog_Daux_bd, hlog_R0]
    have hM_log_CM : Real.log (M : ℝ) ≤ C_M * x ^ γ := by
      have : (1 : ℝ) + 2 * (16 * (C_Lstar + 8)) ≤ C_M := by dsimp only [C_M]; linarith
      have hmul := mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos hxpos γ).le
      linarith only [hM_log_p0, hH_xγ, hlog_p0_bd, hmul]
    have hM_le_Qmax : M ≤ Q_max := by
      have h1 : (M : ℝ) ≤ Real.exp (x ^ (5 * γ / 4)) - 1 := by
        calc (M : ℝ) = Real.exp (Real.log (M : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr hM_pos)).symm
          _ ≤ Real.exp (x ^ (5 * γ / 4) - 1) := Real.exp_le_exp.mpr (hM_log_CM.trans hCM_Qmax)
          _ ≤ Real.exp (x ^ (5 * γ / 4)) - 1 := by
              rw [Real.exp_sub]
              have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              have hexp_ge2 : (2 : ℝ) ≤ Real.exp (x ^ (5 * γ / 4)) := by
                have h1' : (1 : ℝ) ≤ x ^ (5 * γ / 4) := Real.one_le_rpow hx_ge1 (by positivity)
                exact he2.trans (Real.exp_le_exp.mpr h1')
              have hdiv : Real.exp (x ^ (5 * γ / 4)) / Real.exp 1 ≤ Real.exp (x ^ (5 * γ / 4)) / 2 :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) he2
              linarith only [hdiv, hexp_ge2]
      exact Nat.le_floor (by linarith only [h1])
    -- 4d: Prune ratio group (Lemma 5.2), transfer coset (Section 8.1), and assemble (Prop 7.1)!
    have hL_cop_Q : ∀ p ∈ rd.P_rem, Nat.Coprime rd.L (bigPart x 40 γ p) := fun p hp => by
      have hm := rd.hmem p (Finset.mem_union_right _ hp)
      refine Nat.coprime_of_dvd fun q hq hqL hqQ => ?_
      rw [rd.hL_eq, hrd_r1, mul_one, ← hm.2.2.2.2.2.2.1] at hqL
      obtain ⟨ℓ, hℓ, hqℓ⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqL
      have hℓ_f := Finset.mem_filter.mp hℓ
      have hEq : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hℓ_f.1)).mp
        (hq.dvd_of_dvd_pow hqℓ)
      have hq_le : (q : ℝ) ≤ x ^ (40 * γ) := hEq ▸ hℓ_f.2.2
      have hq_gt : x ^ (40 * γ) < (q : ℝ) :=
        (hm.2.2.2.2.2.2.2.2.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqQ, (bigPart_pos x 40 γ p).ne'⟩)).1
      linarith only [hq_le, hq_gt]
    obtain ⟨pp, hpp_K₀⟩ := hprune_thm x hx5 rd.L M rd.t rd.hL_pos rd.hL_le hL_M hM_pos hM_log_CM
      hhtL rd.ht_ord4 rd.P_rem
      (fun p hp => let hm := rd.hmem p (Finset.mem_union_right _ hp)
        ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1, hL_cop_Q p hp,
         hm.2.2.2.2.2.2.2.2.2.1, fun q hq => (hm.2.2.2.2.2.2.2.2.2.2.2 q hq).1⟩)
      hrd_Prem_card
    obtain ⟨p_circ, hp_circ⟩ := pp.hS_ne
    haveI : NeZero M := ⟨hM_pos.ne'⟩
    have hcoset := coset_of_preModulus lp.B_pos lp.H_pos hM_pos hM_le_Qmax hL_M hhtL hloc_H hsPart_M
      (lp.S_eq_B ▸ lp.d_sub_S) hd_pos (lp.U_coprime b hb) (lp.c₀_coprime b hb) pm pp rfl
      p_circ hp_circ hr1_D₀ hr2_D₀ hr1_M hr2_M hv₀_D₀ hv₀_M hr12_J
    have hS_card_lo : x ^ (1 - γ / 100) / (2 * (rd.L : ℝ)) ≤ (pp.S.card : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - x ^ (-(γ / 20)) := by
        rw [Real.rpow_neg hxpos.le]; have := inv_anti₀ (by norm_num) hxγ20; linarith only [this]
      calc x ^ (1 - γ / 100) / (2 * (rd.L : ℝ))
          = (1 / 2 : ℝ) * (x ^ (1 - γ / 100) / (rd.L : ℝ)) := by ring
        _ ≤ (1 - x ^ (-(γ / 20))) * (rd.P_rem.card : ℝ) :=
            mul_le_mul h1 hrd_Prem_card (by positivity) (by linarith only [h1])
        _ ≤ (pp.S.card : ℝ) := pp.hS_card
    set n_0 : ℕ := lp.d * p₀ * r₁ * r₂
    have hn0_pos : 0 < n_0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd_pos hp₀_pr.pos) hr1_pr.pos) hr2_pr.pos
    have hn0_cop_Q : ∀ p ∈ pp.S, Nat.Coprime n_0 (bigPart x 40 γ p) := fun p hp => by
      have hm := rd.hmem p (Finset.mem_union_right _ (pp.hS_sub hp))
      have hQ_pos := bigPart_pos x 40 γ p
      have hcop_gt : ∀ {r : ℕ}, r.Prime → x < (r : ℝ) → Nat.Coprime r (bigPart x 40 γ p) := fun {r} hr hrx =>
        hr.coprime_iff_not_dvd.mpr fun hd => by
          have hqb := hm.2.2.2.2.2.2.2.2.2.2.2 r (Nat.mem_primeFactors.mpr ⟨hr, hd, hQ_pos.ne'⟩)
          have hx1γ : x ^ (1 - γ) ≤ x := by
            conv_rhs => rw [← Real.rpow_one x]
            exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
          linarith only [hrx, hqb.2, hx1γ]
      have hcop_d : Nat.Coprime lp.d (bigPart x 40 γ p) := Nat.coprime_of_dvd fun q hq hqd hqQ => by
        have h1 := hd_primes_le q (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd_pos.ne'⟩)
        have h2 := (hm.2.2.2.2.2.2.2.2.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqQ, hQ_pos.ne'⟩)).1
        linarith only [h1, h2]
      have hp₀_gt_x : x < (p₀ : ℝ) := by
        have : (r₁ : ℝ) < (p₀ : ℝ) := by exact_mod_cast (lt_of_le_of_lt hr1_le hp₀_gt_R₀)
        linarith only [this, hr1_gt, hx_lt_R₀2]
      exact ((hcop_d.mul_left (hcop_gt hp₀_pr hp₀_gt_x)).mul_left (hcop_gt hr1_pr (by linarith only [hr1_gt, hx_lt_R₀2]))).mul_left
        (hcop_gt hr2_pr (by linarith only [hr2_gt, hx_lt_R₀2]))
    set Y_M := targetUnit lp.H_pos hM_pos hloc_H hsPart_M (lp.S_eq_B ▸ lp.d_sub_S) hd_pos
      (lp.U_coprime b hb) (lp.c₀_coprime b hb)
    set r₁₂_M : (ZMod M)ˣ := ZMod.unitOfCoprime (r₁ * r₂) (hr1_M.mul_left hr2_M)
    obtain ⟨v_set, u_set, hv_sub_F, hu_sub_S, hdisj_vu, hv_card, hu_card, hv_diff_le, hv_diff_sub,
        _, hvu_modM, hu_Q_dvd⟩ :=
      hassem_thm x hx6 rd.L M rd.t rd.hL_pos rd.hL_le hL_M hM_pos hM_log_CM hhtL rd.F rd.P_rem rd.hdisj
        (fun p hp => let hm := rd.hmem p (Finset.mem_union_left _ hp); ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1⟩)
        pp hpp_K₀
        (fun p hp => let hm := rd.hmem p (Finset.mem_union_right _ (pp.hS_sub hp))
          ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1,
           hL_cop_Q p (pp.hS_sub hp),
           hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2⟩)
        hS_card_lo B_pool hB_pool_sub_F hF_diff_card v₀ hv₀_sub_B hv₀_M (hv₀_card ▸ hh_ge_x22)
        p_circ hp_circ s hs_lo hs_hi n_0 hn0_pos hn0_cop_Q (Y_M * r₁₂_M⁻¹) hcoset
    -- 4e: Verify n ∈ InW ν, exact length k, size bound, and prime-class decomposition!
    have hp₀_H : p₀ ≡ lp.c₀ b [MOD lp.H] := (hp₀_mod.of_dvd hH_Daux).trans hc_H
    have hv_pr : ∀ p ∈ v_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B] := fun p hp =>
      let hm := rd.hmem p (Finset.mem_union_left _ (hv_sub_F hp))
      ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hwp_B p (hrd_sub (Finset.mem_union_left _ (hv_sub_F hp)))⟩
    have hu_pr : ∀ p ∈ u_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B] := fun p hp =>
      let hm := rd.hmem p (Finset.mem_union_right _ (pp.hS_sub (hu_sub_S hp)))
      ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hwp_B p (hrd_sub (Finset.mem_union_right _ (pp.hS_sub (hu_sub_S hp))))⟩
    have hu_Q_sqf : ∀ p ∈ u_set, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ bigPart x 40 γ p → 2 < ℓ ∧ ¬ ℓ ^ 2 ∣ p + 1 := fun p hp ℓ hℓ hℓQ => by
      have hpP := pp.hS_sub (hu_sub_S hp)
      have hm := rd.hmem p (Finset.mem_union_right _ hpP)
      have hℓ_gt := (hm.2.2.2.2.2.2.2.2.2.2.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓQ, (bigPart_pos x 40 γ p).ne'⟩)).1
      have h2_lt : (2 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt (hxγ20.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))) hℓ_gt
      have hγ_lt : x ^ γ < (ℓ : ℝ) := lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])) hℓ_gt
      exact ⟨by exact_mod_cast h2_lt, (wp.hmem p (hrd_sub (Finset.mem_union_right _ hpP))).2.2.2.2.2.1 ℓ hℓ hγ_lt⟩
    obtain ⟨hinW, hn_card, hd_n, hnd_U, hcop_dn, hp0_pf, hr1_pf, hr2_pf, hp0_ne1, hp0_ne2, hr_ne',
        hpf_cls, hinter_sub, hdiff_eq⟩ :=
      verify_williams_output hν lp hb hx100 hM_pos hH_M hM_div hsPart_M
        (fun q hq => (hd_primes_le q hq).trans (by linarith only [h40_qtr, hx100]))
        hp₀_pr hr1_pr hr2_pr hr_ne (by linarith only [hr1_gt, hx_lt_R₀2]) (by linarith only [hr2_gt, hx_lt_R₀2])
        (lt_of_le_of_lt hr1_le hp₀_gt_R₀) (lt_of_le_of_lt hr2_le hp₀_gt_R₀)
        hp₀_H hr1_B hr2_B hr1_M hr2_M hv_pr hu_pr hdisj_vu
        (fun p hp => let hm := rd.hmem p (Finset.mem_union_left _ (hB_pool_sub_F hp)); ⟨by linarith only [hm.2.1], hm.2.2.1⟩)
        (rd.hdisj.mono hB_pool_sub_F (hu_sub_S.trans pp.hS_sub))
        (Finset.disjoint_left.mpr fun p hp hpB => (Finset.mem_sdiff.mp (hv_diff_sub hp)).2 hpB)
        hv₀_sub_B (by rw [hv_card, hu_card, hv₀_card]; dsimp only [h, w]; omega)
        hp0_nonloc (fun p hp => hF_align_M p (hv_sub_F hp)) (fun p hp => hP_align_M p (pp.hS_sub (hu_sub_S hp)))
        hu_Q_sqf hri_align_M hvu_modM
        (fun p hp => by simpa only [n_0] using hu_Q_dvd p hp)
    set n : ℕ := lp.d * p₀ * r₁ * r₂ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q)
    -- Size bound: n ≤ k^(10^99 * k)
    have hn_le_k : n ≤ k ^ (10 ^ 99 * k) := by
      have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos hn0_pos (Finset.prod_pos fun q hq => (hv_pr q hq).1.pos))
        (Finset.prod_pos fun q hq => (hu_pr q hq).1.pos)
      have hlog_n : Real.log (n : ℝ) ≤ Real.log ((k ^ (10 ^ 99 * k) : ℕ) : ℝ) := by
        have hprod_v : ((∏ q ∈ v_set, q : ℕ) : ℝ) ≤ x ^ v_set.card := by
          rw [Nat.cast_prod]
          calc ∏ q ∈ v_set, (q : ℝ)
              ≤ ∏ _q ∈ v_set, x :=
                Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq => (hv_pr q hq).2.2.1
            _ = x ^ v_set.card := Finset.prod_const x
        have hprod_u : ((∏ q ∈ u_set, q : ℕ) : ℝ) ≤ x ^ u_set.card := by
          rw [Nat.cast_prod]
          calc ∏ q ∈ u_set, (q : ℝ)
              ≤ ∏ _q ∈ u_set, x :=
                Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq => (hu_pr q hq).2.2.1
            _ = x ^ u_set.card := Finset.prod_const x
        have hlog_vu : Real.log ((∏ q ∈ v_set, q : ℕ) : ℝ) + Real.log ((∏ q ∈ u_set, q : ℕ) : ℝ) ≤ (k : ℝ) * Real.log x := by
          have hv1 : Real.log ((∏ q ∈ v_set, q : ℕ) : ℝ) ≤ (v_set.card : ℝ) * Real.log x :=
            (Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (hv_pr q hq).1.pos)) hprod_v).trans_eq (Real.log_pow x _)
          have hu1 : Real.log ((∏ q ∈ u_set, q : ℕ) : ℝ) ≤ (u_set.card : ℝ) * Real.log x :=
            (Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (hu_pr q hq).1.pos)) hprod_u).trans_eq (Real.log_pow x _)
          have hvu_k : (v_set.card : ℝ) + (u_set.card : ℝ) ≤ (k : ℝ) := by
            have : v_set.card + u_set.card ≤ k := by rw [hv_card, hu_card, hv₀_card]; dsimp only [h, w]; omega
            exact_mod_cast this
          nlinarith only [hv1, hu1, hvu_k, hlogx_pos]
        have hlog_d : Real.log (lp.d : ℝ) ≤ R₁ * Real.log (Real.log x) :=
          (Real.log_le_log (Nat.cast_pos.mpr hd_pos) (hd_le_B.trans hB_x)).trans_eq (Real.log_rpow hlogx_pos R₁)
        have hsplit : Real.log (n : ℝ) = Real.log (lp.d : ℝ) + Real.log (p₀ : ℝ) + Real.log (r₁ : ℝ) +
            Real.log (r₂ : ℝ) + Real.log ((∏ q ∈ v_set, q : ℕ) : ℝ) + Real.log ((∏ q ∈ u_set, q : ℕ) : ℝ) := by
          have h1 : (n : ℝ) = (lp.d : ℝ) * (p₀ : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) *
              ((∏ q ∈ v_set, q : ℕ) : ℝ) * ((∏ q ∈ u_set, q : ℕ) : ℝ) := by dsimp only [n]; push_cast; rfl
          have hvp : (0 : ℝ) < ((∏ q ∈ v_set, q : ℕ) : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (hv_pr q hq).1.pos)
          have hup : (0 : ℝ) < ((∏ q ∈ u_set, q : ℕ) : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (hu_pr q hq).1.pos)
          have hd_ne : (lp.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hp0_ne : (p₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀_pr.ne_zero
          have hr1_ne : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1_pr.ne_zero
          have hr2_ne : (r₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr2_pr.ne_zero
          rw [h1,
            Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_ne hp0_ne) hr1_ne) hr2_ne) hvp.ne') hup.ne',
            Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_ne hp0_ne) hr1_ne) hr2_ne) hvp.ne',
            Real.log_mul (mul_ne_zero (mul_ne_zero hd_ne hp0_ne) hr1_ne) hr2_ne,
            Real.log_mul (mul_ne_zero hd_ne hp0_ne) hr1_ne,
            Real.log_mul hd_ne hp0_ne]
        rw [hsplit, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith only [hlog_d, hlog_p0_bd, hlog_r1, hlog_r2, hlog_vu, hsize_bd]
      have hR : (n : ℝ) ≤ ((k ^ (10 ^ 99 * k) : ℕ) : ℝ) :=
        (Real.log_le_log_iff (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr (pow_pos (by omega : 0 < k) _))).mp hlog_n
      exact_mod_cast hR
    refine ⟨n, hinW, hn_card, hn_le_k, hd_n, hnd_U, hcop_dn,
      ⟨p₀, r₁, r₂, hp0_pf, hr1_pf, hr2_pf, hp0_ne1, hp0_ne2, hr_ne', hp₀_H, hr1_B, hr2_B,
        fun p hp => ⟨(Nat.cast_lt (α := ℝ)).mp (by linarith only [(hpf_cls p hp).1, hkr_16, hxpos]), (hpf_cls p hp).2⟩⟩,
      hinter_sub, ?_⟩
    rw [hdiff_eq]
    exact Nat.le_floor hv_diff_le
  -- Step 5: Define out : Finset ℕ → ℕ and count distinct outputs via prop_local_main_count!
  let out : Finset ℕ → ℕ := fun v₀ => if hv : v₀ ∈ B_pool.powersetCard h then (hbuild_one v₀ hv).choose else 0
  set N_out : Finset ℕ := (B_pool.powersetCard h).image out
  have hN_card : k ^ (3 * k) ≤ N_out.card :=
    prop_local_main_count hxpos hγ0 hC_rep hk_pos hlogk_pos hx_kr hB_pool_card rfl hh_pos hh_le_B0
      hh_ge99 hh_le_k hB0_half hlog2_γ hcnt_err hB0_le_99
      (fun v₀ hv => by dsimp only [out]; rw [dif_pos hv]; exact (hbuild_one v₀ hv).choose_spec.2.2.2.2.2.2.2.1)
      (fun v₀ hv => by dsimp only [out]; rw [dif_pos hv]; exact (hbuild_one v₀ hv).choose_spec.2.2.2.2.2.2.2.2)
  refine ⟨b, hb, N_out, hN_card, fun n hn => ?_⟩
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hn
  dsimp only [out]; rw [dif_pos hv₀]
  have hs := (hbuild_one v₀ hv₀).choose_spec
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩

end

end Williams.ExactLength
