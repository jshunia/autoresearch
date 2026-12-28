/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsExactLength
import WilliamsFrobeniusClass
import WilliamsCommon
import WilliamsLifts
import WilliamsReciprocal
import WilliamsCubics
import WilliamsResults
import WilliamsFrobenius
import WilliamsAlgebra

/-!
# End-to-End Main Theorems of *Infinitely many Williams numbers*

This module wires the analytic assembly machinery of Sections 3–9 (`WilliamsExactLength.prop_local_main`,
`WilliamsFrobeniusClass.thm_frob_i`, `WilliamsFrobeniusClass.thm_frob_ii`) into all algebraic and
primality-test deductions of Sections 1–2 and 10–11, exporting every main theorem of Joseph M.
Shunia's December 28, 2026 manuscript conditional solely on the explicit pure-`Prop` analytic bundle
`Williams.Analytic.AnalyticInputs` (zero custom `axiom`s, zero `sorry`s, zero `native_decide`):

* **Part 1 — Fixed-length, progressions, and `v_2(φ(n))` theorems (Sections 1–2)**:
  - `thm_common_of_analytic` (**Theorem 2.3**),
  - `thm_1_1_of_analytic` (**Theorem 1.1**),
  - `cor_1_2_of_analytic` (**Corollary 1.2**, Williams's Lucas property for `Δ = -4`),
  - `cor_1_3_of_analytic` (**Corollary 1.3**, Howe order-two Carmichael numbers),
  - `thm_nonunits_of_analytic` (**Theorem 2.5**, arbitrary residue classes `a mod m`),
  - `thm_classification_of_analytic` (**Theorem 1.6**, even-length classification),
  - `cor_minimum_v2_of_analytic_even` & `cor_minimum_v2_of_analytic_odd` (**Corollary 2.6**).

* **Part 2 — Primality tests, Agrawal, Perrin, Popovych, and Cubics (Sections 10–11.4)**:
  - `thm_simultaneous_of_analytic` & `prove2me_goals_of_analytic` (**Theorem 1.4**,
    **Corollary 10.2**, **Perrin Q-signature (11.7)**, Fibonacci--Miller--Rabin,
    Underwood/Khashin quadratic Frobenius, and `Prove2Me.Goal1` & `Prove2Me.Goal2`),
  - `thm_growing_of_analytic` & `thm_growing_sequence_of_analytic` (**Theorem 1.5**,
    growing prime `r > (log₂ n)^K` with `T_r^(c_K)` count and limiting `AssemblySequence`),
  - `cor_missing_fixed_of_analytic` & `cor_missing_subset_of_analytic` (**Corollary 11.2**,
    least missing divisor `r(n)` and Popovych/Shunia binomial congruences),
  - `prop_cubics_of_analytic` (**Proposition 11.4**, simultaneous type-Q cubic Frobenius tests).

* **Part 3 — Simultaneous strong tests via Frobenius conjugacy classes (Corollary 11.5)**:
  - `cor_strong_frobenius_of_analytic` (**Corollary 11.5**, bridging `IsArithFrobAt` on splitting
    fields over `ℚ` to `2`-adic root-order valuations and simultaneous strong probable prime /
    strong Lucas pseudoprimes).
-/

namespace Williams.MainTheorems

open Finset BigOperators Filter Topology Polynomial
open AstraShunia Williams.Algebra Williams.Progressions Williams.Reciprocal Williams.Cubics
open Williams.Analytic Williams.Windows Williams.ExactLength Williams.FrobeniusClass
open Classical

noncomputable section

/-! ### Part 1: Fixed-length, progression, and `v_2(φ(n))` theorems (Sections 1–2) -/

/-- Elementary threshold helper: for `0 < κ < 1/4`, every sufficiently large `k` turns
`(m : ℝ) ≤ (Real.log k)^κ` into the three `prop_local_main` bounds for `common_local_lift_bounds`. -/
private lemma common_lift_thresholds_for_prop_local_main
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1 / 4) :
    ∃ k₁ : ℕ, 100 ≤ k₁ ∧
      ∀ k : ℕ, k₁ ≤ k →
        ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (Real.log (k : ℝ)) ^ κ →
          720 * (m : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) ∧
          720 * (m : ℝ) * (Real.log (m : ℝ) + 1) ≤ (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) ∧
          Real.log (720 * (m : ℝ) ^ 2) ≤ (k : ℝ) ^ (1 / 24 : ℝ) := by
  set η : ℝ := (1 / 3 - κ) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hκ]
  set M_log : ℝ := max (max (720 ^ (1 / η)) ((2 / η) ^ (2 / η) + 100))
    (max (720 ^ (2 / 3 : ℝ) + 10) 100)
  set K_lo : ℝ := max (Real.exp M_log) (48 ^ (48 : ℝ) + 100)
  let k₁ : ℕ := ⌈K_lo⌉₊ + 100
  refine ⟨k₁, by omega, fun k hk m hm hm_bd => ?_⟩
  have hk100 : 100 ≤ k := by omega
  have hk_ge_Klo : K_lo ≤ (k : ℝ) := (Nat.le_ceil K_lo).trans (by exact_mod_cast (show ⌈K_lo⌉₊ ≤ k by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk_ge_Mlog : M_log ≤ Real.log (k : ℝ) := by
    have h1 : Real.exp M_log ≤ (k : ℝ) := (le_max_left _ _).trans hk_ge_Klo
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogk_ge100 : 100 ≤ Real.log (k : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogk_ge_Mlog
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge100]
  have h1 : 720 * (m : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) := by
    have h720 : (720 : ℝ) ≤ (Real.log (k : ℝ)) ^ (3 / 2 : ℝ) := by
      have ha : (720 : ℝ) ^ (2 / 3 : ℝ) ≤ Real.log (k : ℝ) :=
        ((by linarith : (720 : ℝ) ^ (2 / 3 : ℝ) ≤ 720 ^ (2 / 3 : ℝ) + 10).trans
          ((le_max_left _ _).trans (le_max_right _ _))).trans hlogk_ge_Mlog
      calc (720 : ℝ) = ((720 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (Real.log (k : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) ha (by norm_num)
    have hm2 : (m : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) := by
      calc (m : ℝ) ^ 2 ≤ ((Real.log (k : ℝ)) ^ κ) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_bd 2
        _ = (Real.log (k : ℝ)) ^ (2 * κ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogk_pos.le, Nat.cast_ofNat, mul_comm]
        _ ≤ (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogk_ge100]) (by linarith only [hκ])
    calc 720 * (m : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ (3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul h720 hm2 (by positivity) (by positivity)
      _ = (Real.log (k : ℝ)) ^ (2 : ℝ) := by rw [← Real.rpow_add hlogk_pos]; norm_num
  have h2 : 720 * (m : ℝ) * (Real.log (m : ℝ) + 1) ≤ (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) := by
    have h720 : (720 : ℝ) ≤ (Real.log (k : ℝ)) ^ η := by
      have ha : (720 : ℝ) ^ (1 / η) ≤ Real.log (k : ℝ) :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hlogk_ge_Mlog
      calc (720 : ℝ) = ((720 : ℝ) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
        _ ≤ (Real.log (k : ℝ)) ^ η := Real.rpow_le_rpow (by positivity) ha hη_pos.le
    have hlogm1 : Real.log (m : ℝ) + 1 ≤ (Real.log (k : ℝ)) ^ η := by
      have ha : Real.log (m : ℝ) ≤ Real.log ((Real.log (k : ℝ)) ^ κ) :=
        Real.log_le_log (Nat.cast_pos.mpr hm) hm_bd
      rw [Real.log_rpow hlogk_pos] at ha
      have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogk_pos (η / 2))
      rw [Real.log_rpow hlogk_pos] at hb
      have hc : Real.log (Real.log (k : ℝ)) ≤ (2 / η) * (Real.log (k : ℝ)) ^ (η / 2) := by
        have hpos : 0 < η / 2 := by linarith only [hη_pos]
        have hmul := (le_div_iff₀' hpos).mpr
          (by linarith only [hb] : (η / 2) * Real.log (Real.log (k : ℝ)) ≤ (Real.log (k : ℝ)) ^ (η / 2))
        calc Real.log (Real.log (k : ℝ)) ≤ (Real.log (k : ℝ)) ^ (η / 2) / (η / 2) := hmul
          _ = (2 / η) * (Real.log (k : ℝ)) ^ (η / 2) := by field_simp [hη_pos.ne']
      have hd : 2 / η ≤ (Real.log (k : ℝ)) ^ (η / 2) := by
        have hle : (2 / η) ^ (2 / η) ≤ Real.log (k : ℝ) :=
          ((by linarith : (2 / η) ^ (2 / η) ≤ (2 / η) ^ (2 / η) + 100).trans
            ((le_max_right _ _).trans (le_max_left _ _))).trans hlogk_ge_Mlog
        calc 2 / η = ((2 / η) ^ (2 / η)) ^ (η / 2) := by
              rw [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη_pos.ne'],
                Real.rpow_one]
          _ ≤ (Real.log (k : ℝ)) ^ (η / 2) := Real.rpow_le_rpow (by positivity) hle (by linarith only [hη_pos])
      have hll : Real.log (Real.log (k : ℝ)) ≤ (Real.log (k : ℝ)) ^ η := by
        calc Real.log (Real.log (k : ℝ)) ≤ (2 / η) * (Real.log (k : ℝ)) ^ (η / 2) := hc
          _ ≤ (Real.log (k : ℝ)) ^ (η / 2) * (Real.log (k : ℝ)) ^ (η / 2) :=
              mul_le_mul_of_nonneg_right hd (by positivity)
          _ = (Real.log (k : ℝ)) ^ η := by rw [← Real.rpow_add hlogk_pos]; congr 1; ring
      have hll_nn : 0 ≤ Real.log (Real.log (k : ℝ)) := Real.log_nonneg (by linarith only [hlogk_ge100])
      have hκ_le : κ * Real.log (Real.log (k : ℝ)) ≤ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ η := by
        nlinarith only [hκ, hll, hll_nn]
      linarith only [ha, hκ_le, h720]
    have hm1_nn : 0 ≤ Real.log (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Real.log_nonneg this]
    calc 720 * (m : ℝ) * (Real.log (m : ℝ) + 1)
        ≤ (Real.log (k : ℝ)) ^ η * (Real.log (k : ℝ)) ^ κ * (Real.log (k : ℝ)) ^ η :=
          mul_le_mul (mul_le_mul h720 hm_bd (Nat.cast_nonneg _) (by positivity)) hlogm1 hm1_nn (by positivity)
      _ = (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hlogk_pos, ← Real.rpow_add hlogk_pos]; congr 1; dsimp only [η]; ring
  have h3 : Real.log (720 * (m : ℝ) ^ 2) ≤ (k : ℝ) ^ (1 / 24 : ℝ) := by
    have h1' : Real.log (720 * (m : ℝ) ^ 2) ≤ 2 * Real.log (Real.log (k : ℝ)) := by
      have ha := Real.log_le_log (by positivity) h1
      rwa [Real.log_rpow hlogk_pos] at ha
    have h3' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 48 : ℝ))
    rw [Real.log_rpow hk_pos] at h3'
    have hll_half : 2 * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogk_pos)
      rw [Real.log_sqrt hlogk_pos.le] at hs
      have hsq : 4 * Real.sqrt (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
        have h16 : (16 : ℝ) * Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlogk_ge100]
        have h2s : (4 * Real.sqrt (Real.log (k : ℝ))) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlogk_pos.le]; linarith only [h16]
        nlinarith [Real.sqrt_nonneg (Real.log (k : ℝ))]
      linarith only [hs, hsq]
    have h48' : (48 : ℝ) ≤ (k : ℝ) ^ (1 / 48 : ℝ) := by
      have h48 : (48 : ℝ) ^ (48 : ℝ) ≤ (k : ℝ) :=
        ((by linarith : (48 : ℝ) ^ (48 : ℝ) ≤ 48 ^ (48 : ℝ) + 100).trans (le_max_right _ _)).trans hk_ge_Klo
      calc (48 : ℝ) = ((48 : ℝ) ^ (48 : ℝ)) ^ (1 / 48 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (k : ℝ) ^ (1 / 48 : ℝ) := Real.rpow_le_rpow (by positivity) h48 (by norm_num)
    have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 24 : ℝ) := by
      calc Real.log (k : ℝ) ≤ 48 * (k : ℝ) ^ (1 / 48 : ℝ) := by linarith only [h3']
        _ ≤ (k : ℝ) ^ (1 / 48 : ℝ) * (k : ℝ) ^ (1 / 48 : ℝ) := mul_le_mul_of_nonneg_right h48' (by positivity)
        _ = (k : ℝ) ^ (1 / 24 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    linarith only [h1', hll_half, hlogk_le]
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2.3 (`thm_common_of_analytic`)**:
For any `0 < κ < 1/4`, there exists `k₀` such that for every `ν ∈ {1, 2}`, every `k ≥ k₀`,
and every reduced residue class `a mod m` with `m ≤ (log k)^κ` (and `ν = 2 ∧ gcd(a + 1, m) ∣ 2`
when `k` is even), there are at least `k^(3 k)` integers `n ≤ k^(10^99 * k)` in `InW ν` with
exactly `k` distinct prime factors, all exceeding `k` and satisfying `p ≡ a [MOD m]`. -/
theorem thm_common_of_analytic
    (hA : AnalyticInputs) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1 / 4) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧
      ∀ {ν k m a : ℕ}, (ν = 1 ∨ ν = 2) → k₀ ≤ k → 0 < m → Nat.Coprime a m →
        (m : ℝ) ≤ (Real.log (k : ℝ)) ^ κ →
        (Even k → ν = 2 ∧ Nat.gcd (a + 1) m ∣ 2) →
        (k : ℝ) ^ (3 * k) ≤
          (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
            InW ν n ∧ n.primeFactors.card = k ∧
            ∀ p ∈ n.primeFactors, k < p ∧ p ≡ a [MOD m])).card : ℝ) := by
  obtain ⟨k_pm, hk_pm100, hpm⟩ := prop_local_main hA (R₁ := 2) (κ' := 1 / 3)
    le_rfl (by norm_num) (by norm_num)
  obtain ⟨k_th, hk_th100, hth⟩ := common_lift_thresholds_for_prop_local_main hκ0 hκ
  refine ⟨max k_pm k_th, hk_pm100.trans (le_max_left _ _),
    fun {ν k m a} hν hk hm hcop hm_bd hpar => ?_⟩
  have hk_pm : k_pm ≤ k := (le_max_left _ _).trans hk
  have hk_th : k_th ≤ k := (le_max_right _ _).trans hk
  have hk3 : 3 ≤ k := by omega
  obtain ⟨lp, hd1, hBH, hmB, hb_mod, hU_mod, hB_le, hratio_le⟩ :=
    common_local_lift_bounds hm hcop hν hk3 hpar
  obtain ⟨h1, h2, h3⟩ := hth k hk_th m hm hm_bd
  have hB_k : (lp.B : ℝ) ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) := hB_le.trans h1
  have hratio_k : (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) := hratio_le.trans h2
  have hH_k : Real.log (lp.H : ℝ) ≤ (k : ℝ) ^ (1 / 24 : ℝ) := by
    rw [← hBH]
    exact (Real.log_le_log (Nat.cast_pos.mpr lp.B_pos) hB_le).trans h3
  obtain ⟨b, hb, N_out, hcnt, hmem⟩ := hpm hν lp hk_pm hB_k hratio_k hH_k
  refine (show (k : ℝ) ^ (3 * k) ≤ (N_out.card : ℝ) by exact_mod_cast hcnt).trans
    (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hinW, hcard, hle, _, _, _, p₀, r₁, r₂, _, _, _, _, _, _, hp₀_c, hr₁_a, hr₂_a, hall⟩ := hmem n hn
  rw [hd1, Nat.div_one] at hall
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinW, hcard, fun p hp => ?_⟩
  have ⟨hkp, hother⟩ := hall p hp
  refine ⟨hkp, ?_⟩
  have hbm : b ≡ a [MOD m] := hb_mod b hb
  by_cases h1p : p = p₀
  · subst h1p
    exact ((hp₀_c.of_dvd (hBH ▸ hmB)).trans ((hU_mod b hb).2.1.of_dvd (hBH ▸ hmB))).trans hbm
  · by_cases h2p : p = r₁
    · subst h2p
      exact ((hr₁_a.of_dvd hmB).trans ((hU_mod b hb).2.2.1.of_dvd hmB)).trans hbm
    · by_cases h3p : p = r₂
      · subst h3p
        exact ((hr₂_a.of_dvd hmB).trans ((hU_mod b hb).2.2.2.of_dvd hmB)).trans hbm
      · exact ((hother h1p h2p h3p).of_dvd hmB).trans hbm

/-- **Theorem 1.1 (`thm_1_1_of_analytic`)**:
For every reduced progression `a mod m` (`m > 0, gcd(a, m) = 1`), for all sufficiently large `T`,
there are at least `T^(10⁻⁹⁹)` full Williams numbers `n ≤ T` satisfying `n ≡ p ≡ a [MOD m]`
for every prime `p ∣ n`. -/
theorem thm_1_1_of_analytic (hA : AnalyticInputs) {m a : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ ((10 ^ 99 : ℝ)⁻¹) ≤
        (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧ n ≡ a [MOD m] ∧
          ∀ p ∈ n.primeFactors, p ≡ a [MOD m])).card : ℝ) := by
  obtain ⟨k₀, _, hthm⟩ := thm_common_of_analytic hA (κ := 1 / 8) (by norm_num) (by norm_num)
  let k_m : ℕ := max k₀ (⌈Real.exp ((m : ℝ) ^ (8 : ℝ))⌉₊ + 10)
  have hcount : ∃ k₁ : ℕ, ∀ k ≥ k₁, Odd k →
      ((k : ℝ) ^ (3 * k)) ≤
        (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
          IsFullWilliams n ∧ n.primeFactors.card = k ∧
          ∀ p ∈ n.primeFactors, p ≡ a [MOD m])).card : ℝ) := by
    refine ⟨k_m, fun k hk hk_odd => ?_⟩
    have hm_bd : (m : ℝ) ≤ (Real.log (k : ℝ)) ^ (1 / 8 : ℝ) := by
      have h1 : Real.exp ((m : ℝ) ^ (8 : ℝ)) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp ((m : ℝ) ^ (8 : ℝ))⌉₊ ≤ k by omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      calc (m : ℝ) = ((m : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
        _ ≤ (Real.log (k : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have hstep := hthm (ν := 1) (k := k) (m := m) (a := a) (Or.inl rfl) ((le_max_left _ _).trans hk)
      hm hcop hm_bd (fun he => absurd he (Nat.not_even_iff_odd.mpr hk_odd))
    refine hstep.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
    obtain ⟨hr, hin, hc, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr, hin, hc, fun p hpm => (hp p hpm).2⟩
  have hC : ((10 ^ 99 : ℕ) : ℝ) = (10 ^ 99 : ℝ) := by norm_num
  simpa only [hC] using
    theorem_1_1_of_common_count (C := 10 ^ 99) (by norm_num) hm hcop hcount

/-- **Corollary 1.2 (`cor_1_2_of_analytic`)**:
For all sufficiently large `T`, there are at least `T^(10⁻⁹⁹)` full Williams numbers `n ≤ T`
answering Williams's question for the fixed discriminant `Δ = -4`. -/
theorem cor_1_2_of_analytic (hA : AnalyticInputs) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ ((10 ^ 99 : ℝ)⁻¹) ≤
        (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧ Odd n.primeFactors.card ∧
          (∀ a : ℤ, (n : ℤ) ∣ a ^ n - a) ∧
          (∀ p ∈ n.primeFactors, jacobiSym (-4) p = -1) ∧
          jacobiSym (-4) n = -1 ∧
          ∀ P Q : ℤ, IsCoprime P Q → P ^ 2 - 4 * Q = -4 → Int.gcd (n : ℤ) (Q * (-4)) = 1 →
            (n : ℤ) ∣ lucasU P Q (n + 1))).card : ℝ) := by
  obtain ⟨T₀, hT⟩ := thm_1_1_of_analytic hA (m := 24) (a := 11) (by decide) (by decide)
  refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
  obtain ⟨hr, hfull, _, hpf⟩ := Finset.mem_filter.mp hn
  have h24 : ∀ p ∈ n.primeFactors, p % 24 = 11 := fun p hp => by simpa [Nat.ModEq] using hpf p hp
  exact Finset.mem_filter.mpr ⟨hr, hfull, corollary_1_2 hfull h24⟩

/-- **Corollary 1.3 (`cor_1_3_of_analytic`)**:
Every reduced progression `a mod m` contains at least `T^(10⁻⁹⁹)` full Williams numbers `n ≤ T`
that are Carmichael numbers of order two in the sense of Howe (2000), with all prime factors
`p ≡ a [MOD m]`. -/
theorem cor_1_3_of_analytic (hA : AnalyticInputs) {m a : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ ((10 ^ 99 : ℝ)⁻¹) ≤
        (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧ IsCarmichaelOfOrder 2 n ∧ n ≡ a [MOD m] ∧
          ∀ p ∈ n.primeFactors, p ≡ a [MOD m])).card : ℝ) := by
  obtain ⟨T₀, hT⟩ := thm_1_1_of_analytic hA hm hcop
  refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
  obtain ⟨hr, hfull, hnm, hpf⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hr, hfull, isFullWilliams_carmichael_order_two hfull, hnm, hpf⟩

/-- Helper turning a fixed modulus upper bound `lp.H ≤ H_max` (with `lp.B ∣ lp.H`) into a
single threshold `k₀` from which `prop_local_main` applies to every `k ≥ k₀`. -/
private lemma prop_local_main_of_bounded_H
    (hA : AnalyticInputs) (H_max : ℕ) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧
      ∀ {ν k : ℕ}, (ν = 1 ∨ ν = 2) → ∀ (lp : LocalPrescription ν k),
        k₀ ≤ k → lp.H ≤ H_max →
        ∃ b ∈ lp.Ω, ∃ N_out : Finset ℕ,
          (k : ℝ) ^ (3 * k) ≤ (N_out.card : ℝ) ∧
          ∀ n ∈ N_out,
            InW ν n ∧ n.primeFactors.card = k ∧ n ≤ k ^ (10 ^ 99 * k) ∧
            lp.d ∣ n ∧ n / lp.d ≡ lp.U b [MOD lp.H] ∧ Nat.Coprime lp.d (n / lp.d) ∧
            ∃ p₀ r₁ r₂ : ℕ,
              p₀ ∈ (n / lp.d).primeFactors ∧ r₁ ∈ (n / lp.d).primeFactors ∧ r₂ ∈ (n / lp.d).primeFactors ∧
              p₀ ≠ r₁ ∧ p₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
              p₀ ≡ lp.c₀ b [MOD lp.H] ∧ r₁ ≡ lp.a₁ b [MOD lp.B] ∧ r₂ ≡ lp.a₂ b [MOD lp.B] ∧
              ∀ p ∈ (n / lp.d).primeFactors,
                k < p ∧ (p ≠ p₀ → p ≠ r₁ → p ≠ r₂ → p ≡ b [MOD lp.B]) := by
  obtain ⟨k_pm, hk_pm100, hpm⟩ := prop_local_main hA (R₁ := 2) (κ' := 1 / 3)
    le_rfl (by norm_num) (by norm_num)
  set M : ℝ := max (H_max : ℝ) 2
  set K_lo : ℝ := max (Real.exp (M ^ (3 : ℝ))) ((Real.log M) ^ (24 : ℝ) + 100)
  let k₀ : ℕ := max k_pm (⌈K_lo⌉₊ + 100)
  refine ⟨k₀, hk_pm100.trans (le_max_left _ _), fun {ν k} hν lp hk hH_le => ?_⟩
  have hk_ge_Klo : K_lo ≤ (k : ℝ) :=
    (Nat.le_ceil K_lo).trans (by exact_mod_cast (show ⌈K_lo⌉₊ ≤ k by omega))
  have hB_le_H : (lp.B : ℝ) ≤ (lp.H : ℝ) := by exact_mod_cast Nat.le_of_dvd lp.H_pos lp.B_dvd_H
  have hH_le_M : (lp.H : ℝ) ≤ M := (by exact_mod_cast hH_le : (lp.H : ℝ) ≤ (H_max : ℝ)).trans (le_max_left _ _)
  have hB_le_M : (lp.B : ℝ) ≤ M := hB_le_H.trans hH_le_M
  have hM_ge2 : (2 : ℝ) ≤ M := le_max_right _ _
  have hM3_le_logk : M ^ (3 : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : Real.exp (M ^ (3 : ℝ)) ≤ (k : ℝ) := (le_max_left _ _).trans hk_ge_Klo
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hM_le_logk_third : M ≤ (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) := by
    calc M = (M ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul (by linarith only [hM_ge2])]; norm_num
      _ ≤ (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hM3_le_logk (by norm_num)
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) :=
    (show (1 : ℝ) ≤ M ^ (3 : ℝ) from Real.one_le_rpow (by linarith only [hM_ge2]) (by norm_num)).trans hM3_le_logk
  have hB_k : (lp.B : ℝ) ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) :=
    hB_le_M.trans (hM_le_logk_third.trans (Real.rpow_le_rpow_of_exponent_le hlogk_ge1 (by norm_num)))
  have hratio_k : (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log (k : ℝ)) ^ (1 / 3 : ℝ) := by
    have hΩ1 : (1 : ℝ) ≤ (lp.Ω.card : ℝ) := by exact_mod_cast lp.Ω_nonempty.card_pos
    exact (div_le_self (Nat.cast_nonneg _) hΩ1).trans (hB_le_M.trans hM_le_logk_third)
  have hH_k : Real.log (lp.H : ℝ) ≤ (k : ℝ) ^ (1 / 24 : ℝ) := by
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith only [hM_ge2])
    have h1 : (Real.log M) ^ (24 : ℝ) ≤ (k : ℝ) :=
      ((by linarith : (Real.log M) ^ (24 : ℝ) ≤ (Real.log M) ^ (24 : ℝ) + 100).trans (le_max_right _ _)).trans hk_ge_Klo
    calc Real.log (lp.H : ℝ) ≤ Real.log M := Real.log_le_log (Nat.cast_pos.mpr lp.H_pos) hH_le_M
      _ = ((Real.log M) ^ (24 : ℝ)) ^ (1 / 24 : ℝ) := by rw [← Real.rpow_mul hlogM_nn]; norm_num
      _ ≤ (k : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  obtain ⟨b, hb, N_out, hcnt, hmem⟩ := hpm hν lp ((le_max_left _ _).trans hk) hB_k hratio_k hH_k
  exact ⟨b, hb, N_out, by exact_mod_cast hcnt, hmem⟩

/-- **Theorem 2.5 (`thm_nonunits_of_analytic`)**:
Complete necessary-and-sufficient criterion and quantitative fixed-length count for arbitrary
(possibly non-unit) residue classes `a mod m` in `InW ν` (`ν ∈ {1, 2}`):
1. Necessity: every `n ∈ InW ν` with `ω(n) = k` and `n ≡ a [MOD m]` forces `AdmissibleNonunit a m k ν`.
2. Sufficiency & count: for fixed `m > 0, a, ν ∈ {1, 2}`, there exists `k₀` such that for every
   `k ≥ k₀`, if `AdmissibleNonunit a m k ν` holds then there are at least `k^(3 k)` integers
   `n ≤ k^(10^99 * k)` in `InW ν` with `ω(n) = k` and `n ≡ a [MOD m]`. -/
theorem thm_nonunits_of_analytic
    (hA : AnalyticInputs) {m a ν : ℕ} (hm : 0 < m) (hν : ν = 1 ∨ ν = 2) :
    (∀ k n : ℕ, InW ν n → n.primeFactors.card = k → n ≡ a [MOD m] →
      AdmissibleNonunit a m k ν) ∧
    (∃ k₀ : ℕ, 100 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → AdmissibleNonunit a m k ν →
      (k : ℝ) ^ (3 * k) ≤
        (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
          InW ν n ∧ n.primeFactors.card = k ∧ n ≡ a [MOD m])).card : ℝ)) := by
  refine ⟨fun k n hin hc hmod => nonunits_necessity hν hin hc hmod, ?_⟩
  obtain ⟨k_pm, hk_pm100, hpm⟩ := prop_local_main_of_bounded_H hA (7200 * m * m ^ 2)
  refine ⟨max k_pm ((Nat.gcd a m).primeFactors.card + 3), hk_pm100.trans (le_max_left _ _),
    fun k hk hadm => ?_⟩
  have hk_large : (Nat.gcd a m).primeFactors.card + 3 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨lp, hd_eq, hmH, hdU_m, _, hH_le, _⟩ := nonunits_sufficiency hm hν hadm hk_large
  have hd_le_m : Nat.gcd a m ≤ m := Nat.gcd_le_right a hm
  have hH_le' : lp.H ≤ 7200 * m * m ^ 2 :=
    hH_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_le_m 2))
  obtain ⟨b, hb, N_out, hcnt, hmem⟩ := hpm hν lp ((le_max_left _ _).trans hk) hH_le'
  refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hin, hc, hle, hd_n, hq_U, _, _⟩ := hmem n hn
  have hn_mod_m : n ≡ a [MOD m] := by
    rw [← Nat.mul_div_cancel' hd_n]
    exact ((hq_U.of_dvd hmH).mul_left lp.d).trans (hdU_m b hb)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hin, hc, hn_mod_m⟩

/-- **Theorem 1.6 (`thm_classification_of_analytic`)**:
For any reduced residue class `a mod m` (`m > 0, gcd(a, m) = 1`), there exists `k₀` such that for
every even `k ≥ k₀`:
1. `∃ n, IsWilliams n ∧ ω(n) = k ∧ n ≡ a [MOD m]` holds if and only if
   `a ≡ 1 [MOD gcd(m, 24)] ∧ (5 ∣ m → a % 5 = 1 ∨ a % 5 = 4)`, and
2. whenever this condition holds, there are at least `k^(3 k)` such Williams numbers
   `n ≤ k^(10^99 * k)`. -/
theorem thm_classification_of_analytic
    (hA : AnalyticInputs) {m a : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      ((∃ n : ℕ, IsWilliams n ∧ n.primeFactors.card = k ∧ n ≡ a [MOD m]) ↔
        (a ≡ 1 [MOD Nat.gcd m 24] ∧ (5 ∣ m → a % 5 = 1 ∨ a % 5 = 4))) ∧
      ((a ≡ 1 [MOD Nat.gcd m 24] ∧ (5 ∣ m → a % 5 = 1 ∨ a % 5 = 4)) →
        (k : ℝ) ^ (3 * k) ≤
          (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
            IsWilliams n ∧ n.primeFactors.card = k ∧ n ≡ a [MOD m])).card : ℝ)) := by
  obtain ⟨hnec, k₀, hk₀100, hsuf⟩ := thm_nonunits_of_analytic hA (a := a) hm (Or.inr rfl)
  refine ⟨k₀, hk₀100, fun k hk hk_even => ?_⟩
  have hiff := classification_even_iff hm hcop hk_even
  have hcnt : (a ≡ 1 [MOD Nat.gcd m 24] ∧ (5 ∣ m → a % 5 = 1 ∨ a % 5 = 4)) →
      (k : ℝ) ^ (3 * k) ≤
        (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
          IsWilliams n ∧ n.primeFactors.card = k ∧ n ≡ a [MOD m])).card : ℝ) := fun h =>
    hsuf k hk (hiff.mpr h)
  refine ⟨⟨fun ⟨n, hn, hc, hmod⟩ => hiff.mp (hnec k n hn hc hmod), fun h => ?_⟩, hcnt⟩
  have hpos : 0 < (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
      IsWilliams n ∧ n.primeFactors.card = k ∧ n ≡ a [MOD m])).card : ℝ) :=
    lt_of_lt_of_le (pow_pos (by exact_mod_cast (show 0 < k by omega)) _) (hcnt h)
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨n, (Finset.mem_filter.mp hn).2⟩

/-- Helper: for any squarefree `n`, `Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1)`. -/
private lemma totient_eq_prod_primeFactors_sub_one {n : ℕ} (hsf : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hprod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
      Nat.totient (∏ q ∈ s, q) = ∏ q ∈ s, (q - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert q s hq ih =>
      intro hpr
      have hqp := hpr q (Finset.mem_insert_self q s)
      have hs : ∀ r ∈ s, r.Prime := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime q (∏ r ∈ s, r) :=
        Nat.coprime_prod_right_iff.mpr fun r hr =>
          (Nat.coprime_primes hqp (hs r hr)).mpr (fun he => hq (he ▸ hr))
      rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.totient_mul hcop, Nat.totient_prime hqp, ih hs]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
  exact hprod n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

/-- **Corollary 2.6 (even `k`, `cor_minimum_v2_of_analytic_even`)**:
For every `t ≥ 3` and `v ≥ 1`, for all sufficiently large even `k`, there are at least `k^(3 k)`
Williams numbers `n ≤ k^(10^99 * k)` with `ω(n) = k`, `v_2(n - 1) = t`, `v_3(n - 1) = v`,
minimum `v_2(φ(n)) = 2 k`, `v_3(φ(n)) = k`, and (whenever `t ≥ 4`) NO prime factor `p ∣ n`
satisfying the full congruence `p^2 - 1 ∣ n - p`. -/
theorem cor_minimum_v2_of_analytic_even
    (hA : AnalyticInputs) {t v : ℕ} (ht : 3 ≤ t) (hv : 1 ≤ v) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      (k : ℝ) ^ (3 * k) ≤
        (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
          IsWilliams n ∧ n.primeFactors.card = k ∧
          (n - 1).factorization 2 = t ∧ (n - 1).factorization 3 = v ∧
          (Nat.totient n).factorization 2 = 2 * k ∧ (Nat.totient n).factorization 3 = k ∧
          (4 ≤ t → ∀ p ∈ n.primeFactors, ¬ p ^ 2 - 1 ∣ n - p))).card : ℝ) := by
  obtain ⟨k₀, hk₀100, hpm⟩ := prop_local_main_of_bounded_H hA (2 ^ (t + 1) * 3 ^ (max 2 (v + 1)) * 25)
  refine ⟨k₀, hk₀100, fun k hk hk_even => ?_⟩
  obtain ⟨lp, hd1, hH_eq, hloc⟩ := cor_minimum_local_even ht hv hk_even (by omega)
  obtain ⟨b, hb, N_out, hcnt, hmem⟩ := hpm (Or.inr rfl) lp hk hH_eq.le
  refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hw, hc, hle, _, hnU, _, p₀, r₁, r₂, _, _, _, _, _, _, hp₀_c, hr₁_a, hr₂_a, hall⟩ := hmem n hn
  rw [hd1, Nat.div_one] at hnU hall
  obtain ⟨hval_n, hval_p⟩ := hloc b hb
  have ⟨hv2_n, hv3_n⟩ := hval_n n hw.2.2.1 hnU
  have hp_v23 : ∀ p ∈ n.primeFactors, (p - 1).factorization 2 = 2 ∧ (p - 1).factorization 3 = 1 := by
    intro p hp
    refine hval_p p (Nat.prime_of_mem_primeFactors hp) ?_
    by_cases h1 : p = p₀
    · exact Or.inr (Or.inr (Or.inr (h1 ▸ hp₀_c)))
    · by_cases h2 : p = r₁
      · exact Or.inr (Or.inl (h2 ▸ hr₁_a))
      · by_cases h3 : p = r₂
        · exact Or.inr (Or.inr (Or.inl (h3 ▸ hr₂_a)))
        · exact Or.inl ((hall p hp).2 h1 h2 h3)
  have htot_eq := totient_eq_prod_primeFactors_sub_one hw.2.1
  have hne0 : ∀ p ∈ n.primeFactors, p - 1 ≠ 0 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hv2_tot : (Nat.totient n).factorization 2 = 2 * k := by
    rw [htot_eq, Nat.factorization_prod hne0, Finsupp.finsetSum_apply,
      Finset.sum_congr rfl (fun p hp => (hp_v23 p hp).1), Finset.sum_const, smul_eq_mul, hc, mul_comm]
  have hv3_tot : (Nat.totient n).factorization 3 = k := by
    rw [htot_eq, Nat.factorization_prod hne0, Finsupp.finsetSum_apply,
      Finset.sum_congr rfl (fun p hp => (hp_v23 p hp).2), Finset.sum_const, smul_eq_mul, hc, mul_one]
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw, hc, hv2_n, hv3_n,
    hv2_tot, hv3_tot, fun ht4 => cor_minimum_no_full_of_ge4 hw (by omega) (by omega)⟩

/-- **Corollary 2.6 (odd `k` with odd-prime exclusion, `cor_minimum_v2_of_analytic_odd`)**:
For every `t ≥ 3` and every finite set `E` of odd primes, for all sufficiently large odd `k`,
there are at least `k^(3 k)` Williams numbers `n ≤ k^(10^99 * k)` with `ω(n) = k`,
`v_2(n - 1) = t`, minimum `v_2(φ(n)) = 2 k + 1`, `q ∤ φ(n)` for every `q ∈ E`, and
(whenever `t ≥ 4`) NO prime factor `p ∣ n` satisfying `p^2 - 1 ∣ n - p`. -/
theorem cor_minimum_v2_of_analytic_odd
    (hA : AnalyticInputs) {t : ℕ} (ht : 3 ≤ t) (E : Finset ℕ) (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Odd k →
      (k : ℝ) ^ (3 * k) ≤
        (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
          IsWilliams n ∧ n.primeFactors.card = k ∧
          (n - 1).factorization 2 = t ∧
          (Nat.totient n).factorization 2 = 2 * k + 1 ∧
          (∀ q ∈ E, ¬ q ∣ Nat.totient n) ∧
          (4 ≤ t → ∀ p ∈ n.primeFactors, ¬ p ^ 2 - 1 ∣ n - p))).card : ℝ) := by
  obtain ⟨k₀, hk₀100, hpm⟩ := prop_local_main_of_bounded_H hA
    (2 ^ (t + 1) * 9 * 25 * (∏ q ∈ E.filter (7 ≤ ·), q))
  refine ⟨k₀, hk₀100, fun k hk hk_odd => ?_⟩
  obtain ⟨lp, hd1, hH_eq, hloc⟩ := cor_minimum_local_odd ht hk_odd (by omega) hE
  obtain ⟨b, hb, N_out, hcnt, hmem⟩ := hpm (Or.inr rfl) lp hk hH_eq.le
  refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hw, hc, hle, _, hnU, _, p₀, r₁, r₂, _, _, hr₂_mem, hp₀r₁, hp₀r₂, hr₁r₂, hp₀_c, hr₁_a, hr₂_a, hall⟩ :=
    hmem n hn
  rw [hd1, Nat.div_one] at hnU hr₂_mem hall
  obtain ⟨hval_n, hval_2, hval_3, hexcl⟩ := hloc b hb
  have hv2_n : (n - 1).factorization 2 = t := hval_n n hw.2.2.1 hnU
  have htot_eq := totient_eq_prod_primeFactors_sub_one hw.2.1
  have hne0 : ∀ p ∈ n.primeFactors, p - 1 ≠ 0 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hr2_v2 : (r₂ - 1).factorization 2 = 3 := hval_3 r₂ (Nat.prime_of_mem_primeFactors hr₂_mem) hr₂_a
  have hother_v2 : ∀ p ∈ n.primeFactors.erase r₂, (p - 1).factorization 2 = 2 := by
    intro p hp
    obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
    refine hval_2 p (Nat.prime_of_mem_primeFactors hp_mem) ?_
    by_cases h1 : p = p₀
    · exact Or.inr (Or.inr (h1 ▸ hp₀_c))
    · by_cases h2 : p = r₁
      · exact Or.inr (Or.inl (h2 ▸ hr₁_a))
      · exact Or.inl ((hall p hp_mem).2 h1 h2 hp_ne)
  have hv2_tot : (Nat.totient n).factorization 2 = 2 * k + 1 := by
    rw [htot_eq, Nat.factorization_prod hne0, Finsupp.finsetSum_apply,
      ← Finset.add_sum_erase _ _ hr₂_mem, hr2_v2,
      Finset.sum_congr rfl hother_v2, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hr₂_mem, hc]
    omega
  have hnot_E : ∀ q ∈ E, ¬ q ∣ Nat.totient n := fun q hq hqd => by
    rw [htot_eq] at hqd
    obtain ⟨p, hp, hqp⟩ := ((hE q hq).1.prime.dvd_finsetProd_iff _).mp hqd
    refine hexcl q hq p (Nat.prime_of_mem_primeFactors hp) ?_ hqp
    by_cases h1 : p = p₀
    · exact Or.inr (Or.inr (Or.inr (h1 ▸ hp₀_c)))
    · by_cases h2 : p = r₁
      · exact Or.inr (Or.inl (h2 ▸ hr₁_a))
      · by_cases h3 : p = r₂
        · exact Or.inr (Or.inr (Or.inl (h3 ▸ hr₂_a)))
        · exact Or.inl ((hall p hp).2 h1 h2 h3)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw, hc, hv2_n,
    hv2_tot, hnot_E, fun ht4 => cor_minimum_no_full_of_ge4 hw (by omega) (by omega)⟩

/-! ### Part 2: Agrawal, Perrin, Popovych, and Cubic Frobenius theorems (Sections 10–11.4) -/

/-- **Theorem 1.4, Corollary 10.2, Perrin Q-signature (11.7), and Fibonacci--Miller--Rabin
(`thm_simultaneous_of_analytic`)**:
For any finite set `R` of primes `r ≡ 1 (mod 4)`, for all sufficiently large `T`, there are at
least `T^(10⁻⁹⁹)` full Williams numbers `n ≤ T` whose prime factors all satisfy
`p ≡ 2483 (mod 5520)` and that simultaneously pass:
1. the strong and enhanced Baillie--PSW tests (`PassesStrongEnhanced n`),
2. the Fibonacci--Miller--Rabin test (`FibonacciMR n`),
3. Agrawal's congruence `(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)` AND `r ∣ n^2 + 1` for every
   `r ∈ insert 5 R`,
4. Grantham's type-Q cubic Frobenius test and all six bilateral Perrin Q-signature entries `(11.7)`. -/
theorem thm_simultaneous_of_analytic (hA : AnalyticInputs)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r % 4 = 1) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ ((10 ^ 99 : ℝ)⁻¹) ≤
        (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧
          AstraShunia.Condition12 n ∧
          (∀ p ∈ n.primeFactors, p % 5520 = 2483 ∧ p % 240 = 83) ∧
          AstraShunia.PassesStrongEnhanced n ∧
          AstraShunia.FibonacciMR n ∧
          (∀ r ∈ insert 5 R,
            ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) ∧ r ∣ n ^ 2 + 1) ∧
          PassesTypeQFrobenius 0 (-1) (-1) n ∧
          ∃ u : (ZMod n)ˣ,
            (u : ZMod n) ^ 3 = (u : ZMod n) + 1 ∧
            (perrinNeg (n + 1) : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 + 2 * (u : ZMod n) ∧
            (perrinNeg n : ZMod n) = -1 ∧
            (perrinNeg (n - 1) : ZMod n) = (u : ZMod n) ∧
            (perrinPos (n - 1) : ZMod n) = (u : ZMod n) ∧
            (perrinPos n : ZMod n) = 0 ∧
            (perrinPos (n + 1) : ZMod n) = (u : ZMod n) ^ 2 + 2 * ((u⁻¹ : (ZMod n)ˣ) : ZMod n))).card : ℝ) := by
  obtain ⟨M, a, _t, hM_pos, ha_cop, _, _, _, _, _, hlocal⟩ := cor_fixedagrawal_local R hR
  obtain ⟨T₀, hT⟩ := thm_1_1_of_analytic hA hM_pos ha_cop
  refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
  obtain ⟨hr, hfull, _, hpf⟩ := Finset.mem_filter.mp hn
  obtain ⟨hmods, hcond12, hbpsw, hfib, hm_sq, hag⟩ := hlocal n hfull hpf
  obtain ⟨hperr_Q, hperr_u⟩ := perrin_of_cor_fixedagrawal hfull (fun p hp => (hmods p hp).1)
  refine Finset.mem_filter.mpr ⟨hr, hfull, hcond12,
    fun p hp => ⟨(hmods p hp).1, (hmods p hp).2.1⟩, hbpsw, hfib, fun r hrS => ?_, hperr_Q, hperr_u⟩
  exact ⟨(hag r hrS).2, (hag r hrS).1⟩

/-- **Prove2Me Goals 1 & 2 (`prove2me_goals_of_analytic`)**:
Direct proof of both `Prove2Me.Goal1` and `Prove2Me.Goal2 AstraShunia.PassesStrongEnhanced`
conditional on `AnalyticInputs`. -/
theorem prove2me_goals_of_analytic (hA : AnalyticInputs) :
    Prove2Me.Goal1 ∧ Prove2Me.Goal2 AstraShunia.PassesStrongEnhanced := by
  have hG2 : Prove2Me.Goal2 AstraShunia.PassesStrongEnhanced := by
    refine ⟨(10 ^ 99 : ℝ)⁻¹, by positivity, fun R hR => ?_⟩
    obtain ⟨T₀, hT⟩ := thm_simultaneous_of_analytic hA R hR
    refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
    obtain ⟨hr, _, hcond12, hmods, hbpsw, _, hag, _, _⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hr, hcond12, fun p hp => (hmods p hp).2, hbpsw, fun r hrS => ?_⟩
    exact ⟨(hag r hrS).1, Nat.mod_eq_zero_of_dvd (hag r hrS).2⟩
  exact AstraShunia.both_goals_of_second hG2

/-- **Theorem 1.5 (quantitative count, `thm_growing_of_analytic`)**:
For every fixed `K ≥ 1`, there exists `c_K > 0` (independent of `θ` and `ε`) such that for every
`θ ∈ (0, 1]`, `ε > 0`, and `R_min : ℕ`, there exist a prime `r ≥ max 5 R_min` and `t_r` with
`r ∣ t_r^2 + 1` such that with `T_r = 2^(θ r^(1/K))`, at least `T_r^(c_K)` full Williams numbers
`n ∈ [T_r^(1 - ε), T_r)` satisfy `r ∣ n^2 + 1`, Agrawal's congruence
`(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)`, `(log₂ n)^K < r`, `PassesStrongEnhanced n`,
and `FibonacciMR n`. -/
theorem thm_growing_of_analytic (hA : AnalyticInputs) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c_K : ℝ, 0 < c_K ∧
      ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → ∀ R_min : ℕ,
        ∃ (r t_r : ℕ), r.Prime ∧ R_min ≤ r ∧ 5 ≤ r ∧ r ∣ t_r ^ 2 + 1 ∧
          let T_r : ℝ := (2 : ℝ) ^ (θ * (r : ℝ) ^ K⁻¹)
          T_r ^ c_K ≤
            (((Finset.range (⌊T_r⌋₊ + 1)).filter (fun n =>
              IsFullWilliams n ∧ T_r ^ (1 - ε) ≤ (n : ℝ) ∧ (n : ℝ) < T_r ∧
              (∀ p ∈ n.primeFactors, p % 240 = 83 ∧ p ≡ t_r [MOD r]) ∧
              r ∣ n ^ 2 + 1 ∧
              ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1) ∧
              (Real.logb 2 n) ^ K < (r : ℝ) ∧
              AstraShunia.PassesStrongEnhanced n ∧
              AstraShunia.FibonacciMR n)).card : ℝ) := by
  obtain ⟨c_K, hc_K, hfrob⟩ := thm_frob_ii hA hK
  refine ⟨c_K, hc_K, fun {θ} hθ0 hθ1 {ε} hε R_min => ?_⟩
  have hQ_o : ∀ δ : ℝ, 0 < δ → ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      Real.log (Module.finrank ℚ ℚ : ℝ) +
        Real.log ((((NumberField.discr ℚ).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
        δ * Real.log (Real.log T) := fun δ hδ => by
    refine ⟨Real.exp (Real.exp 1), fun T hT => ?_⟩
    have hdiscr : (NumberField.discr ℚ).natAbs = 1 := by
      have h1 : NumberField.discr ℚ = 1 := NumberField.discr_rat
      rw [h1]; rfl
    rw [Module.finrank_self, Nat.cast_one, Real.log_one, hdiscr, Nat.primeFactors_one,
      Finset.prod_empty, Nat.cast_one, Real.log_one, add_zero]
    have hlogT : Real.exp 1 ≤ Real.log T := by
      have h := Real.log_le_log (Real.exp_pos _) hT; rwa [Real.log_exp] at h
    have hllT : (1 : ℝ) ≤ Real.log (Real.log T) := by
      have h := Real.log_le_log (Real.exp_pos _) hlogT; rwa [Real.log_exp] at h
    nlinarith only [hδ, hllT]
  haveI hGalQ : @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra := by
    rw [Subsingleton.elim (DivisionRing.toRatAlgebra (R := ℚ)) (Algebra.id ℚ)]
    exact IsGalois.self ℚ
  haveI : ∀ _ : ℝ, @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra := fun _ => hGalQ
  obtain ⟨r, t_r, hr_pr, hr_R, hr5, hr_sq, _C, N_out, hcnt, hN_out⟩ :=
    hfrob (m := 1) (a := 1) one_pos (Nat.coprime_one_left 1) (by decide) hθ0 hθ1 (fun _ => ℚ) hQ_o hε R_min 0
  refine ⟨r, t_r, hr_pr, hr_R, hr5, hr_sq, hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
  obtain ⟨hfull, hlo, hhi, _, _, _, hpf⟩ := hN_out n hn
  have hfac : ∀ p ∈ n.primeFactors, p % 240 = 83 ∧ p ≡ t_r [MOD r] := fun p hp =>
    ⟨(hpf p hp).2.2.1, (hpf p hp).2.2.2.1⟩
  obtain ⟨hr_n2, hag, hlogK, hbpsw, hfib⟩ := thm_growing_from_frob hK hθ1 hr_pr hr5 hr_sq hfull hfac hhi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hhi.le)),
    hfull, hlo, hhi, hfac, hr_n2, hag, hlogK, hbpsw, hfib⟩

/-- **Theorem 1.5 (limiting `AssemblySequence` & `GrowingPair` deduction, `thm_growing_sequence_of_analytic`)**:
For every `K ≥ 1` and `0 < θ ≤ 1`, constructs sequences `n, r, t : ℕ → ℕ` satisfying
`AstraShunia.AssemblySequence K θ n r t` and deduces `AstraShunia.growing_of_assembly`
(infinitely many growing pairs with `(log₂ n_i) / r_i^(1/K) → θ` from below). -/
theorem thm_growing_sequence_of_analytic (hA : AnalyticInputs)
    {K θ : ℝ} (hK : 1 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ n r t : ℕ → ℕ,
      AstraShunia.AssemblySequence K θ n r t ∧
      {u : ℕ × ℕ | AstraShunia.GrowingPair K u.1 u.2}.Infinite ∧
      (∀ i, AstraShunia.GrowingPair K (n i) (r i)) ∧
      (∀ i, Real.logb 2 (n i) / (r i : ℝ) ^ K⁻¹ < θ) ∧
      Tendsto (fun i => Real.logb 2 (n i) / (r i : ℝ) ^ K⁻¹) atTop (𝓝 θ) := by
  obtain ⟨c_K, hc_K, hgrow⟩ := thm_growing_of_analytic hA hK
  have hstep : ∀ i : ℕ, ∃ (n r t : ℕ),
      AstraShunia.Residues n r t ∧ i + 5 ≤ r ∧
      Real.logb 2 n < θ * (r : ℝ) ^ K⁻¹ ∧
      (1 - 1 / ((i : ℝ) + 2)) * (θ * (r : ℝ) ^ K⁻¹) ≤ Real.logb 2 n := by
    intro i
    have hε : (0 : ℝ) < 1 / ((i : ℝ) + 2) := by positivity
    obtain ⟨r, t, hr_pr, hr_ge, hr5, hr_sq, hcnt⟩ := hgrow hθ0 hθ1 hε (i + 5)
    set T_r : ℝ := (2 : ℝ) ^ (θ * (r : ℝ) ^ K⁻¹)
    have hT_pos : 0 < T_r := Real.rpow_pos_of_pos (by norm_num) _
    have hcard_pos : 0 < (((Finset.range (⌊T_r⌋₊ + 1)).filter _).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) hcnt
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
    obtain ⟨_, hfull, hlo, hhi, hfac, _, _, _, _, _⟩ := Finset.mem_filter.mp hn
    have hcond12 : AstraShunia.Condition12 n :=
      ⟨hfull.1.2.1, hfull.1.2.2.1, hfull.1.2.2.2.1, fun p hp => ⟨by have := (hfac p hp).1; omega, hfull.2 p hp⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hfull.1.pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt_b : Real.logb 2 n < θ * (r : ℝ) ^ K⁻¹ := by
      rw [Real.logb, div_lt_iff₀ hlog2_pos]
      have h1 := Real.log_lt_log hn_pos hhi
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    have hge_b : (1 - 1 / ((i : ℝ) + 2)) * (θ * (r : ℝ) ^ K⁻¹) ≤ Real.logb 2 n := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hT_pos _) hlo
      rw [Real.log_rpow hT_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
      linarith only [h1]
    exact ⟨n, r, t, ⟨hcond12, hr_pr, hr5, hr_sq, hfac⟩, hr_ge, hlt_b, hge_b⟩
  let n : ℕ → ℕ := fun i => (hstep i).choose
  let r : ℕ → ℕ := fun i => (hstep i).choose_spec.choose
  let t : ℕ → ℕ := fun i => (hstep i).choose_spec.choose_spec.choose
  have hspec : ∀ i, AstraShunia.Residues (n i) (r i) (t i) ∧ i + 5 ≤ r i ∧
      Real.logb 2 (n i) < θ * (r i : ℝ) ^ K⁻¹ ∧
      (1 - 1 / ((i : ℝ) + 2)) * (θ * (r i : ℝ) ^ K⁻¹) ≤ Real.logb 2 (n i) := fun i =>
    (hstep i).choose_spec.choose_spec.choose_spec
  have hseq : AstraShunia.AssemblySequence K θ n r t := by
    refine ⟨fun i => (hspec i).1, ?_, fun i => (hspec i).2.2.1, ?_⟩
    · rw [Filter.tendsto_atTop_atTop]
      intro b; exact ⟨b, fun i hi => by have := (hspec i).2.1; omega⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun i : ℕ => (1 - 1 / ((i : ℝ) + 2)) * θ) (h := fun _ => θ) ?_ tendsto_const_nhds
        (fun i => ?_) (fun i => ?_)
      · have h0 : Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun i : ℕ => ((i : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [one_div] using h1
        have hsub : Tendsto (fun i : ℕ => (1 : ℝ) - (1 : ℝ) / ((i : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h0
        simpa only [sub_zero, one_mul] using hsub.mul_const θ
      · have hpos : 0 < (r i : ℝ) ^ K⁻¹ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hspec i).1.prime.pos) _
        rw [le_div_iff₀ hpos]
        have := (hspec i).2.2.2; linarith only [this]
      · have hpos : 0 < (r i : ℝ) ^ K⁻¹ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hspec i).1.prime.pos) _
        exact ((div_lt_iff₀ hpos).mpr (hspec i).2.2.1).le
  exact ⟨n, r, t, hseq, AstraShunia.growing_of_assembly hK hθ1 hseq⟩

/-- **Corollary 11.2 (part 1 — fixed least missing divisor `r ∈ {3, 4}` or odd prime `r`,
`cor_missing_fixed_of_analytic`)**:
For `r = 3`, `r = 4`, or any odd prime `r`, for all sufficiently large `T`, there are at least
`T^(10 γ₀)` full Williams numbers `n < T` with least missing divisor `r(n) = r`,
`2^(n - 1) ≡ 1 [MOD n]`, and `(1 + X)^n ≡ 1 + X^n (mod n, X^r - 2)`. -/
theorem cor_missing_fixed_of_analytic (hA : AnalyticInputs) {r : ℕ}
    (hr : r = 3 ∨ r = 4 ∨ (r.Prime ∧ Odd r)) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ (10 * gamma0) ≤
        (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧ IsLeastMissing r n ∧
          2 ^ (n - 1) ≡ 1 [MOD n] ∧
          ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n))).card : ℝ) := by
  have hQ_frob : ∀ {m a : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) (L_min : ℕ),
      ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        T ^ (10 * gamma0) ≤
          (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
            IsFullWilliams n ∧ ∀ p ∈ n.primeFactors, L_min < p ∧ p ≡ a [MOD m])).card : ℝ) := by
    intro m a hm hcop L_min
    obtain ⟨T₁, hT₁100, hfrob⟩ := thm_frob_i hA (κ := 1 / 8) (by norm_num) (by norm_num)
      (ε := 1 / 2) (by norm_num) L_min
    refine ⟨max T₁ (Real.exp (Real.exp ((m : ℝ) ^ (8 : ℝ) + 10))), fun T hT => ?_⟩
    have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
    have hT_exp : Real.exp (Real.exp ((m : ℝ) ^ (8 : ℝ) + 10)) ≤ T := (le_max_right _ _).trans hT
    have hll_ge : (m : ℝ) ^ (8 : ℝ) + 10 ≤ Real.log (Real.log T) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hT_exp; rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    have hm_bd : (m : ℝ) ≤ (Real.log (Real.log T)) ^ (1 / 8 : ℝ) := by
      calc (m : ℝ) = ((m : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
        _ ≤ (Real.log (Real.log T)) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hll_ge]) (by norm_num)
    have hQ_bd : Real.log (Module.finrank ℚ ℚ : ℝ) +
        Real.log ((((NumberField.discr ℚ).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
        (gamma0 / 10000) * Real.log (Real.log T) := by
      have hdiscr : (NumberField.discr ℚ).natAbs = 1 := by
        have h1 : NumberField.discr ℚ = 1 := NumberField.discr_rat; rw [h1]; rfl
      rw [Module.finrank_self, Nat.cast_one, Real.log_one, hdiscr, Nat.primeFactors_one,
        Finset.prod_empty, Nat.cast_one, Real.log_one, add_zero]
      have : 0 ≤ Real.log (Real.log T) := by linarith only [hll_ge, Real.rpow_nonneg (Nat.cast_nonneg m) (8 : ℝ)]
      have := gamma0_pos; positivity
    haveI : @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra := by
      rw [Subsingleton.elim (DivisionRing.toRatAlgebra (R := ℚ)) (Algebra.id ℚ)]
      exact IsGalois.self ℚ
    obtain ⟨_C, N_out, hcnt, hmem⟩ := hfrob T hT1 hm hcop hm_bd ℚ hQ_bd
    refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
    obtain ⟨hfull, _, hlt, _, hpf⟩ := hmem n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt.le)),
      hfull, fun p hp => ⟨(hpf p hp).1, (hpf p hp).2.1⟩⟩
  rcases hr with rfl | rfl | ⟨hr_pr, hr_odd⟩
  · obtain ⟨T₀, hT⟩ := hQ_frob (m := 24) (a := 11) (by decide) (by decide) 0
    refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
    obtain ⟨hrng, hfull, hpf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hrng, hfull,
      cor_missing_three hfull (fun p hp => by simpa [Nat.ModEq] using (hpf p hp).2)⟩
  · obtain ⟨T₀, hT⟩ := hQ_frob (m := 12) (a := 7) (by decide) (by decide) 0
    refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
    obtain ⟨hrng, hfull, hpf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hrng, hfull,
      cor_missing_four hfull (fun p hp => by simpa [Nat.ModEq] using (hpf p hp).2)⟩
  · obtain ⟨a, hm_pos, ha_cop, hmiss⟩ := cor_missing_fixed_odd_prime hr_pr hr_odd
    obtain ⟨T₀, hT⟩ := hQ_frob hm_pos ha_cop r
    refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
    obtain ⟨hrng, hfull, hpf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hrng, hfull, hmiss n hfull hpf⟩

/-- **Corollary 11.2 (part 2 — arbitrary subset `R` of primes in `(y/2, y]`,
`cor_missing_subset_of_analytic`)**:
For any `y ≥ 25` and finite set `R` of primes in `(y/2, y]`, for all sufficiently large
odd `k`, there are at least `k^(3 k)` full Williams numbers `n ≤ k^(10^99 * k)` with `ω(n) = k`
whose exact set of missing divisors in `[1, y]` of `n (n - 1)` is `R`, and which satisfy Lemma 11.1
for every divisor `d ∣ ∏_{r ∈ R} r`, every `b₀ : ℤ`, and every `f : ℤ[X]`. -/
theorem cor_missing_subset_of_analytic (hA : AnalyticInputs) {y : ℕ} (hy : 25 ≤ y)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ y / 2 < r ∧ r ≤ y) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Odd k →
      (k : ℝ) ^ (3 * k) ≤
        (((Finset.range (k ^ (10 ^ 99 * k) + 1)).filter (fun n =>
          IsFullWilliams n ∧ n.primeFactors.card = k ∧
          (Finset.Icc 1 y).filter (fun d => ¬ d ∣ n * (n - 1)) = R ∧
          ∀ d : ℕ, 0 < d → d ∣ R.prod id → ∀ (b₀ : ℤ) (f : ℤ[X]),
            ((X : (ZMod n)[X]) ^ d - C (b₀ : ZMod n)) ∣
              (f.map (Int.castRingHom (ZMod n))) ^ n -
                expand (ZMod n) n (f.map (Int.castRingHom (ZMod n))))).card : ℝ) := by
  set m := (Finset.Icc 1 y).lcm id
  set Rprod := R.prod id
  obtain ⟨k_pm, hk_pm100, hpm⟩ := prop_local_main_of_bounded_H hA (2 * m * Rprod)
  refine ⟨max k_pm (Rprod + 10), hk_pm100.trans (le_max_left _ _), fun k hk hk_odd => ?_⟩
  obtain ⟨lp, hd1, hH_eq, hmiss⟩ := cor_missing_local_lift hy hR hk_odd (by omega)
  obtain ⟨b, hb, N_out, hcnt, hmem⟩ := hpm (Or.inl rfl) lp ((le_max_left _ _).trans hk) hH_eq.le
  refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hfull, hc, hle, _, hnU, _, p₀, r₁, r₂, _, _, _, _, _, _, hp₀_c, hr₁_a, hr₂_a, hall⟩ := hmem n hn
  rw [hd1, Nat.div_one] at hnU hall
  have hall' : ∀ p ∈ n.primeFactors,
      Rprod < p ∧ (p ≡ b [MOD lp.B] ∨ p ≡ lp.a₁ b [MOD lp.B] ∨
        p ≡ lp.a₂ b [MOD lp.B] ∨ p ≡ lp.c₀ b [MOD lp.H]) := by
    intro p hp
    refine ⟨lt_of_lt_of_le (by omega) (hall p hp).1, ?_⟩
    by_cases h1 : p = p₀
    · exact Or.inr (Or.inr (Or.inr (h1 ▸ hp₀_c)))
    · by_cases h2 : p = r₁
      · exact Or.inr (Or.inl (h2 ▸ hr₁_a))
      · by_cases h3 : p = r₂
        · exact Or.inr (Or.inr (Or.inl (h3 ▸ hr₂_a)))
        · exact Or.inl ((hall p hp).2 h1 h2 h3)
  obtain ⟨hset, huniv⟩ := hmiss b hb n hfull hnU hall'
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfull, hc, hset, huniv⟩

/-- **Proposition 11.4 (`prop_cubics_of_analytic`)**:
For any finite family of monic cubics `F_i(X) = X^3 + a_i X^2 + b_i X + c_i ∈ ℤ[X]` with
nonzero discriminants `Δ_i`:
1. Full equivalence: simultaneous type-Q cubic Frobenius pseudoprimes `n ∈ W*` exist if and only
   if no odd-length product of the `Δ_i` is a square in `ℚ`.
2. Quantitative count: whenever no odd-length product of the `Δ_i` is a square in `ℚ`, for all
   sufficiently large `T`, there are at least `T^(10⁻⁹⁹)` full Williams numbers `n ≤ T`
   simultaneously passing Grantham's type-Q cubic Frobenius test for all `F_i`. -/
theorem prop_cubics_of_analytic (hA : AnalyticInputs) {v : ℕ} (a b c : Fin v → ℤ)
    (hΔ : ∀ i, cubicDisc (a i) (b i) (c i) ≠ 0) :
    ((∀ I : Finset (Fin v), Odd I.card →
        ¬ IsSquare (∏ i ∈ I, ((cubicDisc (a i) (b i) (c i) : ℤ) : ℚ))) ↔
      ∃ n : ℕ, IsFullWilliams n ∧ ∀ i : Fin v, PassesTypeQFrobenius (a i) (b i) (c i) n) ∧
    ((∀ I : Finset (Fin v), Odd I.card →
        ¬ IsSquare (∏ i ∈ I, ((cubicDisc (a i) (b i) (c i) : ℤ) : ℚ))) →
      ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        T ^ ((10 ^ 99 : ℝ)⁻¹) ≤
          (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
            IsFullWilliams n ∧ ∀ i : Fin v, PassesTypeQFrobenius (a i) (b i) (c i) n)).card : ℝ)) := by
  have hW : ∀ M r : ℕ, 0 < M → Nat.Coprime r M →
      ∃ n : ℕ, IsFullWilliams n ∧ ∀ p ∈ n.primeFactors, p ≡ r [MOD M] := by
    intro M r hM hcop
    obtain ⟨T₀, hT⟩ := thm_1_1_of_analytic hA hM hcop
    set T := max T₀ 2
    have hpos : 0 < (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
        IsFullWilliams n ∧ n ≡ r [MOD M] ∧ ∀ p ∈ n.primeFactors, p ≡ r [MOD M])).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (le_max_right T₀ 2)) _)
        (hT T (le_max_left _ _))
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨_, hfull, _, hpf⟩ := Finset.mem_filter.mp hn
    exact ⟨n, hfull, hpf⟩
  refine ⟨prop_cubics_iff a b c hΔ hW, fun hno => ?_⟩
  obtain ⟨M, r, hM, hcop, hclass⟩ := prop_cubics_sufficiency a b c hΔ hno
  obtain ⟨T₀, hT⟩ := thm_1_1_of_analytic hA hM hcop
  refine ⟨T₀, fun T hTT => (hT T hTT).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))⟩
  obtain ⟨hrng, hfull, _, hpf⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hrng, hfull, hclass n hfull hpf⟩

/-! ### Part 3: Simultaneous strong tests via Frobenius conjugacy classes (Corollary 11.5) -/

/-- Helper: if `n ≡ c [MOD 2^w]` and `c ≠ 0` has `v_2(c) < w`, then `v_2(n) = v_2(c)`. -/
private lemma v2_eq_of_modEq_two_pow {n c w : ℕ} (hmod : n ≡ c [MOD 2 ^ w]) (hc : c ≠ 0)
    (hvc : c.factorization 2 < w) : n.factorization 2 = c.factorization 2 := by
  set v := c.factorization 2
  have hv_le : v ≤ w := hvc.le
  have h2v_c : 2 ^ v ∣ c := Nat.ordProj_dvd c 2
  have h2v_n : 2 ^ v ∣ n :=
    Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd (pow_dvd_pow 2 hv_le)).trans
      (Nat.modEq_zero_iff_dvd.mpr h2v_c))
  have hnd_c : ¬ 2 ^ (v + 1) ∣ c := fun hd => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hc).mp hd; omega
  have hnd_n : ¬ 2 ^ (v + 1) ∣ n := fun hd => hnd_c <|
    Nat.modEq_zero_iff_dvd.mp ((hmod.symm.of_dvd (pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr hd))
  have hn0 : n ≠ 0 := fun h0 => hnd_n (h0 ▸ dvd_zero _)
  have hge : v ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2v_n
  have hlt : ¬ v + 1 ≤ n.factorization 2 := fun h =>
    hnd_n ((Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr h)
  omega

/-- Helper: refine any reduced progression `a₀ mod m₀` to a reduced progression `a mod m`
(`m₀ ∣ m`, `a ≡ a₀ [MOD m₀]`) fixing both `v_2(p - 1) = b_lin` and `v_2(p^2 - 1) = e`
for all primes `p ≡ a [MOD m]`. -/
private lemma refine_prog_fixing_v2 {m₀ a₀ : ℕ} (hm₀ : 0 < m₀) (hcop₀ : Nat.Coprime a₀ m₀) :
    ∃ m a b_lin e : ℕ,
      0 < m ∧ m₀ ∣ m ∧ Nat.Coprime a m ∧ a ≡ a₀ [MOD m₀] ∧
      1 ≤ b_lin ∧ 3 ≤ e ∧ b_lin ≤ e ∧
      ∀ p : ℕ, p.Prime → p ≡ a [MOD m] →
        (p - 1).factorization 2 = b_lin ∧ (p ^ 2 - 1).factorization 2 = e := by
  set v := m₀.factorization 2
  set m_odd := m₀ / 2 ^ v
  have h2v_dvd : 2 ^ v ∣ m₀ := Nat.ordProj_dvd m₀ 2
  have hm₀_eq : m₀ = 2 ^ v * m_odd := (Nat.mul_div_cancel' h2v_dvd).symm
  have hm_odd_odd : Odd m_odd := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2d : 2 ∣ m_odd := by omega
    have h2v1 : 2 ^ (v + 1) ∣ m₀ := by
      rw [hm₀_eq, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ v) h2d
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm₀.ne').mp h2v1
    omega
  have ha₂_ex : ∃ w a₂ : ℕ, v ≤ w ∧ 3 ≤ a₂ ∧ Odd a₂ ∧ a₂ ≡ a₀ [MOD 2 ^ v] ∧
      (a₂ - 1).factorization 2 < w ∧ (a₂ + 1).factorization 2 < w := by
    by_cases hv : v ≤ 1
    · refine ⟨3, 3, by omega, le_rfl, by decide, ?_, ?_, ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
        · rw [hv0, pow_zero]; exact Nat.modEq_one
        · rw [hv1, pow_one]
          have h2_m0 : 2 ∣ m₀ := by rw [hm₀_eq, hv1, pow_one]; exact dvd_mul_right 2 m_odd
          have ha₀_odd : Odd a₀ := Nat.coprime_two_right.mp (hcop₀.coprime_dvd_right h2_m0)
          obtain ⟨k, hk⟩ := ha₀_odd
          change 3 % 2 = a₀ % 2; omega
      · show (2 : ℕ).factorization 2 < 3
        rw [Nat.prime_two.factorization_self]; omega
      · show (4 : ℕ).factorization 2 < 3
        rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
        omega
    · have hv2 : 2 ≤ v := by omega
      have h2_m0 : 2 ∣ m₀ := (dvd_pow_self 2 (by omega : v ≠ 0)).trans h2v_dvd
      have ha₀_odd : Odd a₀ := Nat.coprime_two_right.mp (hcop₀.coprime_dvd_right h2_m0)
      set c := a₀ % 2 ^ v
      have hc_lt : c < 2 ^ v := Nat.mod_lt a₀ (pow_pos (by decide) v)
      have hc_mod : c ≡ a₀ [MOD 2 ^ v] := Nat.mod_modEq a₀ (2 ^ v)
      have hc_odd : Odd c := by
        have h2 : c % 2 = a₀ % 2 := hc_mod.of_dvd (dvd_pow_self 2 (by omega : v ≠ 0))
        rw [Nat.odd_iff, h2]; exact Nat.odd_iff.mp ha₀_odd
      have h4_le : 4 ≤ 2 ^ v := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv2
      have hlt_v2 : ∀ x : ℕ, 0 < x → x < 2 ^ (v + 2) → x.factorization 2 < v + 2 := fun x hx hxl => by
        by_contra hge
        push Not at hge
        have hd : 2 ^ (v + 2) ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr hge
        have := Nat.le_of_dvd hx hd
        omega
      by_cases hc1 : c = 1
      · refine ⟨v + 2, 1 + 2 ^ v, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · obtain ⟨k, hk⟩ : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
          exact ⟨k, by omega⟩
        · have h1 : 1 + 2 ^ v ≡ c [MOD 2 ^ v] := by
            rw [hc1]; change (1 + 2 ^ v) % 2 ^ v = 1 % 2 ^ v; simp
          exact h1.trans hc_mod
        · exact hlt_v2 _ (by omega)
            (by rw [Nat.add_sub_cancel_left]; exact Nat.pow_lt_pow_right (by decide) (by omega))
        · exact hlt_v2 _ (by omega) (by
            have : 2 ^ (v + 2) = 4 * 2 ^ v := by rw [pow_add]; ring
            omega)
      · have hc3 : 3 ≤ c := by obtain ⟨k, hk⟩ := hc_odd; omega
        refine ⟨v + 2, c, by omega, hc3, hc_odd, hc_mod, ?_, ?_⟩
        · exact hlt_v2 _ (by omega) (by
            have : 2 ^ v < 2 ^ (v + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
            omega)
        · exact hlt_v2 _ (by omega) (by
            have : 2 ^ (v + 2) = 4 * 2 ^ v := by rw [pow_add]; ring
            omega)
  obtain ⟨w, a₂, hvw, ha₂_3, ha₂_odd, ha₂_mod, hv_sub, hv_add⟩ := ha₂_ex
  have hcop_2w_odd : Nat.Coprime (2 ^ w) m_odd := (Nat.coprime_two_left.mpr hm_odd_odd).pow_left w
  obtain ⟨a, ha_2w, ha_odd⟩ := Nat.chineseRemainder hcop_2w_odd a₂ a₀
  set m := 2 ^ w * m_odd
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by decide) w) hm_odd_odd.pos
  have hm₀_m : m₀ ∣ m := by
    rw [hm₀_eq]; exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hvw) m_odd
  have ha_cop : Nat.Coprime a m := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      refine (coprime_of_modEq Nat.prime_two (ha_2w.of_dvd (dvd_pow_self 2 (by omega)))).mpr ?_
      exact Nat.coprime_two_right.mpr ha₂_odd
    · rw [Nat.Coprime, ha_odd.gcd_eq]
      exact (hcop₀.coprime_dvd_right (by rw [hm₀_eq]; exact dvd_mul_left _ _)).gcd_eq_one
  have ha_m₀ : a ≡ a₀ [MOD m₀] := by
    rw [hm₀_eq]
    have hcop_2v : Nat.Coprime (2 ^ v) m_odd := (Nat.coprime_two_left.mpr hm_odd_odd).pow_left v
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_2v).mp
      ⟨(ha_2w.of_dvd (pow_dvd_pow 2 hvw)).trans ha₂_mod, ha_odd⟩
  set b_lin := (a₂ - 1).factorization 2
  set b_plus := (a₂ + 1).factorization 2
  set e := b_lin + b_plus
  have hb_lin_pos : 1 ≤ b_lin :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
      (by obtain ⟨k, hk⟩ := ha₂_odd; exact ⟨k, by omega⟩)
  have hb_plus_pos : 1 ≤ b_plus :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
      (by obtain ⟨k, hk⟩ := ha₂_odd; exact ⟨k + 1, by omega⟩)
  have he3 : 3 ≤ e := by
    have h4 : 4 ∣ a₂ - 1 ∨ 4 ∣ a₂ + 1 := by obtain ⟨k, hk⟩ := ha₂_odd; omega
    rcases h4 with h | h
    · have : 2 ≤ b_lin := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (show 2 ^ 2 ∣ a₂ - 1 from h)
      omega
    · have : 2 ≤ b_plus := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (show 2 ^ 2 ∣ a₂ + 1 from h)
      omega
  refine ⟨m, a, b_lin, e, hm_pos, hm₀_m, ha_cop, ha_m₀, hb_lin_pos, he3, by omega, fun p hp hpa => ?_⟩
  have hp_2w : p ≡ a₂ [MOD 2 ^ w] := (hpa.of_dvd (dvd_mul_right (2 ^ w) m_odd)).trans ha_2w
  have hpm1_mod : p - 1 ≡ a₂ - 1 [MOD 2 ^ w] := by
    rw [Nat.modEq_iff_dvd] at hp_2w ⊢
    rw [Int.ofNat_sub hp.one_le, Int.ofNat_sub (by omega : 1 ≤ a₂)]
    simpa [sub_sub_sub_cancel_right] using hp_2w
  have hpp1_mod : p + 1 ≡ a₂ + 1 [MOD 2 ^ w] := hp_2w.add_right 1
  have h1 : (p - 1).factorization 2 = b_lin := v2_eq_of_modEq_two_pow hpm1_mod (by omega) hv_sub
  have h2 : (p + 1).factorization 2 = b_plus := v2_eq_of_modEq_two_pow hpp1_mod (by omega) hv_add
  have hsq : (p ^ 2 - 1).factorization 2 = (p - 1).factorization 2 + (p + 1).factorization 2 := by
    rw [← Williams.Local.prod_neighbors hp.one_le,
      Nat.factorization_mul (by have := hp.two_le; omega) (by omega), Finsupp.add_apply]
  exact ⟨h1, by rw [hsq, h1, h2]⟩

/-- Commutation of `Polynomial.eval` with `Polynomial.map` along any ring hom. -/
private lemma eval_map_apply_hom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P : A[X]) (y : A) : (P.map φ).eval (φ y) = φ (P.eval y) := by
  rw [Polynomial.eval_map]
  simpa only [RingHom.comp_id, Polynomial.eval₂_id] using
    (Polynomial.hom_eval₂ P (RingHom.id A) φ y).symm

/-- In any field `L` receiving a finite field `K` via `ι : K →+* L`, the solutions of
`z ^ (#K) = z` in `L` are precisely the image of `ι`. -/
private lemma pow_card_eq_self_iff_mem_range {K L : Type*} [Field K] [Fintype K] [Field L]
    (ι : K →+* L) (z : L) :
    z ^ Fintype.card K = z ↔ ∃ y : K, ι y = z := by
  constructor
  · intro hz
    set q := Fintype.card K
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    let P : L[X] := X ^ q - X
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : L[X] => f.coeff q) h0
      rw [coeff_zero, coeff_sub, coeff_X_pow, if_pos rfl, coeff_X,
        if_neg (by omega : (1 : ℕ) ≠ q), sub_zero] at hc
      exact one_ne_zero hc
    have hP_deg : P.natDegree ≤ q := by
      dsimp only [P]
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [natDegree_X]; omega
    have hcard_roots : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
    set S : Finset L := Finset.univ.image ι
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      dsimp only [P]
      rw [eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card y, sub_self]
    have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (hS_card ▸ hcard_roots)
    have hz_mem : z ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      dsimp only [P]
      rw [eval_sub, eval_pow, eval_X, hz, sub_self]
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz_mem
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [← map_pow, FiniteField.pow_card y]

/-- Diamond-free abstract-field step for `arithFrob_monic_has_root_iff`: given an abstract field `F`
of characteristic `p` receiving `π : R →+* F` where `σ` acts as the `p`-th power Frobenius and
`g mod p` splits separably via `R₀ : Multiset R`, root existence of `g` in `ZMod p` (resp.
`GaloisField p 2`) is equivalent to `σ` (resp. `σ ^ 2`) having a fixed point in `R₀`. -/
private lemma arithFrob_field_step {R F : Type*} [CommRing R] [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p]
    (π : R →+* F) (σ_act : R → R) (R₀ : Multiset R) (g : ℤ[X])
    (hσ_mem : ∀ r ∈ R₀, σ_act r ∈ R₀)
    (hπ_σ : ∀ x : R, π (σ_act x) = (π x) ^ p)
    (hg_prod : g.map (Int.castRingHom F) = (R₀.map (fun r => X - C (π r))).prod)
    (hsep : (g.map (Int.castRingHom (ZMod p))).Separable) :
    ((∃ y : ZMod p, (g.map (Int.castRingHom (ZMod p))).IsRoot y) ↔
      ∃ r ∈ R₀, σ_act r = r) ∧
    ((∃ y : GaloisField p 2, (g.map (Int.castRingHom (GaloisField p 2))).IsRoot y) ↔
      ∃ r ∈ R₀, σ_act (σ_act r) = r) := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let ι : ZMod p →+* F := algebraMap (ZMod p) F
  have hπ_σ2 : ∀ x : R, π (σ_act (σ_act x)) = (π x) ^ (p ^ 2) := fun x => by
    rw [hπ_σ, hπ_σ, ← pow_mul, ← sq]
  have hσ2_mem : ∀ r ∈ R₀, σ_act (σ_act r) ∈ R₀ := fun r hr => hσ_mem _ (hσ_mem r hr)
  have hgF_prod : (g.map (Int.castRingHom (ZMod p))).map ι = (R₀.map (fun r => X - C (π r))).prod := by
    rw [Polynomial.map_map, show ι.comp (Int.castRingHom (ZMod p)) = Int.castRingHom F from
      RingHom.ext_int _ _]
    exact hg_prod
  have hF_sep : ((g.map (Int.castRingHom (ZMod p))).map ι).Separable :=
    (Polynomial.separable_map ι).mpr hsep
  have hR₀_nodup : (R₀.map π).Nodup := by
    have hnd := Polynomial.nodup_roots hF_sep
    rw [hgF_prod] at hnd
    have hroots_eq : ((R₀.map (fun r => X - C (π r))).prod).roots = R₀.map π := by
      have hmap_eq : R₀.map (fun r => X - C (π r)) = (R₀.map π).map (fun c => X - C c) := by
        rw [Multiset.map_map]; rfl
      rw [hmap_eq, Polynomial.roots_multiset_prod_X_sub_C]
    rwa [hroots_eq] at hnd
  have hπ_inj : ∀ r₁ ∈ R₀, ∀ r₂ ∈ R₀, π r₁ = π r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have hcons : R₀ = r₁ ::ₘ (R₀.erase r₁) := (Multiset.cons_erase hr₁).symm
    have hr₂_er : r₂ ∈ R₀.erase r₁ := (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hr₂
    have hnd := hR₀_nodup
    rw [hcons, Multiset.map_cons, Multiset.nodup_cons] at hnd
    exact hnd.1 (Multiset.mem_map.mpr ⟨r₂, hr₂_er, heq.symm⟩)
  constructor
  · -- k = 1: ZMod p
    constructor
    · rintro ⟨y, hy⟩
      have hyF : ((g.map (Int.castRingHom (ZMod p))).map ι).eval (ι y) = 0 := by
        rw [eval_map_apply_hom, Polynomial.IsRoot.def.mp hy, map_zero]
      rw [hgF_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hyF
      obtain ⟨q, hq, hq0⟩ := hyF
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq0
      refine ⟨r, hr, hπ_inj _ (hσ_mem r hr) r hr ?_⟩
      rw [hπ_σ, ← hq0, ← map_pow, ZMod.pow_card]
    · rintro ⟨r, hr, hfix⟩
      have hpow : (π r) ^ Fintype.card (ZMod p) = π r := by
        rw [ZMod.card p, ← hπ_σ, hfix]
      obtain ⟨y, hy⟩ := (pow_card_eq_self_iff_mem_range ι (π r)).mp hpow
      refine ⟨y, ?_⟩
      rw [Polynomial.IsRoot.def]
      apply ι.injective
      rw [map_zero, ← eval_map_apply_hom, hy, hgF_prod, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C (π r), Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩)
  · -- k = 2: GaloisField p 2
    let K := GaloisField p 2
    let L := AlgebraicClosure F
    let jF : F →+* L := algebraMap F L
    letI : Algebra (ZMod p) L := RingHom.toAlgebra (jF.comp ι)
    haveI : Fintype K := Fintype.ofFinite K
    haveI : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
    let jK_alg : K →ₐ[ZMod p] L := IsAlgClosed.lift (R := ZMod p) (S := K) (M := L)
    let jK : K →+* L := jK_alg.toRingHom
    have hcardK : Fintype.card K = p ^ 2 := by
      have h := GaloisField.card (p := p) (n := 2) (by decide)
      rwa [Nat.card_eq_fintype_card] at h
    have hgL_prod : (g.map (Int.castRingHom K)).map jK =
        (R₀.map (fun r => X - C (jF (π r)))).prod := by
      have h1 := congrArg (Polynomial.map jF) hgF_prod
      rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map] at h1
      rw [Polynomial.map_map,
        show jK.comp (Int.castRingHom K) = (jF.comp ι).comp (Int.castRingHom (ZMod p)) from
          RingHom.ext_int _ _]
      simpa only [Function.comp_apply, Polynomial.map_sub, map_X, map_C] using h1
    constructor
    · rintro ⟨y, hy⟩
      have hyL : ((g.map (Int.castRingHom K)).map jK).eval (jK y) = 0 := by
        rw [eval_map_apply_hom, Polynomial.IsRoot.def.mp hy, map_zero]
      rw [hgL_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hyL
      obtain ⟨q, hq, hq0⟩ := hyL
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq0
      have hpowL : (jF (π r)) ^ (p ^ 2) = jF (π r) := by
        rw [← hcardK, ← hq0]
        exact (pow_card_eq_self_iff_mem_range jK (jK y)).mpr ⟨y, rfl⟩
      have hpowF : (π r) ^ (p ^ 2) = π r := jF.injective (by simpa [map_pow] using hpowL)
      exact ⟨r, hr, hπ_inj _ (hσ2_mem r hr) r hr ((hπ_σ2 r).trans hpowF)⟩
    · rintro ⟨r, hr, hfix⟩
      have hpowL : (jF (π r)) ^ Fintype.card K = jF (π r) := by
        rw [hcardK, ← map_pow, ← hπ_σ2, hfix]
      obtain ⟨y, hy⟩ := (pow_card_eq_self_iff_mem_range jK (jF (π r))).mp hpowL
      refine ⟨y, ?_⟩
      rw [Polynomial.IsRoot.def]
      apply jK.injective
      rw [map_zero, ← eval_map_apply_hom, hy, hgL_prod, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero
        (Multiset.mem_map.mpr ⟨X - C (jF (π r)), Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩)

/-- **Core Frobenius-to-root-existence bridge (Corollary 11.5)**:
Let `E / ℚ` be a finite Galois number field, `σ : E ≃ₐ[ℚ] E`, and `g ∈ ℤ[X]` a monic polynomial
splitting in `E`. Then there exist pure propositions `P₁, P₂ : Prop` (depending ONLY on
`(E, σ, g)`, completely independent of `p`) such that for EVERY prime `p` at which
`g mod p` is separable and `frobClass E p = ConjClasses.mk σ`:
1. `g mod p` has a root in `ZMod p` iff `P₁`, and
2. `g mod p` has a root in `GaloisField p 2` iff `P₂`. -/
private lemma arithFrob_monic_has_root_iff
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (σ : E ≃ₐ[ℚ] E) (g : ℤ[X]) (hg : g.Monic) (hsplit : (g.map (Int.castRingHom E)).Splits) :
    ∃ P₁ P₂ : Prop, ∀ (p : ℕ) [Fact p.Prime],
      (g.map (Int.castRingHom (ZMod p))).Separable →
      frobClass E p = ConjClasses.mk σ →
      ((∃ y : ZMod p, (g.map (Int.castRingHom (ZMod p))).IsRoot y) ↔ P₁) ∧
      ((∃ y : GaloisField p 2, (g.map (Int.castRingHom (GaloisField p 2))).IsRoot y) ↔ P₂) := by
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ E (NumberField.RingOfIntegers E)
  haveI : SMulCommClass (E ≃ₐ[ℚ] E) ℤ (NumberField.RingOfIntegers E) := by
    refine ⟨fun τ z x => ?_⟩
    change (galRestrict ℤ ℚ E (NumberField.RingOfIntegers E) τ) (z • x) =
      z • (galRestrict ℤ ℚ E (NumberField.RingOfIntegers E) τ) x
    exact map_zsmul _ z x
  set gE : E[X] := g.map (Int.castRingHom E)
  have hgE_monic : gE.Monic := hg.map (Int.castRingHom E)
  have hgE_prod : gE = (gE.roots.map (fun r => X - C r)).prod :=
    hsplit.eq_prod_roots_of_monic hgE_monic
  have hroot_int : ∀ r ∈ gE.roots, IsIntegral ℤ r := fun r hr => by
    have hrt : gE.IsRoot r := (Polynomial.mem_roots hgE_monic.ne_zero).mp hr
    refine ⟨g, hg, ?_⟩
    have hcast : algebraMap ℤ E = Int.castRingHom E := RingHom.ext_int _ _
    rw [hcast, Polynomial.eval₂_eq_eval_map]
    exact hrt
  set R₀ : Multiset (NumberField.RingOfIntegers E) := gE.roots.pmap (fun r hr => ⟨r, hr⟩) hroot_int
  have hgO_prod : g.map (algebraMap ℤ (NumberField.RingOfIntegers E)) =
      (R₀.map (fun r => X - C r)).prod := by
    have hinj : Function.Injective (algebraMap (NumberField.RingOfIntegers E) E) :=
      FaithfulSMul.algebraMap_injective _ _
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_map,
      show (algebraMap (NumberField.RingOfIntegers E) E).comp
        (algebraMap ℤ (NumberField.RingOfIntegers E)) = Int.castRingHom E from RingHom.ext_int _ _,
      Polynomial.map_multiset_prod, Multiset.map_map]
    have hpmap : R₀.map ((Polynomial.map (algebraMap (NumberField.RingOfIntegers E) E)) ∘
        fun r => X - C r) = gE.roots.map (fun r => X - C r) := by
      dsimp only [R₀]
      rw [Multiset.map_pmap]
      simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
      change Multiset.pmap (fun a (_ : IsIntegral ℤ a) => X - C a) gE.roots hroot_int = _
      exact Multiset.pmap_eq_map _ _ _ _
    rw [hpmap]
    exact hgE_prod
  have hσ_mem : ∀ r ∈ R₀, σ • r ∈ R₀ := by
    intro r hr
    set τ : NumberField.RingOfIntegers E ≃ₐ[ℤ] NumberField.RingOfIntegers E :=
      MulSemiringAction.toAlgEquiv ℤ (NumberField.RingOfIntegers E) σ
    have hroot : (g.map (algebraMap ℤ (NumberField.RingOfIntegers E))).eval r = 0 := by
      rw [hgO_prod, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero
        (Multiset.mem_map.mpr ⟨X - C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩)
    have hroot_σ : (g.map (algebraMap ℤ (NumberField.RingOfIntegers E))).eval (σ • r) = 0 := by
      have h1 := congrArg τ hroot
      rw [map_zero, Polynomial.eval_map] at h1
      have h2 := Polynomial.hom_eval₂ g (algebraMap ℤ (NumberField.RingOfIntegers E)) τ.toRingHom r
      have hcomp : τ.toRingHom.comp (algebraMap ℤ (NumberField.RingOfIntegers E)) =
          algebraMap ℤ (NumberField.RingOfIntegers E) := RingHom.ext_int _ _
      rw [hcomp] at h2
      change (g.map (algebraMap ℤ (NumberField.RingOfIntegers E))).eval (τ.toRingHom r) = 0
      rw [Polynomial.eval_map]
      exact h2.symm.trans h1
    rw [hgO_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot_σ
    obtain ⟨q, hq, hq0⟩ := hroot_σ
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hq
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq0
    exact hq0 ▸ ht
  refine ⟨∃ r ∈ R₀, σ • r = r, ∃ r ∈ R₀, σ • (σ • r) = r, fun p _ hsep hfrob => ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨Q, hQ_pr, hQ_over, hQ_fin, hFrobQ⟩ :=
    exists_prime_arithFrob_of_frobClass_eq_mk E hp hfrob
  haveI : Q.IsPrime := hQ_pr
  haveI : Finite (NumberField.RingOfIntegers E ⧸ Q) := hQ_fin
  haveI : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (Finite.isField_of_domain (NumberField.RingOfIntegers E ⧸ Q))
  let instF : Field (NumberField.RingOfIntegers E ⧸ Q) := Ideal.Quotient.field Q
  have hQ_under : Q.under ℤ = Ideal.span {(p : ℤ)} := hQ_over.over.symm
  have hcard_under : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hQ_under, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hCharF : @CharP (NumberField.RingOfIntegers E ⧸ Q) instF.toAddMonoidWithOne p := by
    have hp0 : @Nat.cast (NumberField.RingOfIntegers E ⧸ Q) instF.toNatCast p = 0 := by
      have hpQ : algebraMap ℤ (NumberField.RingOfIntegers E) (p : ℤ) ∈ Q := by
        change (p : ℤ) ∈ Q.under ℤ
        rw [hQ_under]; exact Ideal.subset_span rfl
      have hmk : Ideal.Quotient.mk Q (algebraMap ℤ (NumberField.RingOfIntegers E) (p : ℤ)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hpQ
      simpa using hmk
    exact (@CharP.charP_iff_prime_eq_zero _ instF.toNonAssocSemiring _ p hp).mpr hp0
  have hπ_σ : ∀ x : NumberField.RingOfIntegers E,
      Ideal.Quotient.mk Q (σ • x) =
        @HPow.hPow _ ℕ _ (@instHPow _ ℕ (@NPow.toPow _ (@Monoid.toNPow _ instF.toMonoid)))
          (Ideal.Quotient.mk Q x) p := fun x => by
    have h := hFrobQ.mk_apply x
    rw [hcard_under] at h
    exact h
  have hgF_prod : @Polynomial.map ℤ (NumberField.RingOfIntegers E ⧸ Q) _ instF.toSemiring
      (@Int.castRingHom _ instF.toNonAssocRing) g =
      (R₀.map (fun r => @X _ instF.toSemiring - @C _ instF.toSemiring (Ideal.Quotient.mk Q r))).prod := by
    have h1 := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) hgO_prod
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map] at h1
    have hcomp : (Ideal.Quotient.mk Q).comp (algebraMap ℤ (NumberField.RingOfIntegers E)) =
        Int.castRingHom (NumberField.RingOfIntegers E ⧸ Q) := RingHom.ext_int _ _
    rw [hcomp] at h1
    simpa only [Function.comp_apply, Polynomial.map_sub, map_X, map_C] using h1
  exact @arithFrob_field_step (NumberField.RingOfIntegers E) (NumberField.RingOfIntegers E ⧸ Q)
    _ instF p _ hCharF (Ideal.Quotient.mk Q) (fun x => σ • x) R₀ g hσ_mem hπ_σ hgF_prod hsep

/-- Monic integer polynomial whose roots in `𝔽_{p^2}` detect whether `α / β` (the root ratio
of `X^2 - P X + Q`) is a `2^j`-th power in `𝔽_{p^2}ˣ`. -/
private noncomputable def quadRatioPoly (P Q : ℤ) (j : ℕ) : ℤ[X] :=
  X ^ (2 * 2 ^ j) - C (Q ^ (2 ^ j - 1) * (P ^ 2 - 2 * Q)) * X ^ (2 ^ j) + C (Q ^ (2 ^ (j + 1)))

private lemma quadRatioPoly_monic (P Q : ℤ) (j : ℕ) : (quadRatioPoly P Q j).Monic := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hdeg_hi : ((X : ℤ[X]) ^ (2 * 2 ^ j)).degree = (2 * 2 ^ j : ℕ) := degree_X_pow _
  have hdeg_lo : (-C (Q ^ (2 ^ j - 1) * (P ^ 2 - 2 * Q)) * X ^ (2 ^ j) + C (Q ^ (2 ^ (j + 1))) : ℤ[X]).degree <
      (2 * 2 ^ j : ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by
      exact_mod_cast (show 0 < 2 * 2 ^ j by omega))))
    rw [neg_mul, degree_neg]
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le (2 ^ j) _) ?_
    exact_mod_cast (show 2 ^ j < 2 * 2 ^ j by omega)
  have hrearr : quadRatioPoly P Q j =
      X ^ (2 * 2 ^ j) + (-C (Q ^ (2 ^ j - 1) * (P ^ 2 - 2 * Q)) * X ^ (2 ^ j) + C (Q ^ (2 ^ (j + 1)))) := by
    dsimp only [quadRatioPoly]; ring
  rw [hrearr]
  exact (monic_X_pow (2 * 2 ^ j)).add_of_left (hdeg_hi.symm ▸ hdeg_lo)

private lemma quadRatioPoly_map_eq {K : Type*} [Field K] {P Q : ℤ} {α β : K}
    (hsum : α + β = (P : K)) (hprod : α * β = (Q : K)) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (j : ℕ) :
    (quadRatioPoly P Q j).map (Int.castRingHom K) =
      (X ^ (2 ^ j) - C ((Q : K) ^ (2 ^ j) * (α / β))) *
      (X ^ (2 ^ j) - C ((Q : K) ^ (2 ^ j) * (β / α))) := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hq_add : (Q : K) ^ (2 ^ j) * (α / β) + (Q : K) ^ (2 ^ j) * (β / α) =
      (Q : K) ^ (2 ^ j - 1) * ((P : K) ^ 2 - 2 * (Q : K)) := by
    have hsplit : (Q : K) ^ (2 ^ j) = (Q : K) ^ (2 ^ j - 1) * (Q : K) := by
      rw [← pow_succ, Nat.sub_add_cancel h1]
    rw [hsplit, mul_assoc, mul_assoc, ← mul_add]
    congr 1
    rw [← hprod, ← hsum]
    field_simp [hα0, hβ0]
    ring
  have hq_mul : ((Q : K) ^ (2 ^ j) * (α / β)) * ((Q : K) ^ (2 ^ j) * (β / α)) =
      (Q : K) ^ (2 ^ (j + 1)) := by
    have hcancel : (α / β) * (β / α) = 1 := by field_simp [hα0, hβ0]
    calc ((Q : K) ^ (2 ^ j) * (α / β)) * ((Q : K) ^ (2 ^ j) * (β / α))
        = ((Q : K) ^ (2 ^ j) * (Q : K) ^ (2 ^ j)) * ((α / β) * (β / α)) := by ring
      _ = (Q : K) ^ (2 ^ j + 2 ^ j) * 1 := by rw [← pow_add, hcancel]
      _ = (Q : K) ^ (2 ^ (j + 1)) := by rw [mul_one, pow_succ]; ring_nf
  set u₁ : K := (Q : K) ^ (2 ^ j) * (α / β)
  set u₂ : K := (Q : K) ^ (2 ^ j) * (β / α)
  have hexp : (X : K[X]) ^ (2 * 2 ^ j) = X ^ (2 ^ j) * X ^ (2 ^ j) := by
    rw [← pow_add, two_mul]
  dsimp only [quadRatioPoly]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
    Int.cast_sub, Int.cast_ofNat]
  rw [hexp, ← hq_add, ← hq_mul]
  change X ^ 2 ^ j * X ^ 2 ^ j - C (u₁ + u₂) * X ^ 2 ^ j + C (u₁ * u₂) =
    (X ^ 2 ^ j - C u₁) * (X ^ 2 ^ j - C u₂)
  rw [map_add C u₁ u₂, map_mul C u₁ u₂]
  ring

private lemma quadRatioPoly_separable_and_root_iff {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {P Q : ℤ} (hP0 : (P : ZMod p) ≠ 0) (hQ0 : (Q : ZMod p) ≠ 0)
    (hΔ0 : (P ^ 2 - 4 * Q : ZMod p) ≠ 0) (j : ℕ) :
    ((quadRatioPoly P Q j).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (α β : GaloisField p 2), α + β = (P : GaloisField p 2) → α * β = (Q : GaloisField p 2) →
      ∃ hne : α / β ≠ 0,
        ((∃ y : GaloisField p 2, ((quadRatioPoly P Q j).map (Int.castRingHom (GaloisField p 2))).IsRoot y) ↔
          ∃ u : (GaloisField p 2)ˣ, u ^ (2 ^ j) = Units.mk0 (α / β) hne) := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p 2
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le; obtain ⟨k, rfl⟩ := hp_odd; omega
  have hPK0 : (P : K) ≠ 0 := fun h => hP0 (f.injective (by simpa using h))
  have hQK0 : (Q : K) ≠ 0 := fun h => hQ0 (f.injective (by simpa using h))
  have hΔZ0 : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0 := by simpa using hΔ0
  have hΔK0 : ((P ^ 2 - 4 * Q : ℤ) : K) ≠ 0 := by
    rw [← map_intCast f (P ^ 2 - 4 * Q)]
    exact (map_ne_zero_iff f f.injective).mpr hΔZ0
  have hδ_ex : ∃ δ : K, δ ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : K) := by
    haveI : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = p ^ 2 := by
      have h := GaloisField.card (p := p) (n := 2) (by decide)
      rwa [Nat.card_eq_fintype_card] at h
    have h2_dvd : 2 ∣ p + 1 := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨k + 1, by ring⟩
    have hq : 2 * ((p - 1) * ((p + 1) / 2)) = p ^ 2 - 1 := by
      calc 2 * ((p - 1) * ((p + 1) / 2)) = (p - 1) * (2 * ((p + 1) / 2)) := by ring
        _ = (p - 1) * (p + 1) := by rw [Nat.mul_div_cancel' h2_dvd]
        _ = p ^ 2 - 1 := Williams.Local.prod_neighbors hp.one_le
    have hpow1 : (((P ^ 2 - 4 * Q : ℤ) : K)) ^ ((p - 1) * ((p + 1) / 2)) = 1 := by
      rw [pow_mul, ← map_intCast f (P ^ 2 - 4 * Q),
        ← map_pow, ZMod.pow_card_sub_one_eq_one hΔZ0, map_one, one_pow]
    have hdvd1 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]) ∣ X ^ (p ^ 2 - 1) - 1 := by
      have h := (Commute.all ((X : K[X]) ^ 2) (C ((P ^ 2 - 4 * Q : ℤ) : K))).sub_dvd_pow_sub_pow
        ((p - 1) * ((p + 1) / 2))
      rw [← pow_mul, hq, ← C_pow, hpow1, map_one] at h; exact h
    have hp2ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hbig : (X : K[X]) ^ (p ^ 2) - X = (X ^ (p ^ 2 - 1) - 1) * X := by
      rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp2ge]
    have hbig_ne0 : (X ^ (p ^ 2) - X : K[X]) ≠ 0 := by
      simpa using (FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := K) (n := 2) (by decide) hp.one_lt)
    have hsplits : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]).Splits := by
      have hbs : (X ^ (p ^ 2) - X : K[X]).Splits := by
        simpa [Nat.card_eq_fintype_card, hcard] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
      exact hbs.of_dvd hbig_ne0 (by rw [hbig]; exact dvd_mul_of_dvd_left hdvd1 X)
    have hne0 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]) ≠ 0 :=
      (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
    obtain ⟨δ, hδ⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits
      (by rw [degree_eq_natDegree hne0, natDegree_X_pow_sub_C]; decide)
    exact ⟨δ, by simpa [sub_eq_zero] using hδ⟩
  have hsep_K : ((quadRatioPoly P Q j).map (Int.castRingHom K)).Separable := by
    obtain ⟨δ, hδ⟩ := hδ_ex
    let α : K := ((P : K) + δ) / 2
    let β : K := ((P : K) - δ) / 2
    have hsum : α + β = (P : K) := by dsimp [α, β]; rw [← add_div, div_eq_iff h2K]; ring
    have hprod : α * β = (Q : K) := by
      dsimp [α, β]; rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2K h2K)]
      have hΔK : (P : K) ^ 2 - 4 * (Q : K) = ((P ^ 2 - 4 * Q : ℤ) : K) := by push_cast; ring
      linear_combination hΔK - hδ
    have hα0 : α ≠ 0 := fun h => hQK0 (by rw [← hprod, h, zero_mul])
    have hβ0 : β ≠ 0 := fun h => hQK0 (by rw [← hprod, h, mul_zero])
    have hδ0 : δ ≠ 0 := fun h => hΔK0 (by rw [← hδ, h]; simp)
    rw [quadRatioPoly_map_eq hsum hprod hα0 hβ0 j]
    set u₁ : K := (Q : K) ^ (2 ^ j) * (α / β)
    set u₂ : K := (Q : K) ^ (2 ^ j) * (β / α)
    have hu₁0 : u₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hQK0) (div_ne_zero hα0 hβ0)
    have hu₂0 : u₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hQK0) (div_ne_zero hβ0 hα0)
    have h2jK : ((2 ^ j : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero j h2K
    have hs1 : (X ^ (2 ^ j) - C u₁ : K[X]).Separable := separable_X_pow_sub_C u₁ h2jK hu₁0
    have hs2 : (X ^ (2 ^ j) - C u₂ : K[X]).Separable := separable_X_pow_sub_C u₂ h2jK hu₂0
    have hu12 : u₁ ≠ u₂ := by
      intro heq
      have hrat : α / β = β / α := mul_left_cancel₀ (pow_ne_zero _ hQK0) heq
      have hsq : α ^ 2 = β ^ 2 := by
        have h1 : α * α = β * β := (div_eq_div_iff hβ0 hα0).mp hrat
        simpa only [sq] using h1
      have hfac : (α - β) * (α + β) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have : α - β = δ := by
          dsimp [α, β]; rw [← sub_div, show ((P : K) + δ) - ((P : K) - δ) = 2 * δ by ring,
            mul_div_cancel_left₀ _ h2K]
        exact hδ0 (this ▸ hsub)
      · exact hPK0 (hsum ▸ hadd)
    have hcop : IsCoprime (X ^ (2 ^ j) - C u₁ : K[X]) (X ^ (2 ^ j) - C u₂) := by
      refine ⟨C (u₂ - u₁)⁻¹, -C (u₂ - u₁)⁻¹, ?_⟩
      have hne : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hu12.symm
      calc C (u₂ - u₁)⁻¹ * (X ^ (2 ^ j) - C u₁) + -C (u₂ - u₁)⁻¹ * (X ^ (2 ^ j) - C u₂)
          = C (u₂ - u₁)⁻¹ * C (u₂ - u₁) := by rw [map_sub]; ring
        _ = C ((u₂ - u₁)⁻¹ * (u₂ - u₁)) := (map_mul C _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
    exact hs1.mul hs2 hcop
  refine ⟨?_, fun α β hsum hprod => ?_⟩
  · have hcomp : ((quadRatioPoly P Q j).map (Int.castRingHom (ZMod p))).map f =
        (quadRatioPoly P Q j).map (Int.castRingHom K) := by
      rw [Polynomial.map_map, show f.comp (Int.castRingHom (ZMod p)) = Int.castRingHom K from
        RingHom.ext_int _ _]
    exact (Polynomial.separable_map f).mp (hcomp.symm ▸ hsep_K)
  · have hα0 : α ≠ 0 := fun h => hQK0 (by rw [← hprod, h, zero_mul])
    have hβ0 : β ≠ 0 := fun h => hQK0 (by rw [← hprod, h, mul_zero])
    have hne : α / β ≠ 0 := div_ne_zero hα0 hβ0
    refine ⟨hne, ?_⟩
    rw [quadRatioPoly_map_eq hsum hprod hα0 hβ0 j]
    constructor
    · rintro ⟨y, hy⟩
      rw [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_sub, eval_pow, eval_X, eval_C, eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hy
      rcases hy with hy1 | hy2
      · have hy0 : y ≠ 0 := fun h0 => by
          rw [h0, zero_pow (pow_ne_zero j (by decide))] at hy1
          exact (mul_ne_zero (pow_ne_zero _ hQK0) hne) hy1.symm
        refine ⟨Units.mk0 (y / (Q : K)) (div_ne_zero hy0 hQK0), ?_⟩
        ext
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, hy1,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hQK0)]
      · have hy0 : y ≠ 0 := fun h0 => by
          rw [h0, zero_pow (pow_ne_zero j (by decide))] at hy2
          exact (mul_ne_zero (pow_ne_zero _ hQK0) (div_ne_zero hβ0 hα0)) hy2.symm
        refine ⟨Units.mk0 ((Q : K) / y) (div_ne_zero hQK0 hy0), ?_⟩
        ext
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, hy2]
        field_simp [hQK0, hα0, hβ0]
    · rintro ⟨u, hu⟩
      have hu_val : (u : K) ^ (2 ^ j) = α / β := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hu
      refine ⟨(Q : K) * (u : K), ?_⟩
      rw [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
        mul_pow, hu_val, sub_self, zero_mul]

/-- In two finite cyclic groups of orders `2^b * s₁` and `2^b * s₂` (`s₁, s₂` odd), if two
elements admit `2^j`-th roots for the exact same `j ≤ b`, they share the same `v_2(orderOf ·)`. -/
private lemma v2_orderOf_eq_of_two_pow_roots_iff
    {G₁ G₂ : Type*} [CommGroup G₁] [Fintype G₁] [IsCyclic G₁]
    [CommGroup G₂] [Fintype G₂] [IsCyclic G₂]
    {b s₁ s₂ : ℕ} (hs₁ : Odd s₁) (hs₂ : Odd s₂)
    (hc₁ : Fintype.card G₁ = 2 ^ b * s₁) (hc₂ : Fintype.card G₂ = 2 ^ b * s₂)
    (x₁ : G₁) (x₂ : G₂)
    (hiff : ∀ j ≤ b, (∃ u : G₁, u ^ (2 ^ j) = x₁) ↔ (∃ u : G₂, u ^ (2 ^ j) = x₂)) :
    (orderOf x₁).factorization 2 = (orderOf x₂).factorization 2 := by
  have hle : ∀ j ≤ b,
      (orderOf x₁).factorization 2 ≤ b - j ↔ (orderOf x₂).factorization 2 ≤ b - j := fun j hj => by
    rw [← cyclic_two_pow_root_iff_order_v2 hs₁ hc₁ x₁ hj,
      ← cyclic_two_pow_root_iff_order_v2 hs₂ hc₂ x₂ hj]
    exact hiff j hj
  have hv₁ : (orderOf x₁).factorization 2 ≤ b := by
    have h0 := (cyclic_two_pow_root_iff_order_v2 hs₁ hc₁ x₁ (Nat.zero_le b)).mp ⟨x₁, by simp⟩
    simpa using h0
  have hv₂ : (orderOf x₂).factorization 2 ≤ b := by
    have h0 := (cyclic_two_pow_root_iff_order_v2 hs₂ hc₂ x₂ (Nat.zero_le b)).mp ⟨x₂, by simp⟩
    simpa using h0
  have h12 : (orderOf x₂).factorization 2 ≤ (orderOf x₁).factorization 2 := by
    have h := (hle (b - (orderOf x₁).factorization 2) (Nat.sub_le _ _)).mp (by omega)
    omega
  have h21 : (orderOf x₁).factorization 2 ≤ (orderOf x₂).factorization 2 := by
    have h := (hle (b - (orderOf x₂).factorization 2) (Nat.sub_le _ _)).mpr (by omega)
    omega
  omega

/-- Standalone per-base strong probable prime (Miller--Rabin) verification from a shared Frobenius
conjugacy class in an abstract finite Galois number field `E / ℚ`. -/
private lemma strong_linear_of_frob_class
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (σ : E ≃ₐ[ℚ] E)
    {n b_lin : ℕ} {ab : ℤ} (hfull : IsFullWilliams n)
    (hodd : ∀ p ∈ n.primeFactors, Odd p)
    (hv2_p : ∀ p ∈ n.primeFactors, (p - 1).factorization 2 = b_lin)
    (hfrob : ∀ p ∈ n.primeFactors, frobClass E p = ConjClasses.mk σ)
    (hcop_ab : ∀ p ∈ n.primeFactors, (ab : ZMod p) ≠ 0)
    (hsplit : ∀ j ≤ b_lin, (((X ^ (2 ^ j) - C ab : ℤ[X])).map (Int.castRingHom E)).Splits) :
    let b := (n - 1).factorization 2
    let s := (n - 1) / 2 ^ b
    Odd s ∧ n - 1 = 2 ^ b * s ∧
      ∃ j ≤ b,
        (j = 0 ∧ (n : ℤ) ∣ ab ^ s - 1) ∨
        (1 ≤ j ∧ (n : ℤ) ∣ ab ^ (2 ^ (j - 1) * s) + 1) := by
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hfull.1.2.2.1
  have hroot_lin : ∀ j ≤ b_lin, ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      letI : Fact p₀.Prime := ⟨Nat.prime_of_mem_primeFactors hp₀⟩
      (∃ u : (ZMod p)ˣ, u ^ (2 ^ j) = Units.mk0 (ab : ZMod p) (hcop_ab p hp)) ↔
      (∃ u : (ZMod p₀)ˣ, u ^ (2 ^ j) = Units.mk0 (ab : ZMod p₀) (hcop_ab p₀ hp₀)) := by
    intro j hj p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    haveI : Fact p₀.Prime := ⟨Nat.prime_of_mem_primeFactors hp₀⟩
    let g : ℤ[X] := X ^ (2 ^ j) - C ab
    have hg_monic : g.Monic := monic_X_pow_sub_C ab (pow_ne_zero j (by decide))
    obtain ⟨P₁, _, hP₁⟩ := arithFrob_monic_has_root_iff E σ g hg_monic (hsplit j hj)
    have hsep_at : ∀ (q : ℕ) (hq : q ∈ n.primeFactors),
        letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        (g.map (Int.castRingHom (ZMod q))).Separable := fun q hq => by
      haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have h2q : ((2 ^ j : ℕ) : ZMod q) ≠ 0 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        refine pow_ne_zero j (fun h2 => ?_)
        have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
        have := Nat.le_of_dvd (by decide) hd
        have := (Nat.prime_of_mem_primeFactors hq).two_le
        obtain ⟨k, hk⟩ := hodd q hq; omega
      have hmap : g.map (Int.castRingHom (ZMod q)) = X ^ (2 ^ j) - C (ab : ZMod q) := by
        dsimp only [g]; simp
      rw [hmap]
      exact separable_X_pow_sub_C (ab : ZMod q) h2q (hcop_ab q hq)
    have hiff_root : (∃ y : ZMod p, (g.map (Int.castRingHom (ZMod p))).IsRoot y) ↔
        (∃ y : ZMod p₀, (g.map (Int.castRingHom (ZMod p₀))).IsRoot y) :=
      ((hP₁ p (hsep_at p hp) (hfrob p hp)).1).trans ((hP₁ p₀ (hsep_at p₀ hp₀) (hfrob p₀ hp₀)).1).symm
    have hunit_iff : ∀ (q : ℕ) (hq : q ∈ n.primeFactors),
        letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        (∃ u : (ZMod q)ˣ, u ^ (2 ^ j) = Units.mk0 (ab : ZMod q) (hcop_ab q hq)) ↔
        (∃ y : ZMod q, (g.map (Int.castRingHom (ZMod q))).IsRoot y) := fun q hq => by
      haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have hmap : g.map (Int.castRingHom (ZMod q)) = X ^ (2 ^ j) - C (ab : ZMod q) := by
        dsimp only [g]; simp
      rw [hmap]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨(u : ZMod q), ?_⟩
        rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
        simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hu
      · rintro ⟨y, hy⟩
        rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
        have hy0 : y ≠ 0 := fun h0 => by
          rw [h0, zero_pow (pow_ne_zero j (by decide))] at hy; exact hcop_ab q hq hy.symm
        refine ⟨Units.mk0 y hy0, ?_⟩
        ext; simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hy
    exact (hunit_iff p hp).trans (hiff_root.trans (hunit_iff p₀ hp₀).symm)
  have hv2_common : ∀ p ∈ n.primeFactors,
      (orderOf (ab : ZMod p)).factorization 2 = (orderOf (ab : ZMod p₀)).factorization 2 := by
    intro p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    haveI : Fact p₀.Prime := ⟨Nat.prime_of_mem_primeFactors hp₀⟩
    have hcard_u : ∀ (q : ℕ) (hq : q ∈ n.primeFactors),
        letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        ∃ sq : ℕ, Odd sq ∧ Fintype.card (ZMod q)ˣ = 2 ^ b_lin * sq := fun q hq => by
      haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hvq := hv2_p q hq
      have h2b : 2 ^ b_lin ∣ q - 1 := hvq ▸ Nat.ordProj_dvd (q - 1) 2
      refine ⟨(q - 1) / 2 ^ b_lin, ?_, ?_⟩
      · rw [Nat.odd_iff]
        by_contra h2
        have h2d : 2 ∣ (q - 1) / 2 ^ b_lin := by omega
        have h2b1 : 2 ^ (b_lin + 1) ∣ q - 1 := by
          rw [← Nat.mul_div_cancel' h2b, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ b_lin) h2d
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hqp.two_le; omega)).mp h2b1
        omega
      · rw [ZMod.card_units_eq_totient, Nat.totient_prime hqp, Nat.mul_div_cancel' h2b]
    obtain ⟨sp, hsp, hcp⟩ := hcard_u p hp
    obtain ⟨sp₀, hsp₀, hcp₀⟩ := hcard_u p₀ hp₀
    have hord_u := v2_orderOf_eq_of_two_pow_roots_iff hsp hsp₀ hcp hcp₀
      (Units.mk0 (ab : ZMod p) (hcop_ab p hp)) (Units.mk0 (ab : ZMod p₀) (hcop_ab p₀ hp₀))
      (fun j hj => hroot_lin j hj p hp)
    simpa only [← orderOf_units, Units.val_mk0] using hord_u
  obtain ⟨hs_odd, hmul, hj_le, hpass⟩ := strong_linear_of_common_v2 hfull hcop_ab hv2_common
  exact ⟨hs_odd, hmul, _, hj_le, hpass⟩

/-- Standalone per-quadratic strong Lucas verification from a shared Frobenius conjugacy class in
an abstract finite Galois number field `E / ℚ`. -/
private lemma strong_lucas_of_frob_class
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (σ : E ≃ₐ[ℚ] E)
    {n e : ℕ} {P Q : ℤ} (hfull : IsFullWilliams n)
    (hodd : ∀ p ∈ n.primeFactors, Odd p)
    (hv2_sq : ∀ p ∈ n.primeFactors, (p ^ 2 - 1).factorization 2 = e)
    (hfrob : ∀ p ∈ n.primeFactors, frobClass E p = ConjClasses.mk σ)
    (hcop_QΔ : ∀ p ∈ n.primeFactors, (Q : ZMod p) ≠ 0 ∧ (P ^ 2 - 4 * Q : ZMod p) ≠ 0)
    (hcop_P : P ≠ 0 → ∀ p ∈ n.primeFactors, (P : ZMod p) ≠ 0)
    (hsplit_Δ : (((X ^ 2 - C (P ^ 2 - 4 * Q) : ℤ[X])).map (Int.castRingHom E)).Splits)
    (hsplit_ratio : P ≠ 0 → ∀ j ≤ e, ((quadRatioPoly P Q j).map (Int.castRingHom E)).Splits) :
    ∃ ε_q : ℤ, (ε_q = 1 ∨ ε_q = -1) ∧
      jacobiSym (P ^ 2 - 4 * Q) n = ε_q ∧
      let M : ℕ := ((n : ℤ) - ε_q).natAbs
      let b := M.factorization 2
      let s := M / 2 ^ b
      Odd s ∧ M = 2 ^ b * s ∧
      ∃ j : ℕ,
        (j = 0 ∧ (n : ℤ) ∣ lucasU P Q s) ∨
        (1 ≤ j ∧ (n : ℤ) ∣ lucasV P Q (2 ^ (j - 1) * s)) := by
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hfull.1.2.2.1
  set ε_q : ℤ := jacobiSym (P ^ 2 - 4 * Q) p₀
  have hε_q : ε_q = 1 ∨ ε_q = -1 := by
    haveI : Fact p₀.Prime := ⟨Nat.prime_of_mem_primeFactors hp₀⟩
    have hne : jacobiSym (P ^ 2 - 4 * Q) p₀ ≠ 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      intro h0
      have hΔ0 : ((P ^ 2 - 4 * Q : ℤ) : ZMod p₀) = 0 := (legendreSym.eq_zero_iff p₀ _).mp h0
      exact (hcop_QΔ p₀ hp₀).2 (by simpa using hΔ0)
    rcases jacobiSym.trichotomy (P ^ 2 - 4 * Q) p₀ with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  have hJ_common : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = ε_q := by
    intro p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    haveI : Fact p₀.Prime := ⟨Nat.prime_of_mem_primeFactors hp₀⟩
    let gΔ : ℤ[X] := X ^ 2 - C (P ^ 2 - 4 * Q)
    have hgΔ_monic : gΔ.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
    obtain ⟨P₁, _, hP₁⟩ := arithFrob_monic_has_root_iff E σ gΔ hgΔ_monic hsplit_Δ
    have hsep_Δ : ∀ (q : ℕ) (hq : q ∈ n.primeFactors),
        letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        (gΔ.map (Int.castRingHom (ZMod q))).Separable := fun q hq => by
      haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      have h2q : ((2 : ℕ) : ZMod q) ≠ 0 := fun h2 => by
        have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
        have := Nat.le_of_dvd (by decide) hd
        have := (Nat.prime_of_mem_primeFactors hq).two_le
        obtain ⟨k, hk⟩ := hodd q hq; omega
      have hmap : gΔ.map (Int.castRingHom (ZMod q)) = X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : ZMod q) := by
        dsimp only [gΔ]; rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom]
      rw [hmap]
      exact separable_X_pow_sub_C _ h2q (by simpa using (hcop_QΔ q hq).2)
    have hsq_iff : IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ↔ IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p₀) := by
      have hrt : ∀ (q : ℕ) (hq : q ∈ n.primeFactors),
          letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
          IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod q) ↔
          (∃ y : ZMod q, (gΔ.map (Int.castRingHom (ZMod q))).IsRoot y) := fun q hq => by
        haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        have hmap : gΔ.map (Int.castRingHom (ZMod q)) = X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : ZMod q) := by
          dsimp only [gΔ]; rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom]
        rw [hmap]
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨y, by rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sq, ← hy, sub_self]⟩
        · rintro ⟨y, hy⟩
          rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
          exact ⟨y, by rw [← sq, hy]⟩
      exact (hrt p hp).trans (((hP₁ p (hsep_Δ p hp) (hfrob p hp)).1).trans
        (((hP₁ p₀ (hsep_Δ p₀ hp₀) (hfrob p₀ hp₀)).1).symm.trans (hrt p₀ hp₀).symm))
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    have hΔp0 : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0 := by simpa using (hcop_QΔ p hp).2
    have hΔp₀0 : ((P ^ 2 - 4 * Q : ℤ) : ZMod p₀) ≠ 0 := by simpa using (hcop_QΔ p₀ hp₀).2
    rcases hε_q with h1 | hm1
    · rw [h1]
      have hsq0 : IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p₀) :=
        (legendreSym.eq_one_iff p₀ hΔp₀0).mp (by rwa [jacobiSym.legendreSym.to_jacobiSym])
      exact (legendreSym.eq_one_iff p hΔp0).mpr (hsq_iff.mpr hsq0)
    · rw [hm1]
      have hnsq0 : ¬ IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p₀) :=
        (legendreSym.eq_neg_one_iff p₀).mp (by rwa [jacobiSym.legendreSym.to_jacobiSym])
      exact (legendreSym.eq_neg_one_iff p).mpr (fun h => hnsq0 (hsq_iff.mp h))
  have hj_common : ∃ j_q : ℕ, ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ α β : GaloisField p 2, α + β = (P : GaloisField p 2) → α * β = (Q : GaloisField p 2) →
        (orderOf (α / β)).factorization 2 = j_q := by
    by_cases hP0 : P = 0
    · refine ⟨1, fun p hp α β hsum hprod => ?_⟩
      haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have hQK0 : (Q : GaloisField p 2) ≠ 0 := fun h0 =>
        (hcop_QΔ p hp).1 ((algebraMap (ZMod p) (GaloisField p 2)).injective (by simpa using h0))
      have hβ0 : β ≠ 0 := fun h0 => hQK0 (by rw [← hprod, h0, mul_zero])
      have hrat : α / β = -1 := by
        rw [hP0, Int.cast_zero] at hsum
        rw [div_eq_iff hβ0]; linear_combination hsum
      have h2K : (2 : GaloisField p 2) ≠ 0 := fun h0 => by
        have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hd
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        obtain ⟨k, hk⟩ := hodd p hp; omega
      have hord2 : orderOf (-1 : GaloisField p 2) = 2 := by
        apply orderOf_eq_prime (by ring)
        intro h1; exact h2K (by linear_combination -h1)
      rw [hrat, hord2, Nat.prime_two.factorization_self]
    · have hP_nz := hcop_P hP0
      have hP2_ex : ∀ j ≤ e, ∃ P₂ : Prop, ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
          letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
          ∀ α β : GaloisField p 2, α + β = (P : GaloisField p 2) → α * β = (Q : GaloisField p 2) →
            ∃ hne : α / β ≠ 0,
              ((∃ u : (GaloisField p 2)ˣ, u ^ (2 ^ j) = Units.mk0 (α / β) hne) ↔ P₂) := by
        intro j hj
        obtain ⟨_, P₂, hP₂⟩ := arithFrob_monic_has_root_iff E σ (quadRatioPoly P Q j)
          (quadRatioPoly_monic P Q j) (hsplit_ratio hP0 j hj)
        refine ⟨P₂, fun p hp α β hsum hprod => ?_⟩
        haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        obtain ⟨hsep_j, hrt_j⟩ := quadRatioPoly_separable_and_root_iff (hodd p hp)
          (hP_nz p hp) (hcop_QΔ p hp).1 (hcop_QΔ p hp).2 j
        obtain ⟨hne, hiff_u⟩ := hrt_j α β hsum hprod
        exact ⟨hne, hiff_u.symm.trans (hP₂ p hsep_j (hfrob p hp)).2⟩
      haveI : Fact p₀.Prime := ⟨Nat.prime_of_mem_primeFactors hp₀⟩
      have hpair₀ : ∃ α₀ β₀ : GaloisField p₀ 2,
          α₀ + β₀ = (P : GaloisField p₀ 2) ∧ α₀ * β₀ = (Q : GaloisField p₀ 2) := by
        let K₀ := GaloisField p₀ 2
        let f₀ : ZMod p₀ →+* K₀ := algebraMap (ZMod p₀) K₀
        haveI : Fintype K₀ := Fintype.ofFinite K₀
        have hcard₀ : Fintype.card K₀ = p₀ ^ 2 := by
          have h := GaloisField.card (p := p₀) (n := 2) (by decide)
          rwa [Nat.card_eq_fintype_card] at h
        have hp₀_pr := Nat.prime_of_mem_primeFactors hp₀
        have hp₀_odd := hodd p₀ hp₀
        have h2_dvd : 2 ∣ p₀ + 1 := by obtain ⟨k, rfl⟩ := hp₀_odd; exact ⟨k + 1, by ring⟩
        have hq : 2 * ((p₀ - 1) * ((p₀ + 1) / 2)) = p₀ ^ 2 - 1 := by
          calc 2 * ((p₀ - 1) * ((p₀ + 1) / 2)) = (p₀ - 1) * (2 * ((p₀ + 1) / 2)) := by ring
            _ = (p₀ - 1) * (p₀ + 1) := by rw [Nat.mul_div_cancel' h2_dvd]
            _ = p₀ ^ 2 - 1 := Williams.Local.prod_neighbors hp₀_pr.one_le
        have hpow1 : (((P ^ 2 - 4 * Q : ℤ) : K₀)) ^ ((p₀ - 1) * ((p₀ + 1) / 2)) = 1 := by
          rw [pow_mul, ← map_intCast f₀ (P ^ 2 - 4 * Q),
            ← map_pow, ZMod.pow_card_sub_one_eq_one (by simpa using (hcop_QΔ p₀ hp₀).2), map_one, one_pow]
        have hdvd1 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K₀) : K₀[X]) ∣ X ^ (p₀ ^ 2 - 1) - 1 := by
          have h := (Commute.all ((X : K₀[X]) ^ 2) (C ((P ^ 2 - 4 * Q : ℤ) : K₀))).sub_dvd_pow_sub_pow
            ((p₀ - 1) * ((p₀ + 1) / 2))
          rw [← pow_mul, hq, ← C_pow, hpow1, map_one] at h; exact h
        have hp2ge : 1 ≤ p₀ ^ 2 := Nat.one_le_pow 2 p₀ hp₀_pr.pos
        have hbig : (X : K₀[X]) ^ (p₀ ^ 2) - X = (X ^ (p₀ ^ 2 - 1) - 1) * X := by
          rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp2ge]
        have hbig_ne0 : (X ^ (p₀ ^ 2) - X : K₀[X]) ≠ 0 := by
          simpa using (FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := K₀) (n := 2) (by decide) hp₀_pr.one_lt)
        have hsplits : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K₀) : K₀[X]).Splits := by
          have hbs : (X ^ (p₀ ^ 2) - X : K₀[X]).Splits := by
            simpa [Nat.card_eq_fintype_card, hcard₀] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K₀))
          exact hbs.of_dvd hbig_ne0 (by rw [hbig]; exact dvd_mul_of_dvd_left hdvd1 X)
        have hne0 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K₀) : K₀[X]) ≠ 0 :=
          (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
        obtain ⟨δ, hδ⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits
          (by rw [degree_eq_natDegree hne0, natDegree_X_pow_sub_C]; decide)
        have hδsq : δ ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : K₀) := by simpa [sub_eq_zero] using hδ
        have h2K₀ : (2 : K₀) ≠ 0 := fun h0 => by
          have hd : p₀ ∣ 2 := (CharP.cast_eq_zero_iff K₀ p₀ 2).mp (by simpa using h0)
          have := Nat.le_of_dvd (by decide) hd; have := hp₀_pr.two_le; obtain ⟨k, hk⟩ := hp₀_odd; omega
        refine ⟨((P : K₀) + δ) / 2, ((P : K₀) - δ) / 2, ?_, ?_⟩
        · rw [← add_div, div_eq_iff h2K₀]; ring
        · rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2K₀ h2K₀)]
          have hΔK : (P : K₀) ^ 2 - 4 * (Q : K₀) = ((P ^ 2 - 4 * Q : ℤ) : K₀) := by push_cast; ring
          linear_combination hΔK - hδsq
      obtain ⟨α₀, β₀, hsum₀, hprod₀⟩ := hpair₀
      refine ⟨(orderOf (α₀ / β₀)).factorization 2, fun p hp α β hsum hprod => ?_⟩
      haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have hcard_gf : ∀ (q : ℕ) (hq : q ∈ n.primeFactors),
          letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
          letI : Fintype (GaloisField q 2) := Fintype.ofFinite _
          ∃ sq : ℕ, Odd sq ∧ Fintype.card (GaloisField q 2)ˣ = 2 ^ e * sq := fun q hq => by
        haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
        letI : Fintype (GaloisField q 2) := Fintype.ofFinite _
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hvq := hv2_sq q hq
        have h2e : 2 ^ e ∣ q ^ 2 - 1 := hvq ▸ Nat.ordProj_dvd (q ^ 2 - 1) 2
        refine ⟨(q ^ 2 - 1) / 2 ^ e, ?_, ?_⟩
        · rw [Nat.odd_iff]
          by_contra h2
          have h2d : 2 ∣ (q ^ 2 - 1) / 2 ^ e := by omega
          have h2e1 : 2 ^ (e + 1) ∣ q ^ 2 - 1 := by
            rw [← Nat.mul_div_cancel' h2e, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ e) h2d
          have hq4 : 4 ≤ q ^ 2 := by nlinarith [hqp.two_le]
          have hq2_pos : 0 < q ^ 2 - 1 := by omega
          have := (Nat.prime_two.pow_dvd_iff_le_factorization hq2_pos.ne').mp h2e1
          omega
        · have hcard := GaloisField.card (p := q) (n := 2) (by decide)
          rw [Nat.card_eq_fintype_card] at hcard
          rw [Fintype.card_units, hcard, Nat.mul_div_cancel' h2e]
      letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
      letI : Fintype (GaloisField p₀ 2) := Fintype.ofFinite _
      obtain ⟨sp, hsp, hcp⟩ := hcard_gf p hp
      obtain ⟨sp₀, hsp₀, hcp₀⟩ := hcard_gf p₀ hp₀
      have hne_p : α / β ≠ 0 := ((hP2_ex 0 (Nat.zero_le e)).choose_spec p hp α β hsum hprod).1
      have hne_p₀ : α₀ / β₀ ≠ 0 := ((hP2_ex 0 (Nat.zero_le e)).choose_spec p₀ hp₀ α₀ β₀ hsum₀ hprod₀).1
      have hord_u := v2_orderOf_eq_of_two_pow_roots_iff hsp hsp₀ hcp hcp₀
        (Units.mk0 (α / β) hne_p) (Units.mk0 (α₀ / β₀) hne_p₀) (fun j hj => by
          have h1 := ((hP2_ex j hj).choose_spec p hp α β hsum hprod).2
          have h2 := ((hP2_ex j hj).choose_spec p₀ hp₀ α₀ β₀ hsum₀ hprod₀).2
          exact h1.trans h2.symm)
      simpa only [← orderOf_units, Units.val_mk0] using hord_u
  obtain ⟨j_q, hv2_q⟩ := hj_common
  obtain ⟨hJn, hs_odd, hmul, hpass⟩ :=
    strong_lucas_of_common_v2 hfull hε_q hcop_QΔ hJ_common hv2_q
  exact ⟨ε_q, hε_q, hJn, hs_odd, hmul, j_q, hpass⟩

/-- Splitting field of any polynomial over `ℚ` as an opaque finite Galois number field `E / ℚ`. -/
private lemma exists_galois_splittingField_rat (G : ℚ[X]) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E),
      (G.map (algebraMap ℚ E)).Splits := by
  let E := G.SplittingField
  let instA : Algebra ℚ E := Polynomial.SplittingField.instAlgebra G
  have hNorm : @Normal ℚ E _ _ instA :=
    @Normal.of_isSplittingField ℚ _ E _ instA G (Polynomial.IsSplittingField.splittingField G)
  have hSep : @Algebra.IsSeparable ℚ E _ _ instA := by
    letI := instA; infer_instance
  have hGal0 : @IsGalois ℚ _ E _ instA :=
    @IsGalois.mk ℚ _ E _ instA hSep hNorm
  have hNF : NumberField E := by
    letI := instA; exact NumberField.of_module_finite ℚ E
  have hEq : (DivisionRing.toRatAlgebra (R := E)) = instA := Subsingleton.elim _ _
  have hGal : @IsGalois ℚ _ E _ DivisionRing.toRatAlgebra := hEq.symm ▸ hGal0
  have hSp : (G.map (@algebraMap ℚ E _ _ DivisionRing.toRatAlgebra)).Splits := by
    rw [hEq]
    exact Polynomial.SplittingField.splits G
  exact ⟨E, inferInstance, hNF, hGal, hSp⟩

/-- **Corollary 11.5 (`cor_strong_frobenius_of_analytic`)**:
For any reduced progression `a₀ mod m₀`, any finite set `B_lin` of nonzero integer bases for
Miller--Rabin strong probable prime tests, any finite set `B_quad` of Lucas parameter pairs
`(P, Q)` with `Q ≠ 0` and `P^2 - 4 Q ≠ 0`, and any `ε > 0`, for all sufficiently large `T`,
there exist at least `T^(10 γ₀)` full Williams numbers `n ∈ [T^(1 - ε), T)` satisfying
`n ≡ p ≡ a₀ [MOD m₀]` for all `p ∣ n` that simultaneously pass:
1. the strong probable prime (Miller--Rabin) test to every base `a ∈ B_lin`, and
2. the strong Lucas probable prime test for every pair `(P, Q) ∈ B_quad`. -/
theorem cor_strong_frobenius_of_analytic (hA : AnalyticInputs)
    {m₀ a₀ : ℕ} (hm₀ : 0 < m₀) (hcop₀ : Nat.Coprime a₀ m₀)
    (B_lin : Finset ℤ) (hB_lin : ∀ a ∈ B_lin, a ≠ 0)
    (B_quad : Finset (ℤ × ℤ)) (hB_quad : ∀ pq ∈ B_quad, pq.2 ≠ 0 ∧ pq.1 ^ 2 - 4 * pq.2 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ (10 * gamma0) ≤
        (((Finset.range (⌊T⌋₊ + 1)).filter (fun n =>
          IsFullWilliams n ∧ T ^ (1 - ε) ≤ (n : ℝ) ∧ (n : ℝ) < T ∧
          n ≡ a₀ [MOD m₀] ∧ (∀ p ∈ n.primeFactors, p ≡ a₀ [MOD m₀]) ∧
          (∀ a ∈ B_lin,
            let b := (n - 1).factorization 2
            let s := (n - 1) / 2 ^ b
            Odd s ∧ n - 1 = 2 ^ b * s ∧
            ∃ j ≤ b,
              (j = 0 ∧ (n : ℤ) ∣ a ^ s - 1) ∨
              (1 ≤ j ∧ (n : ℤ) ∣ a ^ (2 ^ (j - 1) * s) + 1)) ∧
          (∀ pq ∈ B_quad,
            ∃ ε_q : ℤ, (ε_q = 1 ∨ ε_q = -1) ∧
              jacobiSym (pq.1 ^ 2 - 4 * pq.2) n = ε_q ∧
              let M : ℕ := ((n : ℤ) - ε_q).natAbs
              let b := M.factorization 2
              let s := M / 2 ^ b
              Odd s ∧ M = 2 ^ b * s ∧
              ∃ j : ℕ,
                (j = 0 ∧ (n : ℤ) ∣ lucasU pq.1 pq.2 s) ∨
                (1 ≤ j ∧ (n : ℤ) ∣ lucasV pq.1 pq.2 (2 ^ (j - 1) * s))))).card : ℝ) := by
  obtain ⟨m, a, b_lin, e, hm_pos, hm₀_m, ha_cop, ha_m₀, _, _, _, hv2_prog⟩ :=
    refine_prog_fixing_v2 hm₀ hcop₀
  let f_lin : ℤ → ℤ[X] := fun b => ∏ j ∈ Finset.range (b_lin + 1), (X ^ (2 ^ j) - C b)
  let f_quad : ℤ × ℤ → ℤ[X] := fun pq =>
    (X ^ 2 - C (pq.1 ^ 2 - 4 * pq.2)) *
      (if pq.1 = 0 then 1 else ∏ j ∈ Finset.range (e + 1), quadRatioPoly pq.1 pq.2 j)
  let G_lin : ℤ[X] := ∏ b ∈ B_lin, f_lin b
  let G_quad : ℤ[X] := ∏ pq ∈ B_quad, f_quad pq
  let G_Z : ℤ[X] := G_lin * G_quad
  have hG_Z_monic : G_Z.Monic :=
    (Polynomial.monic_prod_of_monic _ _ fun b _ =>
      Polynomial.monic_prod_of_monic _ _ fun j _ =>
        monic_X_pow_sub_C b (pow_ne_zero j (by decide))).mul
    (Polynomial.monic_prod_of_monic _ _ fun pq _ => by
      dsimp only [f_quad]
      refine (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).mul ?_
      split_ifs
      · exact Polynomial.monic_one
      · exact Polynomial.monic_prod_of_monic _ _ fun j _ => quadRatioPoly_monic pq.1 pq.2 j)
  let G_Q : ℚ[X] := G_Z.map (Int.castRingHom ℚ)
  obtain ⟨E, _, _, _, hGQ_splits⟩ := exists_galois_splittingField_rat G_Q
  have hG_splits : (G_Z.map (Int.castRingHom E)).Splits := by
    dsimp only [G_Q] at hGQ_splits
    rwa [Polynomial.map_map,
      show (algebraMap ℚ E).comp (Int.castRingHom ℚ) = Int.castRingHom E from
        RingHom.ext_int _ _] at hGQ_splits
  have hG_E_ne0 : G_Z.map (Int.castRingHom E) ≠ 0 :=
    (hG_Z_monic.map (Int.castRingHom E)).ne_zero
  have hsplit_of_dvd : ∀ g : ℤ[X], g ∣ G_Z → (g.map (Int.castRingHom E)).Splits :=
    fun g hgd => hG_splits.of_dvd hG_E_ne0 (Polynomial.map_dvd (Int.castRingHom E) hgd)
  let L_lin : ℕ := B_lin.sup (fun b => b.natAbs)
  let L_quad : ℕ := B_quad.sup (fun pq => max pq.1.natAbs (max pq.2.natAbs (pq.1 ^ 2 - 4 * pq.2).natAbs))
  let L_min : ℕ := max 2 (max L_lin L_quad)
  obtain ⟨T₁, _, hfrob⟩ := thm_frob_i hA (κ := 1 / 8) (by norm_num) (by norm_num) hε L_min
  set uE : ℕ := Module.finrank ℚ E
  set PE : ℕ := ((NumberField.discr E).natAbs.primeFactors).prod id
  set B_E : ℝ := max ((m : ℝ) ^ (8 : ℝ) + 10)
    ((10000 / gamma0) * (max 0 (Real.log (uE : ℝ) + Real.log (PE : ℝ))) + 10)
  refine ⟨max T₁ (Real.exp (Real.exp B_E)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hll_ge : B_E ≤ Real.log (Real.log T) := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hm_bd : (m : ℝ) ≤ (Real.log (Real.log T)) ^ (1 / 8 : ℝ) := by
    have h1 : (m : ℝ) ^ (8 : ℝ) ≤ Real.log (Real.log T) :=
      ((by linarith : (m : ℝ) ^ (8 : ℝ) ≤ (m : ℝ) ^ (8 : ℝ) + 10).trans (le_max_left _ _)).trans hll_ge
    calc (m : ℝ) = ((m : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
      _ ≤ (Real.log (Real.log T)) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hE_bd : Real.log (uE : ℝ) + Real.log (PE : ℝ) ≤ (gamma0 / 10000) * Real.log (Real.log T) := by
    have hg0 : 0 < gamma0 := gamma0_pos
    have h1 : (10000 / gamma0) * (Real.log (uE : ℝ) + Real.log (PE : ℝ)) ≤ Real.log (Real.log T) := by
      have ha : (10000 / gamma0) * (max 0 (Real.log (uE : ℝ) + Real.log (PE : ℝ))) ≤ Real.log (Real.log T) :=
        ((by linarith : (10000 / gamma0) * (max 0 (Real.log (uE : ℝ) + Real.log (PE : ℝ))) ≤
            (10000 / gamma0) * (max 0 (Real.log (uE : ℝ) + Real.log (PE : ℝ))) + 10).trans
          (le_max_right _ _)).trans hll_ge
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans ha
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ gamma0 / 10000 by positivity)
    have hcancel : (gamma0 / 10000) * (10000 / gamma0) = 1 := by field_simp [hg0.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  obtain ⟨C, N_out, hcnt, hmem⟩ := hfrob T hT1 hm_pos ha_cop hm_bd E hE_bd
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep C
  refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hfull, hlo, hhi, hnm, hpf⟩ := hmem n hn
  have hL_p : ∀ p ∈ n.primeFactors, L_min < p := fun p hp => (hpf p hp).1
  have hp_m : ∀ p ∈ n.primeFactors, p ≡ a [MOD m] := fun p hp => (hpf p hp).2.1
  have hp_frob : ∀ p ∈ n.primeFactors, frobClass E p = ConjClasses.mk σ :=
    fun p hp => (hpf p hp).2.2.2
  have hp_odd : ∀ p ∈ n.primeFactors, Odd p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (by have := hL_p p hp; have : 2 ≤ L_min := le_max_left _ _; omega)
  have hcast_ne0 : ∀ (p : ℕ), p ∈ n.primeFactors → ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ L_min →
      (z : ZMod p) ≠ 0 := fun p hp z hz hle h0 => by
    have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0
    have hd_nat : p ∣ z.natAbs := Int.natCast_dvd.mp hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd_nat
    have := hL_p p hp; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hhi.le)),
    hfull, hlo, hhi, (hnm.of_dvd hm₀_m).trans ha_m₀,
    fun p hp => ((hp_m p hp).of_dvd hm₀_m).trans ha_m₀, ?_, ?_⟩
  · intro ab hab
    have hab_le : ab.natAbs ≤ L_min :=
      (Finset.le_sup (f := fun b : ℤ => b.natAbs) hab).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact strong_linear_of_frob_class E σ hfull hp_odd
      (fun p hp => (hv2_prog p (Nat.prime_of_mem_primeFactors hp) (hp_m p hp)).1)
      hp_frob (fun p hp => hcast_ne0 p hp ab (hB_lin ab hab) hab_le)
      (fun j hj => hsplit_of_dvd (X ^ (2 ^ j) - C ab)
        (((Finset.dvd_prod_of_mem (fun i => (X ^ (2 ^ i) - C ab : ℤ[X]))
            (Finset.mem_range.mpr (by omega))).trans
          (Finset.dvd_prod_of_mem f_lin hab)).trans (dvd_mul_right G_lin G_quad)))
  · rintro ⟨P, Q⟩ hpq
    have hPQ_le : max P.natAbs (max Q.natAbs (P ^ 2 - 4 * Q).natAbs) ≤ L_min :=
      (Finset.le_sup (f := fun pq : ℤ × ℤ => max pq.1.natAbs (max pq.2.natAbs (pq.1 ^ 2 - 4 * pq.2).natAbs)) hpq).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have hf_dvd : f_quad (P, Q) ∣ G_Z :=
      (Finset.dvd_prod_of_mem f_quad hpq).trans (dvd_mul_left G_quad G_lin)
    exact strong_lucas_of_frob_class E σ hfull hp_odd
      (fun p hp => (hv2_prog p (Nat.prime_of_mem_primeFactors hp) (hp_m p hp)).2)
      hp_frob
      (fun p hp =>
        ⟨hcast_ne0 p hp Q (hB_quad (P, Q) hpq).1 ((le_max_left _ _).trans ((le_max_right _ _).trans hPQ_le)),
         by
          have h := hcast_ne0 p hp (P ^ 2 - 4 * Q) (hB_quad (P, Q) hpq).2
            ((le_max_right _ _).trans ((le_max_right _ _).trans hPQ_le))
          simpa using h⟩)
      (fun hP0 p hp => hcast_ne0 p hp P hP0 ((le_max_left _ _).trans hPQ_le))
      (hsplit_of_dvd (X ^ 2 - C (P ^ 2 - 4 * Q)) ((dvd_mul_right _ _).trans hf_dvd))
      (fun hP0 j hj => hsplit_of_dvd (quadRatioPoly P Q j) (by
        have h1 : quadRatioPoly P Q j ∣
            (if P = 0 then 1 else ∏ i ∈ Finset.range (e + 1), quadRatioPoly P Q i) := by
          rw [if_neg hP0]
          exact Finset.dvd_prod_of_mem (fun i => quadRatioPoly P Q i) (Finset.mem_range.mpr (by omega))
        exact (h1.trans (dvd_mul_left _ _)).trans hf_dvd))

end

end Williams.MainTheorems
