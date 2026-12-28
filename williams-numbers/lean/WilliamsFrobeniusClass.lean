/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsExactLength
import WilliamsCommon

/-!
# Section 9: A common Frobenius class and a growing modulus (Theorem 9.1)

This module formalizes Section 9 of *Infinitely many Williams numbers*, proving
Theorem 9.1(i) (`thm_frob_i`) and Theorem 9.1(ii) (`thm_frob_ii`) conditional on
`Williams.Analytic.AnalyticInputs` (zero custom `axiom`s, zero `sorry`s):

* **Part 1 (Elementary lift bounds & Section 9.1 pigeonhole)**:
  - `telescoping_odd_prime_ratio`: elementary telescoping upper bound
    `∏_{ℓ ∣ m, ℓ odd} (ℓ / (ℓ - 1)) ≤ log m + 1`,
  - `common_local_lift_bounds`: clean wrapper around `common_local_lift` giving
    `B ≤ 720 m²` and `B / |Ω| ≤ 720 m (log m + 1)`,
  - `retain_frob_class`: retains a most frequent `(frobClass E p, p % f)` pair from
    the window primes, losing a factor of at most `2 u_E² P_E`.

* **Part 2 (Section 9.2 auxiliary congruence, Chebotarev prime, and modulus `M`)**:
  - `build_frob_aux_congruence`: combines `b mod B`, `b_f mod f`, `t_r mod r` (Case II),
    sign-aligned prime powers of `L_*` outside `B`, and `1 mod ℓ₀` (`2x < ℓ₀ < 4x + 4`
    via Bertrand's postulate) into a compatible unit class `b' mod D'`,
  - `frob_modulus_props`: constructs `M = lcm(lcm(B, r), p₀² - 1)` from the Chebotarev
    prime `p₀` (`HasChebotarevPrime`), proving `p₀ > 2x`, `L ∣ M`, `log M ≪ x^γ`, and
    full alignment with all `p ∈ F ∪ P_rem`,
  - `verify_frob_williams_output`: verifies `IsFullWilliams n`, progressions, common
    Frobenius class, unramifiedness, discard count, and size bounds.

* **Part 3 (Unified Section 9.3 assembler)**:
  - `frob_assemble_from_window`: prunes `P_rem` (`lem_prune_ratio_group`), selects
    a multiple `s` of `I = [G_t : D]` in `[x^(2γ), 2 x^(2γ)]`, applies `lem_delete_sublist`
    and `prop_assembly` with `n_0 = p₀`, `y = 1`, and counts via `count_reference_choices`.

* **Part 4 (Theorem 9.1)**:
  - `thm_frob_i` (Theorem 9.1(i)): uniform `T^(10 γ₀)` full Williams numbers in
    `[T^(1 - ε), T)` for `m ≤ (log log T)^κ` and Galois fields `E` with
    `log u_E + log P_E = o(log log T)`,
  - `thm_frob_ii` (Theorem 9.1(ii)): growing prime `r` and root `t_r` with `r ∣ t_r² + 1`,
    producing `≥ T_r^(c_K)` (`c_K > 0` independent of `θ`) full Williams numbers in
    `[T_r^(1 - ε), T_r)` compatible with `83 mod 240` and `a mod m`, with common Frobenius
    class in `E_{T_r}`.
-/

namespace Williams.FrobeniusClass

open Finset BigOperators AstraShunia Williams.Algebra Williams.Progressions
open Williams.Analytic Williams.Windows Williams.ProductGroup Williams.Assembly Williams.ExactLength
open Classical

noncomputable section

/-! ### Part 1: Elementary lift bounds and Section 9.1 Frobenius-class pigeonhole -/

/-- Elementary telescoping product bound:
for any `m > 0`, `∏_{ℓ ∣ m, ℓ odd prime} (ℓ / (ℓ - 1)) ≤ log m + 1`. -/
theorem telescoping_odd_prime_ratio {m : ℕ} (hm : 0 < m) :
    ((∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), ℓ : ℕ) : ℝ) /
      ((∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), (ℓ - 1) : ℕ) : ℝ) ≤
      Real.log (m : ℝ) + 1 := by
  set s := m.primeFactors.filter (· ≠ 2)
  set k := s.card
  have hs_ge3 : ∀ ℓ ∈ s, 3 ≤ ℓ := fun ℓ hℓ => by
    obtain ⟨hpf, hne2⟩ := Finset.mem_filter.mp hℓ
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have := hpr.two_le; omega
  have hden_pos : (0 : ℝ) < ((∏ ℓ ∈ s, (ℓ - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun ℓ hℓ => by have := hs_ge3 ℓ hℓ; omega)
  let e : Fin k ↪o ℕ := s.orderEmbOfFin rfl
  have he_ge : ∀ i : Fin k, i.1 + 3 ≤ e i := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact hs_ge3 (e ⟨0, hj⟩) (Finset.orderEmbOfFin_mem s rfl ⟨0, hj⟩)
    | succ j ih =>
      have hprev : j + 3 ≤ e ⟨j, by omega⟩ := ih (by omega)
      have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      change j + 1 + 3 ≤ e ⟨j + 1, hj⟩
      omega
  have hprod_div : ((∏ ℓ ∈ s, ℓ : ℕ) : ℝ) / ((∏ ℓ ∈ s, (ℓ - 1) : ℕ) : ℝ) =
      ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    symm
    refine Finset.prod_nbij (fun i : Fin k => e i)
      (fun i _ => Finset.orderEmbOfFin_mem s rfl i)
      (fun i₁ _ i₂ _ h => e.injective h)
      (fun ℓ hℓ => by
        have hrg : Set.range e = (s : Set ℕ) := Finset.range_orderEmbOfFin s rfl
        obtain ⟨i, hi⟩ := hrg.symm.subset hℓ
        exact ⟨i, Finset.mem_univ i, hi⟩)
      (fun i _ => by
        have h3 := he_ge i
        rw [Nat.cast_sub (by omega : 1 ≤ e i), Nat.cast_one])
  have hterm_le : ∀ i : Fin k,
      (e i : ℝ) / ((e i : ℝ) - 1) ≤ ((i.1 + 3 : ℕ) : ℝ) / ((i.1 + 2 : ℕ) : ℝ) := by
    intro i
    have h3 : ((i.1 + 3 : ℕ) : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he_ge i
    have he1 : (0 : ℝ) < (e i : ℝ) - 1 := by push_cast at h3; linarith
    have hi2 : (0 : ℝ) < ((i.1 + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ he1 hi2]
    push_cast at h3 ⊢
    nlinarith only [h3]
  have hteles : ∀ n : ℕ, ∏ i : Fin n, (((i.1 + 3 : ℕ) : ℝ) / ((i.1 + 2 : ℕ) : ℝ)) =
      ((n + 2 : ℕ) : ℝ) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
  have hk_le : (k : ℝ) ≤ 2 * Real.log (m : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
      (primeFactors_card_le_two_log hm)
  calc ((∏ ℓ ∈ s, ℓ : ℕ) : ℝ) / ((∏ ℓ ∈ s, (ℓ - 1) : ℕ) : ℝ)
      = ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) := hprod_div
    _ ≤ ∏ i : Fin k, (((i.1 + 3 : ℕ) : ℝ) / ((i.1 + 2 : ℕ) : ℝ)) :=
        Finset.prod_le_prod (fun i _ => by
          have h3 : (3 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast (by have := he_ge i; omega : 3 ≤ e i)
          exact div_nonneg (by linarith) (by linarith)) fun i _ => hterm_le i
    _ = ((k + 2 : ℕ) : ℝ) / 2 := hteles k
    _ ≤ Real.log (m : ℝ) + 1 := by push_cast; linarith only [hk_le]

/-- Clean real-bound wrapper around `common_local_lift` for `ν ∈ {1, 2}`:
produces `lp : LocalPrescription ν k` with `lp.d = 1`, `lp.B = lp.H`, `m ∣ lp.B`,
`∀ b ∈ lp.Ω, b ≡ a [MOD m]`, `lp.B ≤ 720 m²`, and `lp.B / |lp.Ω| ≤ 720 m (log m + 1)`. -/
theorem common_local_lift_bounds {m a ν k : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m)
    (hν : ν = 1 ∨ ν = 2) (hk3 : 3 ≤ k)
    (hpar : Even k → ν = 2 ∧ Nat.gcd (a + 1) m ∣ 2) :
    ∃ lp : LocalPrescription ν k,
      lp.d = 1 ∧ lp.B = lp.H ∧ m ∣ lp.B ∧
      (∀ b ∈ lp.Ω, b ≡ a [MOD m]) ∧
      (∀ b ∈ lp.Ω, lp.U b ≡ b ^ k [MOD lp.B] ∧
        lp.c₀ b ≡ b [MOD lp.H] ∧ lp.a₁ b ≡ b [MOD lp.B] ∧ lp.a₂ b ≡ b [MOD lp.B]) ∧
      (lp.B : ℝ) ≤ 720 * (m : ℝ) ^ 2 ∧
      (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ 720 * (m : ℝ) * (Real.log (m : ℝ) + 1) := by
  obtain ⟨lp, hd1, hBH, hmB, hb_mod, hU_mod, hB_le, hratio_le⟩ :=
    common_local_lift hm hcop hν hk3 hpar
  refine ⟨lp, hd1, hBH, hmB, hb_mod, hU_mod, ?_, ?_⟩
  · have hrad_le : (∏ ℓ ∈ m.primeFactors, ℓ) ≤ m :=
      Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have h1 : lp.B ≤ 720 * m * m := hB_le.trans (Nat.mul_le_mul_left _ hrad_le)
    have h2 : (lp.B : ℝ) ≤ 720 * (m : ℝ) * (m : ℝ) := by exact_mod_cast h1
    linarith only [h2, show 720 * (m : ℝ) * (m : ℝ) = 720 * (m : ℝ) ^ 2 by ring]
  · set P_num := ∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), ℓ
    set P_den := ∏ ℓ ∈ m.primeFactors.filter (· ≠ 2), (ℓ - 1)
    have hPden_pos : (0 : ℝ) < (P_den : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun ℓ hℓ => by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1
      have h2 := (Finset.mem_filter.mp hℓ).2
      have := hpr.two_le; omega)
    have hΩ_pos : (0 : ℝ) < (lp.Ω.card : ℝ) := Nat.cast_pos.mpr lp.Ω_nonempty.card_pos
    have hR : (lp.B : ℝ) * (P_den : ℝ) ≤ 720 * (m : ℝ) * (lp.Ω.card : ℝ) * (P_num : ℝ) := by
      exact_mod_cast hratio_le
    have hdiv : (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ 720 * (m : ℝ) * ((P_num : ℝ) / (P_den : ℝ)) := by
      rw [div_le_iff₀ hΩ_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hPden_pos]
      linarith only [hR]
    exact hdiv.trans (mul_le_mul_of_nonneg_left (telescoping_odd_prime_ratio hm) (by positivity))

/-- **Section 9.1 pigeonhole (`retain_frob_class`)**:
Retains a most frequent pair `(frobClass E p, p % f)` from a nonempty set of primes
`S` all exceeding `x / 2`, where `2 u_E P_E ≤ x / 2` and `f ∣ 2 u_E P_E`.
Every retained prime is unramified in `E`, shares the chosen conjugacy class `C`,
and lies in a unit class `b_f mod f`; at least `|S| / (2 u_E² P_E)` primes remain. -/
private lemma retain_frob_class
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    {f : ℕ} {x : ℝ} {S : Finset ℕ}
    (hf_pos : 0 < f)
    (hf_dvd : f ∣ 2 * Module.finrank ℚ E * ((NumberField.discr E).natAbs.primeFactors).prod id)
    (_hx_pos : 0 < x)
    (hS_ne : S.Nonempty)
    (hS_mem : ∀ p ∈ S, p.Prime ∧ x / 2 < (p : ℝ))
    (hE_small : (2 * (Module.finrank ℚ E : ℝ) *
      ((((NumberField.discr E).natAbs.primeFactors).prod id : ℕ) : ℝ)) ≤ x / 2) :
    ∃ (C : ConjClasses (E ≃ₐ[ℚ] E)) (b_f : ℕ) (P₀ : Finset ℕ),
      P₀ ⊆ S ∧ P₀.Nonempty ∧ b_f < f ∧ Nat.Coprime b_f f ∧
      (S.card : ℝ) / (2 * (Module.finrank ℚ E : ℝ) ^ 2 *
        ((((NumberField.discr E).natAbs.primeFactors).prod id : ℕ) : ℝ)) ≤ (P₀.card : ℝ) ∧
      ∀ p ∈ P₀, ¬ p ∣ (NumberField.discr E).natAbs ∧
        frobClass E p = C ∧ p ≡ b_f [MOD f] := by
  set uE : ℕ := Module.finrank ℚ E
  set PE : ℕ := ((NumberField.discr E).natAbs.primeFactors).prod id
  have huE_pos : 0 < uE := Module.finrank_pos
  have hPE_pos : 0 < PE := Finset.prod_pos fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).pos
  have hf_le_2uP : f ≤ 2 * uE * PE := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) huE_pos) hPE_pos) hf_dvd
  -- Map each p ∈ S to (frobClass E p, ⟨p % f, Nat.mod_lt p hf_pos⟩)
  let tag : ℕ → ConjClasses (E ≃ₐ[ℚ] E) × Fin f :=
    fun p => (frobClass E p, ⟨p % f, Nat.mod_lt p hf_pos⟩)
  let U : Finset (ConjClasses (E ≃ₐ[ℚ] E) × Fin f) := Finset.univ
  have hU_ne : U.Nonempty := by
    obtain ⟨p, _⟩ := hS_ne
    exact ⟨tag p, Finset.mem_univ _⟩
  obtain ⟨pair, _, hpair_max⟩ := U.exists_max_image (fun c => (S.filter (fun p => tag p = c)).card) hU_ne
  set P₀ := S.filter (fun p => tag p = pair)
  have hsum_eq : ∑ c ∈ U, (S.filter (fun p => tag p = c)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp [U]
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
        hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hcard_mul : S.card ≤ U.card * P₀.card := by
    calc S.card = ∑ c ∈ U, (S.filter (fun p => tag p = c)).card := hsum_eq.symm
      _ ≤ ∑ _c ∈ U, P₀.card := Finset.sum_le_sum fun c hc => hpair_max c hc
      _ = U.card * P₀.card := by rw [Finset.sum_const, smul_eq_mul]
  have hU_card : U.card ≤ 2 * uE ^ 2 * PE := by
    have h1 : U.card = Fintype.card (ConjClasses (E ≃ₐ[ℚ] E)) * f := by
      dsimp only [U]; rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have h2 : Fintype.card (ConjClasses (E ≃ₐ[ℚ] E)) ≤ uE := card_conjClasses_gal_le E
    calc U.card = Fintype.card (ConjClasses (E ≃ₐ[ℚ] E)) * f := h1
      _ ≤ uE * (2 * uE * PE) := Nat.mul_le_mul h2 hf_le_2uP
      _ = 2 * uE ^ 2 * PE := by ring
  have hP₀_ne : P₀.Nonempty := by
    refine Finset.card_pos.mp ?_
    by_contra h0; push Not at h0
    have hP0 : P₀.card = 0 := by omega
    rw [hP0, mul_zero] at hcard_mul
    have := hS_ne.card_pos; omega
  have hP₀_card : (S.card : ℝ) / (2 * (uE : ℝ) ^ 2 * (PE : ℝ)) ≤ (P₀.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : S.card ≤ (2 * uE ^ 2 * PE) * P₀.card := hcard_mul.trans (Nat.mul_le_mul_right _ hU_card)
    have h2 : (S.card : ℝ) ≤ (2 * (uE : ℝ) ^ 2 * (PE : ℝ)) * (P₀.card : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hS_unram : ∀ p ∈ S, ¬ p ∣ (NumberField.discr E).natAbs := fun p hp hpd => by
    have hm := hS_mem p hp
    have hp_mem : p ∈ (NumberField.discr E).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hm.1, hpd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E)⟩
    have hp_le_PE : p ≤ PE := Nat.le_of_dvd hPE_pos (Finset.dvd_prod_of_mem id hp_mem)
    have hPE_le : (PE : ℝ) ≤ 2 * (uE : ℝ) * (PE : ℝ) := by
      have : (1 : ℝ) ≤ (uE : ℝ) := by exact_mod_cast huE_pos
      nlinarith only [this, (Nat.cast_pos.mpr hPE_pos : (0 : ℝ) < (PE : ℝ))]
    have hpR : (p : ℝ) ≤ (PE : ℝ) := by exact_mod_cast hp_le_PE
    linarith only [hm.2, hpR, hPE_le, hE_small]
  have hbf_cop : Nat.Coprime pair.2.1 f := by
    obtain ⟨p, hp⟩ := hP₀_ne
    have hpS := (Finset.mem_filter.mp hp).1
    have htag := (Finset.mem_filter.mp hp).2
    have hm := hS_mem p hpS
    have hpf : p % f = pair.2.1 := congrArg (fun z => z.2.1) htag
    have hf_lt_p : f < p := by
      have hfR : (f : ℝ) ≤ 2 * (uE : ℝ) * (PE : ℝ) := by exact_mod_cast hf_le_2uP
      exact (Nat.cast_lt (α := ℝ)).mp (by linarith only [hfR, hE_small, hm.2])
    have hcop_pf : Nat.Coprime p f :=
      hm.1.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hf_pos hd; omega
    have hmod : p ≡ pair.2.1 [MOD f] := by rw [Nat.ModEq, hpf, Nat.mod_eq_of_lt pair.2.2]
    exact Nat.coprime_iff_gcd_eq_one.mpr (hmod.symm.gcd_eq.trans hcop_pf.gcd_eq_one)
  refine ⟨pair.1, pair.2.1, P₀, Finset.filter_subset _ _, hP₀_ne, pair.2.2, hbf_cop, hP₀_card, fun p hp => ?_⟩
  have hpS := (Finset.mem_filter.mp hp).1
  have htag := (Finset.mem_filter.mp hp).2
  refine ⟨hS_unram p hpS, congrArg Prod.fst htag, ?_⟩
  have hpf : p % f = pair.2.1 := congrArg (fun z => z.2.1) htag
  rw [Nat.ModEq, hpf, Nat.mod_eq_of_lt pair.2.2]

/-! ### Part 2: Section 9.2 — Auxiliary congruence `b' mod D'`, Chebotarev prime, and modulus `M` -/

/-- Prime power dividing a `Finset.lcm` is attained by some element of the finset. -/
private lemma exists_mem_dvd_of_prime_pow_dvd_finset_lcm
    {ι : Type*} {s : Finset ι} {g : ι → ℕ} {ℓ v : ℕ} (hℓ : ℓ.Prime) (hv : 1 ≤ v)
    (hd : ℓ ^ v ∣ s.lcm g) :
    ∃ a ∈ s, ℓ ^ v ∣ g a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hd
    have h1 : ℓ ≤ ℓ ^ v := by simpa only [pow_one] using Nat.pow_le_pow_right hℓ.pos hv
    have h2 : ℓ ^ v ≤ 1 := Nat.le_of_dvd one_pos hd
    have := hℓ.two_le; omega
  | @insert a t hat ih =>
    rw [Finset.lcm_insert] at hd
    change ℓ ^ v ∣ Nat.lcm (g a) (t.lcm g) at hd
    by_cases hga : g a = 0
    · exact ⟨a, Finset.mem_insert_self a t, hga ▸ dvd_zero _⟩
    · by_cases ht0 : t.lcm g = 0
      · obtain ⟨b, hb, hb0⟩ := Finset.lcm_eq_zero_iff.mp ht0
        exact ⟨b, Finset.mem_insert_of_mem hb, hb0 ▸ dvd_zero _⟩
      · have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero v hℓ.ne_zero)
          (Nat.lcm_pos (Nat.pos_of_ne_zero hga) (Nat.pos_of_ne_zero ht0)).ne').mpr hd ℓ
        rw [hℓ.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_lcm hga ht0, Finsupp.sup_apply] at hle
        rcases le_sup_iff.mp hle with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t, (hℓ.pow_dvd_iff_le_factorization hga).mpr h1⟩
        · obtain ⟨b, hb, hbd⟩ := ih ((hℓ.pow_dvd_iff_le_factorization ht0).mpr h2)
          exact ⟨b, Finset.mem_insert_of_mem hb, hbd⟩

/-- Sign alignment between two odd primes `p, q` sharing the same sign `σ ℓ` at an odd prime `ℓ`. -/
private lemma odd_prime_sign_align
    {ℓ v p q : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hp : p.Prime) (hq : q.Prime)
    (hσ : Bool)
    (hp_sign : ℓ ∣ p ^ 2 - 1 → if hσ then ℓ ∣ p - 1 else ℓ ∣ p + 1)
    (hq_sign : ℓ ∣ q ^ 2 - 1 → if hσ then ℓ ∣ q - 1 else ℓ ∣ q + 1)
    (hpv : ℓ ^ v ∣ p ^ 2 - 1) (hqv : ℓ ^ v ∣ q ^ 2 - 1) :
    p ≡ q [MOD ℓ ^ v] := by
  by_cases hv0 : v = 0
  · subst hv0; rw [pow_zero]; exact Nat.modEq_one
  have hℓ_dvd_p2 : ℓ ∣ p ^ 2 - 1 := (dvd_pow_self ℓ hv0).trans hpv
  have hℓ_dvd_q2 : ℓ ∣ q ^ 2 - 1 := (dvd_pow_self ℓ hv0).trans hqv
  have hcop_pm_pp : ∀ {n : ℕ}, 1 ≤ n → ℓ ∣ n - 1 → ¬ ℓ ∣ n + 1 := fun {n} hn h1 h2 => by
    have hdiff : n + 1 = (n - 1) + 2 := by omega
    have hℓ2' : ℓ ∣ 2 := (Nat.dvd_add_right h1).mp (hdiff ▸ h2)
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2')
  have hfac_p : (p - 1) * (p + 1) = p ^ 2 - 1 := Williams.Local.prod_neighbors hp.one_lt.le
  have hfac_q : (q - 1) * (q + 1) = q ^ 2 - 1 := Williams.Local.prod_neighbors hq.one_lt.le
  cases hσ
  · -- σ ℓ = false: ℓ ∣ p + 1 and ℓ ∣ q + 1, so ℓ^v ∣ p + 1 and ℓ^v ∣ q + 1
    have hp1 : ℓ ∣ p + 1 := by simpa only [Bool.false_eq_true, ↓reduceIte] using hp_sign hℓ_dvd_p2
    have hq1 : ℓ ∣ q + 1 := by simpa only [Bool.false_eq_true, ↓reduceIte] using hq_sign hℓ_dvd_q2
    have hcop_p : Nat.Coprime (ℓ ^ v) (p - 1) :=
      (hℓ.coprime_iff_not_dvd.mpr fun hd => hcop_pm_pp hp.one_lt.le hd hp1).pow_left v
    have hcop_q : Nat.Coprime (ℓ ^ v) (q - 1) :=
      (hℓ.coprime_iff_not_dvd.mpr fun hd => hcop_pm_pp hq.one_lt.le hd hq1).pow_left v
    have hpv1 : ℓ ^ v ∣ p + 1 := hcop_p.dvd_of_dvd_mul_left (hfac_p.symm ▸ hpv)
    have hqv1 : ℓ ^ v ∣ q + 1 := hcop_q.dvd_of_dvd_mul_left (hfac_q.symm ▸ hqv)
    have hm1 : p + 1 ≡ q + 1 [MOD ℓ ^ v] :=
      (Nat.modEq_zero_iff_dvd.mpr hpv1).trans (Nat.modEq_zero_iff_dvd.mpr hqv1).symm
    exact Nat.ModEq.add_right_cancel' 1 hm1
  · -- σ ℓ = true: ℓ ∣ p - 1 and ℓ ∣ q - 1, so ℓ^v ∣ p - 1 and ℓ^v ∣ q - 1
    have hp1 : ℓ ∣ p - 1 := by simpa only [↓reduceIte] using hp_sign hℓ_dvd_p2
    have hq1 : ℓ ∣ q - 1 := by simpa only [↓reduceIte] using hq_sign hℓ_dvd_q2
    have hcop_p : Nat.Coprime (ℓ ^ v) (p + 1) :=
      (hℓ.coprime_iff_not_dvd.mpr (hcop_pm_pp hp.one_lt.le hp1)).pow_left v
    have hcop_q : Nat.Coprime (ℓ ^ v) (q + 1) :=
      (hℓ.coprime_iff_not_dvd.mpr (hcop_pm_pp hq.one_lt.le hq1)).pow_left v
    have hpv1 : ℓ ^ v ∣ p - 1 := hcop_p.dvd_of_dvd_mul_right (hfac_p.symm ▸ hpv)
    have hqv1 : ℓ ^ v ∣ q - 1 := hcop_q.dvd_of_dvd_mul_right (hfac_q.symm ▸ hqv)
    have hp_mod : p ≡ 1 [MOD ℓ ^ v] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hpv1).symm
    have hq_mod : q ≡ 1 [MOD ℓ ^ v] := ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hqv1).symm
    exact hp_mod.trans hq_mod.symm

/-- **Section 9.2 auxiliary congruence (`build_frob_aux_congruence`)**:
Constructs a compatible unit class `b' mod D'` combining `b mod B`, `b_f mod f`,
`t_r mod r` (in Case II), every prime power of `L_*` outside `B` (realized directly by
a list prime attaining that valuation, automatically respecting both `rd.σ` and `b_f mod f`),
and `1 mod ℓ₀` for a prime `2 x < ℓ₀ ≤ 4 x + 4`. -/
private lemma build_frob_aux_congruence
    {lp : LocalPrescription 1 3} {b : ℕ} (_hb : b ∈ lp.Ω)
    {x α γ H₀ : ℝ} {isCaseII : Bool} {d₀ : ℕ}
    (hx100 : 100 ≤ x)
    (rd : ReserveData x lp.g (lp.B / lp.g) α γ H₀ isCaseII d₀)
    {f b_f t_r p_ref : ℕ}
    (hf_pos : 0 < f)
    (hp_ref : p_ref ∈ rd.F)
    (hlist_B : ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ b [MOD lp.B])
    (hlist_f : ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ b_f [MOD f])
    (hB_lt : (lp.B : ℝ) < x / 2)
    (hf_lt : (f : ℝ) < x / 2)
    (hCaseI : isCaseII = false → rd.r = 1)
    (hCaseII : isCaseII = true → rd.r.Prime ∧ 2 < rd.r ∧ (f : ℝ) < (rd.r : ℝ) ∧
      (lp.B : ℝ) < (rd.r : ℝ) ∧ (rd.r : ℝ) < x ∧ rd.r ∣ t_r ^ 2 + 1 ∧
      ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ t_r [MOD rd.r]) :
    let Lstar := universalLcm x H₀ γ rd.F rd.P_rem
    ∃ (ℓ₀ D' b' : ℕ),
      ℓ₀.Prime ∧ 2 * x < (ℓ₀ : ℝ) ∧ (ℓ₀ : ℝ) ≤ 4 * x + 4 ∧
      3 ≤ D' ∧ Nat.Coprime b' D' ∧
      lp.B ∣ D' ∧ f ∣ D' ∧ rd.r ∣ D' ∧ ℓ₀ ∣ D' ∧
      b' ≡ b [MOD lp.B] ∧
      p_ref ≡ b' [MOD Nat.gcd f D'] ∧
      b' ≡ 1 [MOD ℓ₀] ∧
      (isCaseII = true → b' ≡ t_r [MOD rd.r]) ∧
      Real.log (D' : ℝ) ≤ Real.log (lp.B : ℝ) + Real.log (f : ℝ) + Real.log (rd.r : ℝ) +
        Real.log (Lstar : ℝ) + Real.log (4 * x + 4) ∧
      (∀ p ∈ rd.F, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
        ℓ ^ ((p ^ 2 - 1).factorization ℓ) ∣ D' ∧ b' ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)]) ∧
      (∀ p ∈ rd.P_rem, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
        ℓ ^ (((p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ) ∣ D' ∧
        b' ≡ p [MOD ℓ ^ (((p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ)]) := by
  intro Lstar
  have hxpos : 0 < x := by linarith only [hx100]
  have hn_ne : 2 * ⌊x⌋₊ + 2 ≠ 0 := by omega
  obtain ⟨ℓ₀, hℓ₀_pr, hℓ₀_gt, hℓ₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * ⌊x⌋₊ + 2) hn_ne
  have hℓ₀_gt_2x : 2 * x < (ℓ₀ : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((2 * ⌊x⌋₊ + 2 : ℕ) : ℝ) < (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀_gt
    push_cast at h2; linarith only [h1, h2]
  have hℓ₀_le_4x : (ℓ₀ : ℝ) ≤ 4 * x + 4 := by
    have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    have h2 : (ℓ₀ : ℝ) ≤ ((2 * (2 * ⌊x⌋₊ + 2) : ℕ) : ℝ) := by exact_mod_cast hℓ₀_le
    push_cast at h2; linarith only [h1, h2]
  have hr_pos : 0 < rd.r := by
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · rw [hCaseI hC]; exact one_pos
    · exact (hCaseII hC).1.pos
  set D' : ℕ := Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm lp.B f) rd.r) Lstar) ℓ₀
  have hLstar_pos : 0 < Lstar := rd.hLstar_pos
  have hD'_pos : 0 < D' :=
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos lp.B_pos hf_pos) hr_pos) hLstar_pos) hℓ₀_pr.pos
  have hB_D' : lp.B ∣ D' :=
    ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have hf_D' : f ∣ D' :=
    ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have hr_D' : rd.r ∣ D' :=
    ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_lcm_left _ _)
  have hLstar_D' : Lstar ∣ D' := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hℓ₀_D' : ℓ₀ ∣ D' := Nat.dvd_lcm_right _ _
  have hD'_ge3 : 3 ≤ D' := by
    have h1 : ℓ₀ ≤ D' := Nat.le_of_dvd hD'_pos hℓ₀_D'
    have h2 : (3 : ℝ) ≤ (ℓ₀ : ℝ) := by linarith only [hℓ₀_gt_2x, hx100]
    have h3 : 3 ≤ ℓ₀ := by exact_mod_cast h2
    omega
  -- Helper: every prime factor of Lstar is ≤ x + 1, hence < ℓ₀, and ≠ r in Case II!
  have hLstar_prime_ex : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Lstar →
      ∃ p_star ∈ rd.F ∪ rd.P_rem, ℓ ^ (Lstar.factorization ℓ) ∣ p_star ^ 2 - 1 := by
    intro ℓ hℓ hℓL
    have hv_pos : 1 ≤ Lstar.factorization ℓ := hℓ.factorization_pos_of_dvd hLstar_pos.ne' hℓL
    have hord : ℓ ^ (Lstar.factorization ℓ) ∣ Lstar := Nat.ordProj_dvd Lstar ℓ
    unfold Lstar universalLcm at hord
    have hF_pos : 0 < rd.F.lcm (fun p => p ^ 2 - 1) := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := Finset.lcm_eq_zero_iff.mp h0
      have h2 := (rd.hmem p (Finset.mem_union_left _ hp)).1.two_le
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    have hP_pos : 0 < rd.P_rem.lcm (fun p => (p ^ 2 - 1) / bigPart x H₀ γ p) := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := Finset.lcm_eq_zero_iff.mp h0
      have hpr := (rd.hmem p (Finset.mem_union_right _ hp)).1
      have hQ_dvd : bigPart x H₀ γ p ∣ p ^ 2 - 1 :=
        (bigPart_dvd x H₀ γ p).trans (by rw [← Williams.Local.prod_neighbors hpr.one_lt.le]; exact dvd_mul_left _ _)
      have h2 := hpr.two_le
      have h4 : 4 ≤ p ^ 2 := by nlinarith
      have hpos := Nat.div_pos (Nat.le_of_dvd (by omega) hQ_dvd) (bigPart_pos x H₀ γ p)
      omega
    have hfac_eq : Lstar.factorization ℓ =
        max ((rd.F.lcm fun p => p ^ 2 - 1).factorization ℓ)
          ((rd.P_rem.lcm fun p => (p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ) := by
      dsimp only [Lstar, universalLcm]
      rw [Nat.factorization_lcm hF_pos.ne' hP_pos.ne', Finsupp.sup_apply]
    rcases le_total ((rd.F.lcm fun p => p ^ 2 - 1).factorization ℓ)
        ((rd.P_rem.lcm fun p => (p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ) with hle | hle
    · have h2 : Lstar.factorization ℓ ≤ (rd.P_rem.lcm fun p => (p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ := by
        rw [hfac_eq, max_eq_right hle]
      obtain ⟨p_star, hp_star, hdv⟩ :=
        exists_mem_dvd_of_prime_pow_dvd_finset_lcm hℓ hv_pos ((hℓ.pow_dvd_iff_le_factorization hP_pos.ne').mpr h2)
      have hpr := (rd.hmem p_star (Finset.mem_union_right _ hp_star)).1
      have hQ_dvd : bigPart x H₀ γ p_star ∣ p_star ^ 2 - 1 :=
        (bigPart_dvd x H₀ γ p_star).trans (by rw [← Williams.Local.prod_neighbors hpr.one_lt.le]; exact dvd_mul_left _ _)
      exact ⟨p_star, Finset.mem_union_right _ hp_star, hdv.trans (Nat.div_dvd_of_dvd hQ_dvd)⟩
    · have h1 : Lstar.factorization ℓ ≤ (rd.F.lcm fun p => p ^ 2 - 1).factorization ℓ := by
        rw [hfac_eq, max_eq_left hle]
      obtain ⟨p_star, hp_star, hdv⟩ :=
        exists_mem_dvd_of_prime_pow_dvd_finset_lcm hℓ hv_pos ((hℓ.pow_dvd_iff_le_factorization hF_pos.ne').mpr h1)
      exact ⟨p_star, Finset.mem_union_left _ hp_star, hdv⟩
  have hℓ₀_not_Lstar : ¬ ℓ₀ ∣ Lstar := fun hdv => by
    obtain ⟨p_star, hp_star, hpw⟩ := hLstar_prime_ex ℓ₀ hℓ₀_pr hdv
    have hm := rd.hmem p_star hp_star
    have h1 : ℓ₀ ∣ p_star ^ 2 - 1 :=
      (dvd_pow_self ℓ₀ (hℓ₀_pr.factorization_pos_of_dvd hLstar_pos.ne' hdv).ne').trans hpw
    rw [← Williams.Local.prod_neighbors hm.1.one_lt.le] at h1
    rcases hℓ₀_pr.dvd_mul.mp h1 with hsub | hadd
    · have hle : (ℓ₀ : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast (Nat.le_of_dvd (by have := hm.1.two_le; omega) hsub).trans (Nat.sub_le _ _)
      linarith only [hle, hm.2.2.1, hℓ₀_gt_2x, hx100]
    · have hle : (ℓ₀ : ℝ) ≤ (p_star : ℝ) + 1 := by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos _) hadd
      linarith only [hle, hm.2.2.1, hℓ₀_gt_2x, hx100]
  have hr_not_Lstar : isCaseII = true → ¬ rd.r ∣ Lstar := fun hC hdv => by
    obtain ⟨hr_pr, hr2, _, _, _, hr_sq, hr_list⟩ := hCaseII hC
    obtain ⟨p_star, hp_star, hpw⟩ := hLstar_prime_ex rd.r hr_pr hdv
    have h1 : rd.r ∣ p_star ^ 2 - 1 :=
      (dvd_pow_self rd.r (hr_pr.factorization_pos_of_dvd hLstar_pos.ne' hdv).ne').trans hpw
    have h2 : rd.r ∣ p_star ^ 2 + 1 :=
      (((hr_list p_star hp_star).pow 2).add_right 1).dvd_iff dvd_rfl |>.mpr hr_sq
    have hge1 : 1 ≤ p_star ^ 2 := by have := (rd.hmem p_star hp_star).1.one_lt; nlinarith
    have heq : p_star ^ 2 + 1 = (p_star ^ 2 - 1) + 2 := by omega
    have hr_dvd2 : rd.r ∣ 2 := (Nat.dvd_add_right h1).mp (heq ▸ h2)
    have := Nat.le_of_dvd (by decide) hr_dvd2
    omega
  -- Define CRT residue at every prime ℓ ∈ D'.primeFactors:
  -- ℓ = ℓ₀ ↦ 1; ℓ = rd.r (Case II) ↦ t_r; ℓ ∣ Lstar ∧ ℓ ∉ B.primeFactors ↦ p_star; else ↦ p_ref!
  let cLoc : ℕ → ℕ := fun ℓ =>
    if ℓ = ℓ₀ then 1
    else if isCaseII = true ∧ ℓ = rd.r then t_r
    else if h : ℓ.Prime ∧ ℓ ∣ Lstar ∧ ℓ ∉ lp.B.primeFactors then
      (hLstar_prime_ex ℓ h.1 h.2.1).choose
    else p_ref
  obtain ⟨b', _, hb'_crt⟩ := crt_exists_unique (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)
    (fun ℓ => D'.factorization ℓ) cLoc
  have hD'_prod : ∏ ℓ ∈ D'.primeFactors, ℓ ^ (D'.factorization ℓ) = D' := by
    have h := Nat.prod_factorization_pow_eq_self hD'_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  -- Check coprimality b' to D'
  have hb'_cop : Nat.Coprime b' D' := by
    rw [← hD'_prod]
    refine Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => ?_
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hv_pos : 1 ≤ D'.factorization ℓ := hℓ_pr.factorization_pos_of_dvd hD'_pos.ne' (Nat.dvd_of_mem_primeFactors hℓ)
    have hmod := (hb'_crt ℓ hℓ).of_dvd (dvd_pow_self ℓ (by omega))
    refine Nat.Coprime.pow_right _ ((coprime_of_modEq hℓ_pr hmod).mpr ?_)
    dsimp only [cLoc]
    split_ifs with h1 h2 h3
    · exact Nat.coprime_one_left ℓ
    · obtain ⟨hC, rfl⟩ := h2
      obtain ⟨hr_pr, _, _, _, _, hr_sq, _⟩ := hCaseII hC
      refine (hr_pr.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      have hd2 : rd.r ∣ t_r ^ 2 := dvd_pow hd (by decide : 2 ≠ 0)
      exact hr_pr.not_dvd_one ((Nat.dvd_add_right hd2).mp hr_sq)
    · set p_star := (hLstar_prime_ex ℓ h3.1 h3.2.1).choose
      have hp_star_spec := (hLstar_prime_ex ℓ h3.1 h3.2.1).choose_spec
      have hpr_star := (rd.hmem p_star hp_star_spec.1).1
      have hdv : ℓ ∣ p_star ^ 2 - 1 :=
        (dvd_pow_self ℓ (h3.1.factorization_pos_of_dvd hLstar_pos.ne' h3.2.1).ne').trans hp_star_spec.2
      refine (Nat.coprime_primes hpr_star hℓ_pr).mpr fun hEq => ?_
      rw [← hEq] at hdv
      have h1' : p_star ∣ p_star ^ 2 := dvd_pow_self p_star (by decide)
      have h2' : p_star ∣ 1 := by
        have hge : 1 ≤ p_star ^ 2 := by have := hpr_star.one_lt; nlinarith
        have : p_star ^ 2 = (p_star ^ 2 - 1) + 1 := by omega
        exact (Nat.dvd_add_right hdv).mp (this ▸ h1')
      exact hpr_star.not_dvd_one h2'
    · have hℓ_lt : (ℓ : ℝ) < x / 2 := by
        have hℓD : ℓ ∣ D' := Nat.dvd_of_mem_primeFactors hℓ
        -- ℓ ∣ lcm(lcm(lcm(lcm B f) r) Lstar) ℓ₀, and ℓ ≠ ℓ₀, and not (isCaseII ∧ ℓ = r), and ¬(ℓ ∣ Lstar ∧ ℓ ∉ B)
        have hnot_ℓ₀ : ¬ ℓ ∣ ℓ₀ := fun hd => h1 ((Nat.prime_dvd_prime_iff_eq hℓ_pr hℓ₀_pr).mp hd)
        have hℓ4 : ℓ ∣ Nat.lcm (Nat.lcm (Nat.lcm lp.B f) rd.r) Lstar := by
          have hd := hℓD.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          exact (hℓ_pr.dvd_mul.mp hd).resolve_right hnot_ℓ₀
        have hℓ3 : ℓ ∣ Nat.lcm (Nat.lcm lp.B f) rd.r ∨ ℓ ∣ Lstar := by
          have hd := hℓ4.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          exact hℓ_pr.dvd_mul.mp hd
        have hℓ_Bf : ℓ ∣ lp.B ∨ ℓ ∣ f := by
          rcases hℓ3 with h3' | hL'
          · have hd := h3'.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
            rcases hℓ_pr.dvd_mul.mp hd with hbf | hr'
            · exact hℓ_pr.dvd_mul.mp (hbf.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
            · rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
              · rw [hCaseI hC] at hr'; exact absurd hr' hℓ_pr.not_dvd_one
              · exact absurd ⟨hC, (Nat.prime_dvd_prime_iff_eq hℓ_pr (hCaseII hC).1).mp hr'⟩ h2
          · by_cases hB : ℓ ∈ lp.B.primeFactors
            · exact Or.inl (Nat.dvd_of_mem_primeFactors hB)
            · exact absurd ⟨hℓ_pr, hL', hB⟩ h3
        rcases hℓ_Bf with hB | hf
        · exact lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd lp.B_pos hB) hB_lt
        · exact lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hf_pos hf) hf_lt
      have hm_ref := rd.hmem p_ref (Finset.mem_union_left _ hp_ref)
      exact (Nat.coprime_primes hm_ref.1 hℓ_pr).mpr fun hEq => by rw [hEq] at hm_ref; linarith only [hm_ref.2.1, hℓ_lt]
  -- Check b' ≡ b [MOD lp.B]
  have hb'_B : b' ≡ b [MOD lp.B] := by
    have hB_prod : ∏ ℓ ∈ lp.B.primeFactors, ℓ ^ (lp.B.factorization ℓ) = lp.B := by
      have h := Nat.prod_factorization_pow_eq_self lp.B_pos.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [← hB_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓB : ℓ ∣ lp.B := Nat.dvd_of_mem_primeFactors hℓ
    have hℓD' : ℓ ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓB.trans hB_D', hD'_pos.ne'⟩
    have hle : lp.B.factorization ℓ ≤ D'.factorization ℓ :=
      (Nat.factorization_le_iff_dvd lp.B_pos.ne' hD'_pos.ne').mpr hB_D' ℓ
    have h1 := (hb'_crt ℓ hℓD').of_dvd (pow_dvd_pow ℓ hle)
    have hℓ_lt : (ℓ : ℝ) < x / 2 := lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd lp.B_pos hℓB) hB_lt
    have hne_ℓ₀ : ℓ ≠ ℓ₀ := fun h => by rw [h] at hℓ_lt; linarith only [hℓ_lt, hℓ₀_gt_2x, hx100]
    have hne_r : ¬ (isCaseII = true ∧ ℓ = rd.r) := fun ⟨hC, hEq⟩ => by
      have h1' : (ℓ : ℝ) ≤ (lp.B : ℝ) := by exact_mod_cast Nat.le_of_dvd lp.B_pos hℓB
      rw [hEq] at h1'; linarith only [h1', (hCaseII hC).2.2.2.1]
    have hval : cLoc ℓ = p_ref := by
      dsimp only [cLoc]
      rw [if_neg hne_ℓ₀, if_neg hne_r, dif_neg (fun h => h.2.2 hℓ)]
    rw [hval] at h1
    exact h1.trans ((hlist_B p_ref (Finset.mem_union_left _ hp_ref)).of_dvd (Nat.ordProj_dvd lp.B ℓ))
  -- Check p_ref ≡ b' [MOD gcd f D'] (= f since f ∣ D')
  have hp_ref_f : p_ref ≡ b' [MOD Nat.gcd f D'] := by
    rw [Nat.gcd_eq_left hf_D']
    have hf_prod : ∏ ℓ ∈ f.primeFactors, ℓ ^ (f.factorization ℓ) = f := by
      have h := Nat.prod_factorization_pow_eq_self hf_pos.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [← hf_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓf : ℓ ∣ f := Nat.dvd_of_mem_primeFactors hℓ
    have hℓD' : ℓ ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓf.trans hf_D', hD'_pos.ne'⟩
    have hle : f.factorization ℓ ≤ D'.factorization ℓ :=
      (Nat.factorization_le_iff_dvd hf_pos.ne' hD'_pos.ne').mpr hf_D' ℓ
    have h1 := (hb'_crt ℓ hℓD').of_dvd (pow_dvd_pow ℓ hle)
    have hℓ_lt : (ℓ : ℝ) < x / 2 := lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hf_pos hℓf) hf_lt
    have hne_ℓ₀ : ℓ ≠ ℓ₀ := fun h => by rw [h] at hℓ_lt; linarith only [hℓ_lt, hℓ₀_gt_2x, hx100]
    have hne_r : ¬ (isCaseII = true ∧ ℓ = rd.r) := fun ⟨hC, hEq⟩ => by
      have h1' : (ℓ : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.le_of_dvd hf_pos hℓf
      rw [hEq] at h1'; linarith only [h1', (hCaseII hC).2.2.1]
    have hc_mod : p_ref ≡ cLoc ℓ [MOD ℓ ^ (f.factorization ℓ)] := by
      dsimp only [cLoc]
      rw [if_neg hne_ℓ₀, if_neg hne_r]
      split_ifs with hL
      · set p_star := (hLstar_prime_ex ℓ hL.1 hL.2.1).choose
        have hp_star_mem : p_star ∈ rd.F ∪ rd.P_rem := (hLstar_prime_ex ℓ hL.1 hL.2.1).choose_spec.1
        exact ((hlist_f p_ref (Finset.mem_union_left _ hp_ref)).trans (hlist_f p_star hp_star_mem).symm).of_dvd
          (Nat.ordProj_dvd f ℓ)
      · exact Nat.ModEq.refl _
    exact hc_mod.trans h1.symm
  -- Check b' ≡ 1 [MOD ℓ₀]
  have hb'_ℓ₀ : b' ≡ 1 [MOD ℓ₀] := by
    have hℓ₀_mem : ℓ₀ ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ₀_pr, hℓ₀_D', hD'_pos.ne'⟩
    have hv : 1 ≤ D'.factorization ℓ₀ := hℓ₀_pr.factorization_pos_of_dvd hD'_pos.ne' hℓ₀_D'
    have h1 := (hb'_crt ℓ₀ hℓ₀_mem).of_dvd (dvd_pow_self ℓ₀ (by omega))
    simpa only [cLoc, ↓reduceIte] using h1
  -- Check b' ≡ t_r [MOD rd.r] in Case II
  have hb'_r : isCaseII = true → b' ≡ t_r [MOD rd.r] := fun hC => by
    obtain ⟨hr_pr, _, _, _, hr_lt_x, _, _⟩ := hCaseII hC
    have hr_mem : rd.r ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_D', hD'_pos.ne'⟩
    have hv : 1 ≤ D'.factorization rd.r := hr_pr.factorization_pos_of_dvd hD'_pos.ne' hr_D'
    have h1 := (hb'_crt rd.r hr_mem).of_dvd (dvd_pow_self rd.r (by omega))
    have hne : rd.r ≠ ℓ₀ := fun h => by rw [h] at hr_lt_x; linarith only [hr_lt_x, hℓ₀_gt_2x, hx100]
    simpa only [cLoc, hne, ↓reduceIte, hC, and_self] using h1
  -- Log bound on D'
  have hD'_log : Real.log (D' : ℝ) ≤ Real.log (lp.B : ℝ) + Real.log (f : ℝ) + Real.log (rd.r : ℝ) +
      Real.log (Lstar : ℝ) + Real.log (4 * x + 4) := by
    have hlcm_le : ∀ a b : ℕ, 0 < a → 0 < b → Nat.lcm a b ≤ a * b := fun a b ha hb =>
      Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    have h1 : D' ≤ lp.B * f * rd.r * Lstar * ℓ₀ := by
      have ha := hlcm_le _ ℓ₀ (Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos lp.B_pos hf_pos) hr_pos) hLstar_pos) hℓ₀_pr.pos
      have hb' := hlcm_le _ Lstar (Nat.lcm_pos (Nat.lcm_pos lp.B_pos hf_pos) hr_pos) hLstar_pos
      have hc := hlcm_le _ rd.r (Nat.lcm_pos lp.B_pos hf_pos) hr_pos
      have hd := hlcm_le lp.B f lp.B_pos hf_pos
      calc D' ≤ _ * ℓ₀ := ha
        _ ≤ (_ * Lstar) * ℓ₀ := Nat.mul_le_mul_right _ hb'
        _ ≤ ((_ * rd.r) * Lstar) * ℓ₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
        _ ≤ (((lp.B * f) * rd.r) * Lstar) * ℓ₀ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
    have h2 : (D' : ℝ) ≤ (lp.B : ℝ) * (f : ℝ) * (rd.r : ℝ) * (Lstar : ℝ) * (4 * x + 4) := by
      have hcast : (D' : ℝ) ≤ (lp.B : ℝ) * (f : ℝ) * (rd.r : ℝ) * (Lstar : ℝ) * (ℓ₀ : ℝ) := by exact_mod_cast h1
      exact hcast.trans (mul_le_mul_of_nonneg_left hℓ₀_le_4x (by positivity))
    calc Real.log (D' : ℝ)
        ≤ Real.log ((lp.B : ℝ) * (f : ℝ) * (rd.r : ℝ) * (Lstar : ℝ) * (4 * x + 4)) :=
          Real.log_le_log (Nat.cast_pos.mpr hD'_pos) h2
      _ = Real.log (lp.B : ℝ) + Real.log (f : ℝ) + Real.log (rd.r : ℝ) +
            Real.log (Lstar : ℝ) + Real.log (4 * x + 4) := by
          have hB_ne : (lp.B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr lp.B_pos.ne'
          have hf_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
          have hr_ne : (rd.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
          have hL_ne : (Lstar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLstar_pos.ne'
          have h4x_ne : (4 * x + 4 : ℝ) ≠ 0 := by linarith only [hx100]
          rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hB_ne hf_ne) hr_ne) hL_ne) h4x_ne,
            Real.log_mul (mul_ne_zero (mul_ne_zero hB_ne hf_ne) hr_ne) hL_ne,
            Real.log_mul (mul_ne_zero hB_ne hf_ne) hr_ne,
            Real.log_mul hB_ne hf_ne]
  -- Shared alignment proof for any p ∈ rd.F ∪ rd.P_rem and any prime power ℓ^v dividing both Lstar and p^2 - 1
  have halign : ∀ p ∈ rd.F ∪ rd.P_rem, ∀ (v ℓ : ℕ), ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ v ∣ Lstar → ℓ ^ v ∣ p ^ 2 - 1 →
      ℓ ^ v ∣ D' ∧ b' ≡ p [MOD ℓ ^ v] := by
    intro p hp v ℓ hℓ hℓ_nB hℓv_L hℓv_p
    refine ⟨hℓv_L.trans hLstar_D', ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; rw [pow_zero]; exact Nat.modEq_one
    have hℓ_L : ℓ ∣ Lstar := (dvd_pow_self ℓ hv0).trans hℓv_L
    have hℓD' : ℓ ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_L.trans hLstar_D', hD'_pos.ne'⟩
    have hv_le : v ≤ D'.factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization hD'_pos.ne').mp (hℓv_L.trans hLstar_D')
    have hne_ℓ₀ : ℓ ≠ ℓ₀ := fun h => hℓ₀_not_Lstar (h ▸ hℓ_L)
    have hne_r : ¬ (isCaseII = true ∧ ℓ = rd.r) := fun ⟨hC, hEq⟩ => hr_not_Lstar hC (hEq ▸ hℓ_L)
    have h1 := (hb'_crt ℓ hℓD').of_dvd (pow_dvd_pow ℓ hv_le)
    have hc_eq : cLoc ℓ = (hLstar_prime_ex ℓ hℓ hℓ_L).choose := by
      dsimp only [cLoc]; rw [if_neg hne_ℓ₀, if_neg hne_r, dif_pos ⟨hℓ, hℓ_L, hℓ_nB⟩]
    rw [hc_eq] at h1
    set p_star := (hLstar_prime_ex ℓ hℓ hℓ_L).choose
    have hp_star_spec := (hLstar_prime_ex ℓ hℓ hℓ_L).choose_spec
    have hv_le_L : v ≤ Lstar.factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization hLstar_pos.ne').mp hℓv_L
    have hℓv_pstar : ℓ ^ v ∣ p_star ^ 2 - 1 := (pow_dvd_pow ℓ hv_le_L).trans hp_star_spec.2
    have hℓ2 : ℓ ≠ 2 := fun h => hℓ_nB (h ▸ (lp.S_eq_B ▸ lp.two_mem))
    have hℓ_not_gD : ℓ ∉ (lp.g * (lp.B / lp.g)).primeFactors := by
      rwa [Nat.mul_div_cancel' lp.g_dvd_B]
    have hm_p := rd.hmem p hp
    have hm_pstar := rd.hmem p_star hp_star_spec.1
    have hsign_of : ∀ {q : ℕ}, q ∈ rd.F ∪ rd.P_rem →
        ℓ ∣ q ^ 2 - 1 → if rd.σ ℓ then ℓ ∣ q - 1 else ℓ ∣ q + 1 := fun {q} hq hqd => by
      have hmq := rd.hmem q hq
      have hfac := Williams.Local.prod_neighbors hmq.1.one_lt.le
      rw [← hfac] at hqd
      have hℓ_gt2 : 2 < ℓ := by have := hℓ.two_le; omega
      rcases hℓ.dvd_mul.mp hqd with hsub | hadd
      · have hs := hmq.2.2.2.2.1 ℓ
          (Nat.mem_primeFactors.mpr ⟨hℓ, hsub, by have := hmq.1.two_le; omega⟩) hℓ_gt2 hℓ_not_gD
        simpa only [hs, ↓reduceIte] using hsub
      · have hs := hmq.2.2.2.2.2.1 ℓ
          (Nat.mem_primeFactors.mpr ⟨hℓ, hadd, by omega⟩) hℓ_gt2 hℓ_not_gD
        simpa only [hs, Bool.false_eq_true, ↓reduceIte] using hadd
    exact h1.trans (odd_prime_sign_align hℓ hℓ2 hm_pstar.1 hm_p.1 (rd.σ ℓ)
      (hsign_of hp_star_spec.1) (hsign_of hp) hℓv_pstar hℓv_p)
  refine ⟨ℓ₀, D', b', hℓ₀_pr, hℓ₀_gt_2x, hℓ₀_le_4x, hD'_ge3, hb'_cop, hB_D', hf_D', hr_D', hℓ₀_D',
    hb'_B, hp_ref_f, hb'_ℓ₀, hb'_r, hD'_log, ?_, ?_⟩
  · intro p hp ℓ hℓ hℓ_nB
    exact halign p (Finset.mem_union_left _ hp) ((p ^ 2 - 1).factorization ℓ) ℓ hℓ hℓ_nB
      ((Nat.ordProj_dvd (p ^ 2 - 1) ℓ).trans ((Finset.dvd_lcm hp).trans (Nat.dvd_lcm_left _ _)))
      (Nat.ordProj_dvd (p ^ 2 - 1) ℓ)
  · intro p hp ℓ hℓ hℓ_nB
    have hpr := (rd.hmem p (Finset.mem_union_right _ hp)).1
    have hQ_dvd : bigPart x H₀ γ p ∣ p ^ 2 - 1 :=
      (bigPart_dvd x H₀ γ p).trans (by rw [← Williams.Local.prod_neighbors hpr.one_lt.le]; exact dvd_mul_left _ _)
    exact halign p (Finset.mem_union_right _ hp)
      (((p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ) ℓ hℓ hℓ_nB
      ((Nat.ordProj_dvd _ ℓ).trans ((Finset.dvd_lcm hp).trans (Nat.dvd_lcm_right _ _)))
      ((Nat.ordProj_dvd _ ℓ).trans (Nat.div_dvd_of_dvd hQ_dvd))

/-- **Section 9.2 actual modulus `M = lcm(lcm(B, r), p₀² - 1)` (`frob_modulus_props`)**:
Verifies `p₀ > 2 x`, `L ∣ M`, `log M ≤ log B + log r + 2 log p₀`, and full alignment
`p₀ ≡ p` modulo `p² - 1` (for `p ∈ F`) and `(p² - 1) / Q_p` (for `p ∈ P_rem`). -/
private lemma frob_modulus_props
    {lp : LocalPrescription 1 3} {b : ℕ} (hb : b ∈ lp.Ω) (hBH : lp.B = lp.H)
    {x α γ H₀ : ℝ} {isCaseII : Bool} {d₀ : ℕ}
    (rd : ReserveData x lp.g (lp.B / lp.g) α γ H₀ isCaseII d₀)
    {ℓ₀ D' b' p₀ p_ref t_r : ℕ}
    (hp_ref : p_ref ∈ rd.F)
    (hCaseI : isCaseII = false → rd.r = 1)
    (hCaseII : isCaseII = true → rd.r.Prime ∧ 2 < rd.r ∧ rd.r ∣ t_r ^ 2 + 1 ∧
      ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ t_r [MOD rd.r])
    (hℓ₀_gt : 2 * x < (ℓ₀ : ℝ)) (hℓ₀_D' : ℓ₀ ∣ D') (hB_D' : lp.B ∣ D')
    (hb'_B : b' ≡ b [MOD lp.B]) (hb'_ℓ₀ : b' ≡ 1 [MOD ℓ₀])
    (hlist_B : ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ b [MOD lp.B])
    (hF_align : ∀ p ∈ rd.F, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ ((p ^ 2 - 1).factorization ℓ) ∣ D' ∧ b' ≡ p [MOD ℓ ^ ((p ^ 2 - 1).factorization ℓ)])
    (hP_align : ∀ p ∈ rd.P_rem, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
      ℓ ^ (((p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ) ∣ D' ∧
      b' ≡ p [MOD ℓ ^ (((p ^ 2 - 1) / bigPart x H₀ γ p).factorization ℓ)])
    (hp₀_pr : p₀.Prime) (hp₀_mod : p₀ ≡ b' [MOD D']) :
    let M : ℕ := Nat.lcm (Nat.lcm lp.B rd.r) (p₀ ^ 2 - 1)
    2 * x < (p₀ : ℝ) ∧ 0 < M ∧ lp.B ∣ M ∧ rd.r ∣ M ∧ p₀ ^ 2 - 1 ∣ M ∧ rd.L ∣ M ∧
    Real.log (M : ℝ) ≤ Real.log (lp.B : ℝ) + Real.log (rd.r : ℝ) + 2 * Real.log (p₀ : ℝ) ∧
    (∀ p ∈ rd.F, p ^ 2 - 1 ∣ M ∧ p₀ ≡ p [MOD p ^ 2 - 1]) ∧
    (∀ p ∈ rd.P_rem, (p ^ 2 - 1) / bigPart x H₀ γ p ∣ M ∧
      p₀ ≡ p [MOD (p ^ 2 - 1) / bigPart x H₀ γ p]) := by
  intro M
  have hp₀_gt_2x : 2 * x < (p₀ : ℝ) := by
    have hmod : p₀ ≡ 1 [MOD ℓ₀] := (hp₀_mod.of_dvd hℓ₀_D').trans hb'_ℓ₀
    have hd : ℓ₀ ∣ p₀ - 1 := (Nat.modEq_iff_dvd' hp₀_pr.one_lt.le).mp hmod.symm
    have hle : ℓ₀ ≤ p₀ - 1 := Nat.le_of_dvd (by have := hp₀_pr.two_le; omega) hd
    have hcast : (ℓ₀ : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast (show ℓ₀ ≤ p₀ by omega)
    linarith only [hℓ₀_gt, hcast]
  have hp₀_sq_pos : 0 < p₀ ^ 2 - 1 := by
    have := hp₀_pr.two_le
    have : 4 ≤ p₀ ^ 2 := by nlinarith
    omega
  have hr_pos : 0 < rd.r := Nat.pos_of_dvd_of_pos (rd.hL_eq ▸ dvd_mul_left rd.r rd.A₀) rd.hL_pos
  have hM_pos : 0 < M := Nat.lcm_pos (Nat.lcm_pos lp.B_pos hr_pos) hp₀_sq_pos
  have hB_M : lp.B ∣ M := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hr_M : rd.r ∣ M := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hp₀sq_M : p₀ ^ 2 - 1 ∣ M := Nat.dvd_lcm_right _ _
  have hp₀_B : p₀ ≡ b [MOD lp.B] := (hp₀_mod.of_dvd hB_D').trans hb'_B
  -- Shared prime-power verification for any m ∣ p^2 - 1 (m > 0) with p ∈ F ∪ P_rem
  have hdiv_align : ∀ (p m : ℕ), p ∈ rd.F ∪ rd.P_rem → 0 < m → m ∣ p ^ 2 - 1 →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ lp.B.primeFactors →
        ℓ ^ (m.factorization ℓ) ∣ D' ∧ b' ≡ p [MOD ℓ ^ (m.factorization ℓ)]) →
      m ∣ M ∧ p₀ ≡ p [MOD m] := by
    intro p m hp hm_pos hm_dvd hnonB
    have hpr := (rd.hmem p hp).1
    have hp_sq_pos : 0 < p ^ 2 - 1 := by
      have := hpr.two_le
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    have hfac_le : ∀ ℓ : ℕ, ℓ.Prime →
        ℓ ^ (m.factorization ℓ) ∣ M ∧ p₀ ≡ p [MOD ℓ ^ (m.factorization ℓ)] := by
      intro ℓ hℓ
      by_cases hℓB : ℓ ∈ lp.B.primeFactors
      · have hp_B : p ≡ b [MOD lp.B] := hlist_B p hp
        have hperm := lp.permit b hb p hpr (Or.inl hp_B)
        have hmNu_eq : mNu 1 p = p ^ 2 - 1 := by simp [mNu]
        have hsp_dvd : sPart lp.S (p ^ 2 - 1) ∣ lp.B := by
          rw [hBH, ← hmNu_eq]; exact hperm.1
        have hℓS : ℓ ∈ lp.S := lp.S_eq_B ▸ hℓB
        have h1 : m.factorization ℓ ≤ (p ^ 2 - 1).factorization ℓ :=
          (Nat.factorization_le_iff_dvd hm_pos.ne' hp_sq_pos.ne').mpr hm_dvd ℓ
        have h2 : (p ^ 2 - 1).factorization ℓ ≤ lp.B.factorization ℓ := by
          have hsp_pos : 0 < sPart lp.S (p ^ 2 - 1) :=
            Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos _
          have h3 := (Nat.factorization_le_iff_dvd hsp_pos.ne' lp.B_pos.ne').mpr hsp_dvd ℓ
          rwa [sPart_factorization_eq hℓS hℓ] at h3
        have hpow_B : ℓ ^ (m.factorization ℓ) ∣ lp.B :=
          (pow_dvd_pow ℓ (h1.trans h2)).trans (Nat.ordProj_dvd lp.B ℓ)
        exact ⟨hpow_B.trans hB_M, (hp₀_B.trans hp_B.symm).of_dvd hpow_B⟩
      · obtain ⟨hdD', hmod_b'⟩ := hnonB ℓ hℓ hℓB
        have hmod : p₀ ≡ p [MOD ℓ ^ (m.factorization ℓ)] := (hp₀_mod.of_dvd hdD').trans hmod_b'
        have hsq_mod : p₀ ^ 2 - 1 ≡ p ^ 2 - 1 [MOD ℓ ^ (m.factorization ℓ)] := by
          have hsq := hmod.pow 2
          have h1 : p₀ ^ 2 - 1 + 1 = p₀ ^ 2 := by
            have := hp₀_pr.two_le
            have : 4 ≤ p₀ ^ 2 := by nlinarith
            omega
          have h2 : p ^ 2 - 1 + 1 = p ^ 2 := by
            have := hpr.two_le
            have : 4 ≤ p ^ 2 := by nlinarith
            omega
          exact Nat.ModEq.add_right_cancel' 1 (by rw [h1, h2]; exact hsq)
        have hpow_p0 : ℓ ^ (m.factorization ℓ) ∣ p₀ ^ 2 - 1 :=
          (hsq_mod.dvd_iff dvd_rfl).mpr ((Nat.ordProj_dvd m ℓ).trans hm_dvd)
        exact ⟨hpow_p0.trans hp₀sq_M, hmod⟩
    have hm_prod : ∏ ℓ ∈ m.primeFactors, ℓ ^ (m.factorization ℓ) = m := by
      have h := Nat.prod_factorization_pow_eq_self hm_pos.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h
    refine ⟨(Nat.factorization_le_iff_dvd hm_pos.ne' hM_pos.ne').mp fun ℓ => ?_, ?_⟩
    · by_cases hℓ : ℓ.Prime
      · exact (hℓ.pow_dvd_iff_le_factorization hM_pos.ne').mp (hfac_le ℓ hℓ).1
      · rw [Nat.factorization_eq_zero_of_not_prime m hℓ]; exact Nat.zero_le _
    · rw [← hm_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
      exact fun ℓ hℓ => (hfac_le ℓ (Nat.prime_of_mem_primeFactors hℓ)).2
  have hF_M : ∀ p ∈ rd.F, p ^ 2 - 1 ∣ M ∧ p₀ ≡ p [MOD p ^ 2 - 1] := fun p hp => by
    have hpr := (rd.hmem p (Finset.mem_union_left _ hp)).1
    have hpos : 0 < p ^ 2 - 1 := by
      have := hpr.two_le
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    exact hdiv_align p (p ^ 2 - 1) (Finset.mem_union_left _ hp) hpos dvd_rfl (hF_align p hp)
  have hP_M : ∀ p ∈ rd.P_rem, (p ^ 2 - 1) / bigPart x H₀ γ p ∣ M ∧
      p₀ ≡ p [MOD (p ^ 2 - 1) / bigPart x H₀ γ p] := fun p hp => by
    have hpr := (rd.hmem p (Finset.mem_union_right _ hp)).1
    have hQ_dvd : bigPart x H₀ γ p ∣ p ^ 2 - 1 :=
      (bigPart_dvd x H₀ γ p).trans (by rw [← Williams.Local.prod_neighbors hpr.one_lt.le]; exact dvd_mul_left _ _)
    have hpos : 0 < (p ^ 2 - 1) / bigPart x H₀ γ p := by
      have h2 := hpr.two_le; have h4 : 4 ≤ p ^ 2 := by nlinarith
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hQ_dvd) (bigPart_pos x H₀ γ p)
    exact hdiv_align p _ (Finset.mem_union_right _ hp) hpos (Nat.div_dvd_of_dvd hQ_dvd) (hP_align p hp)
  have hL_M : rd.L ∣ M := by
    rw [rd.hL_eq]
    have hm_ref := rd.hmem p_ref (Finset.mem_union_left _ hp_ref)
    have hA₀_dvd_ref : rd.A₀ ∣ p_ref ^ 2 - 1 := by
      rw [← hm_ref.2.2.2.2.2.2.1]
      exact (intervalPart_dvd (Nat.succ_ne_zero p_ref)).trans
        (by rw [← Williams.Local.prod_neighbors hm_ref.1.one_lt.le]; exact dvd_mul_left _ _)
    have hA₀_M : rd.A₀ ∣ M := hA₀_dvd_ref.trans (hF_M p_ref hp_ref).1
    have hcop_Ar : Nat.Coprime rd.A₀ rd.r := by
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · rw [hCaseI hC]; exact Nat.coprime_one_right _
      · obtain ⟨hr_pr, hr2, hr_sq, hr_list⟩ := hCaseII hC
        refine (hr_pr.coprime_iff_not_dvd.mpr fun hd => ?_).symm
        have h1 : rd.r ∣ p_ref ^ 2 - 1 := hd.trans hA₀_dvd_ref
        have h2 : rd.r ∣ p_ref ^ 2 + 1 :=
          (((hr_list p_ref (Finset.mem_union_left _ hp_ref)).pow 2).add_right 1).dvd_iff dvd_rfl |>.mpr hr_sq
        have hge : 1 ≤ p_ref ^ 2 := by have := hm_ref.1.one_lt; nlinarith
        have heq : p_ref ^ 2 + 1 = (p_ref ^ 2 - 1) + 2 := by omega
        have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right h1).mp (heq ▸ h2))
        omega
    exact hcop_Ar.mul_dvd_of_dvd_of_dvd hA₀_M hr_M
  have hM_log : Real.log (M : ℝ) ≤ Real.log (lp.B : ℝ) + Real.log (rd.r : ℝ) + 2 * Real.log (p₀ : ℝ) := by
    have hlcm_le : ∀ a b : ℕ, 0 < a → 0 < b → Nat.lcm a b ≤ a * b := fun a b ha hb =>
      Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    have h1 : M ≤ lp.B * rd.r * p₀ ^ 2 := by
      have ha := hlcm_le (Nat.lcm lp.B rd.r) (p₀ ^ 2 - 1) (Nat.lcm_pos lp.B_pos hr_pos) hp₀_sq_pos
      have hb' := hlcm_le lp.B rd.r lp.B_pos hr_pos
      calc M ≤ Nat.lcm lp.B rd.r * (p₀ ^ 2 - 1) := ha
        _ ≤ (lp.B * rd.r) * (p₀ ^ 2 - 1) := Nat.mul_le_mul_right _ hb'
        _ ≤ (lp.B * rd.r) * p₀ ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (M : ℝ) ≤ (lp.B : ℝ) * (rd.r : ℝ) * (p₀ : ℝ) ^ 2 := by exact_mod_cast h1
    calc Real.log (M : ℝ)
        ≤ Real.log ((lp.B : ℝ) * (rd.r : ℝ) * (p₀ : ℝ) ^ 2) :=
          Real.log_le_log (Nat.cast_pos.mpr hM_pos) h2
      _ = Real.log (lp.B : ℝ) + Real.log (rd.r : ℝ) + 2 * Real.log (p₀ : ℝ) := by
          rw [Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr lp.B_pos.ne') (Nat.cast_ne_zero.mpr hr_pos.ne'))
              (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp₀_pr.ne_zero)),
            Real.log_mul (Nat.cast_ne_zero.mpr lp.B_pos.ne') (Nat.cast_ne_zero.mpr hr_pos.ne'),
            Real.log_pow]
          push_cast; ring
  exact ⟨hp₀_gt_2x, hM_pos, hB_M, hr_M, hp₀sq_M, hL_M, hM_log, hF_M, hP_M⟩

/-- **Section 9.3 output verification (`verify_frob_williams_output`)**:
Given the assembled `v_set` and `u_set` (`(∏ v_set) * (∏ u_set) ≡ 1 [MOD M]`), proves
that `n = p₀ * (∏ v_set) * (∏ u_set)` satisfies `IsFullWilliams n`, the prescribed
progressions `b mod B` and (in Case II) `t_r mod r`, prime-factor decomposition,
exact discard count `(t_init \ v₀).card + (v₀ \ v_set).card`, and log size bounds. -/
private lemma verify_frob_williams_output
    {lp : LocalPrescription 1 3} {b : ℕ} (hb : b ∈ lp.Ω)
    {x γ H₀ : ℝ} {isCaseII : Bool} {r t_r M p₀ : ℕ}
    (hx100 : 100 ≤ x)
    (hB_M : lp.B ∣ M) (hr_M : r ∣ M) (hp₀sq_M : p₀ ^ 2 - 1 ∣ M)
    (hp₀_pr : p₀.Prime) (hp₀_gt : 2 * x < (p₀ : ℝ))
    (hp₀_B : p₀ ≡ b [MOD lp.B]) (hp₀_r : isCaseII = true → p₀ ≡ t_r [MOD r])
    {v_set u_set B_pool v₀ t_init : Finset ℕ}
    (hv_pr : ∀ p ∈ v_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B] ∧
      (isCaseII = true → p ≡ t_r [MOD r]))
    (hu_pr : ∀ p ∈ u_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B] ∧
      (isCaseII = true → p ≡ t_r [MOD r]))
    (hdisj_vu : Disjoint v_set u_set) (hu_ne : u_set.Nonempty)
    (hv_card : v_set.card = v₀.card)
    (hv₀_sub_t : v₀ ⊆ t_init) (ht_sub_B : t_init ⊆ B_pool)
    (hB_range : ∀ p ∈ B_pool, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x)
    (hdisj_Bu : Disjoint B_pool u_set)
    (hv_diff_out : Disjoint (v_set \ v₀) B_pool)
    (hv_M : ∀ p ∈ v_set, p ^ 2 - 1 ∣ M ∧ p₀ ≡ p [MOD p ^ 2 - 1])
    (hu_M : ∀ p ∈ u_set, (p ^ 2 - 1) / bigPart x H₀ γ p ∣ M ∧
      p₀ ≡ p [MOD (p ^ 2 - 1) / bigPart x H₀ γ p])
    (hu_Q_sqf : ∀ p ∈ u_set, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ bigPart x H₀ γ p → 2 < ℓ ∧ ¬ ℓ ^ 2 ∣ p + 1)
    (hvu_modM : (∏ p ∈ v_set, (p : ZMod M)) * (∏ p ∈ u_set, (p : ZMod M)) = (1 : ZMod M))
    (hu_Q_dvd : ∀ p ∈ u_set, bigPart x H₀ γ p ∣ p₀ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) + 1) :
    let n : ℕ := p₀ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q)
    IsFullWilliams n ∧
    n.primeFactors = insert p₀ (v_set ∪ u_set) ∧
    n ≡ b [MOD lp.B] ∧
    (isCaseII = true → n ≡ t_r [MOD r]) ∧
    n.primeFactors ∩ B_pool ⊆ t_init ∧
    (t_init \ (n.primeFactors ∩ B_pool)).card = (t_init \ v₀).card + (v₀ \ v_set).card ∧
    (v₀.card : ℝ) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ Real.log (p₀ : ℝ) + ((v₀.card + u_set.card : ℕ) : ℝ) * Real.log x := by
  intro n
  have hxpos : 0 < x := by linarith only [hx100]
  have hv_pos : 0 < ∏ q ∈ v_set, q := Finset.prod_pos fun q hq => (hv_pr q hq).1.pos
  have hu_pos : 0 < ∏ q ∈ u_set, q := Finset.prod_pos fun q hq => (hu_pr q hq).1.pos
  have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos hp₀_pr.pos hv_pos) hu_pos
  have hp₀_not_vu : p₀ ∉ v_set ∪ u_set := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · linarith only [hp₀_gt, (hv_pr p₀ h).2.2.1, hx100]
    · linarith only [hp₀_gt, (hu_pr p₀ h).2.2.1, hx100]
  set S_all : Finset ℕ := insert p₀ (v_set ∪ u_set)
  have hS_pr : ∀ q ∈ S_all, q.Prime := fun q hq => by
    rcases Finset.mem_insert.mp hq with rfl | hvu
    · exact hp₀_pr
    · rcases Finset.mem_union.mp hvu with hv | hu
      · exact (hv_pr q hv).1
      · exact (hu_pr q hu).1
  have hn_eq_prod : n = ∏ q ∈ S_all, q := by
    dsimp only [n, S_all]
    rw [Finset.prod_insert hp₀_not_vu, Finset.prod_union hdisj_vu, mul_assoc]
  have hn_sqf : Squarefree n := by
    rw [hn_eq_prod]
    exact AstraShunia.distinct_prime_product_squarefree S_all hS_pr
  have hn_pf : n.primeFactors = S_all := by
    rw [hn_eq_prod]
    ext q
    simp only [Nat.mem_primeFactors, ne_eq, Finset.prod_eq_zero_iff, not_exists, not_and]
    constructor
    · rintro ⟨hq, hqd, _⟩
      obtain ⟨r', hr', hqr'⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
      exact ((Nat.prime_dvd_prime_iff_eq hq (hS_pr r' hr')).mp hqr') ▸ hr'
    · intro hq
      exact ⟨hS_pr q hq, Finset.dvd_prod_of_mem id hq, fun r' hr' => (hS_pr r' hr').ne_zero⟩
  have hn_card_ge2 : 2 ≤ S_all.card := by
    dsimp only [S_all]
    rw [Finset.card_insert_of_notMem hp₀_not_vu, Finset.card_union_of_disjoint hdisj_vu]
    have := hu_ne.card_pos; omega
  have hn_gt1 : 1 < n := by
    obtain ⟨u, hu⟩ := hu_ne
    have h1 : p₀ * u ≤ n := by
      have hd : p₀ * u ∣ n := by
        rw [hn_eq_prod]
        have hcop : Nat.Coprime p₀ u :=
          (Nat.coprime_primes hp₀_pr (hu_pr u hu).1).mpr fun hEq =>
            hp₀_not_vu (Finset.mem_union_right _ (hEq ▸ hu))
        exact hcop.mul_dvd_of_dvd_of_dvd (Finset.dvd_prod_of_mem id (Finset.mem_insert_self _ _))
          (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)))
      exact Nat.le_of_dvd hn_pos hd
    have := hp₀_pr.two_le; have := (hu_pr u hu).1.two_le; nlinarith
  have hn_not_pr : ¬ n.Prime := fun hpr => by
    have h1 : n.primeFactors.card = 1 := by rw [hpr.primeFactors]; simp
    rw [hn_pf] at h1; omega
  have h2B : 2 ∣ lp.B := Nat.dvd_of_mem_primeFactors (lp.S_eq_B ▸ lp.two_mem)
  have hb_odd : Odd b := Nat.coprime_two_right.mp ((lp.Ω_coprime b hb).coprime_dvd_right h2B)
  have hn_odd : Odd n := by
    rw [hn_eq_prod]
    exact Finset.prod_induction _ Odd (fun _ _ ha hb' => ha.mul hb') odd_one fun q hq => by
      have hqB : q ≡ b [MOD lp.B] := by
        rcases Finset.mem_insert.mp hq with rfl | hvu
        · exact hp₀_B
        · rcases Finset.mem_union.mp hvu with hv | hu
          · exact (hv_pr q hv).2.2.2.1
          · exact (hu_pr q hu).2.2.2.1
      have hq2 : q % 2 = b % 2 := hqB.of_dvd h2B
      rw [Nat.odd_iff, hq2]; exact Nat.odd_iff.mp hb_odd
  -- Congruence n ≡ p₀ [MOD M]
  have hvu_nat : (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q) ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast; exact hvu_modM
  have hn_mod_p0 : n ≡ p₀ [MOD M] := by
    dsimp only [n]
    rw [mul_assoc]
    simpa only [mul_one] using hvu_nat.mul_left p₀
  have hn_B : n ≡ b [MOD lp.B] := (hn_mod_p0.of_dvd hB_M).trans hp₀_B
  have hn_r : isCaseII = true → n ≡ t_r [MOD r] := fun hC => (hn_mod_p0.of_dvd hr_M).trans (hp₀_r hC)
  -- Full Williams condition: ∀ p ∈ n.primeFactors, p^2 - 1 ∣ n - p
  have hfull : IsFullWilliams n := by
    rw [isFullWilliams_iff]
    refine ⟨hn_odd, hn_sqf, hn_gt1, hn_not_pr, fun p hp => ?_⟩
    have hpS : p ∈ S_all := hn_pf ▸ hp
    have hpr := hS_pr p hpS
    have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.modEq_iff_dvd' hp_le_n]
    rcases Finset.mem_insert.mp hpS with rfl | hvu
    · exact (hn_mod_p0.of_dvd hp₀sq_M).symm
    · rcases Finset.mem_union.mp hvu with hv | hu
      · obtain ⟨hdM, halign⟩ := hv_M p hv
        exact ((hn_mod_p0.of_dvd hdM).trans halign).symm
      · obtain ⟨hdM, halign⟩ := hu_M p hu
        set Qp := bigPart x H₀ γ p
        have hQ_dvd : Qp ∣ p ^ 2 - 1 :=
          (bigPart_dvd x H₀ γ p).trans (by rw [← Williams.Local.prod_neighbors hpr.one_lt.le]; exact dvd_mul_left _ _)
        have hcop_Q : Nat.Coprime Qp ((p ^ 2 - 1) / Qp) := by
          refine Nat.coprime_of_dvd fun ℓ hℓ hℓQ hℓD => ?_
          have hsq := hu_Q_sqf p hu ℓ hℓ hℓQ
          have hℓ2_dvd : ℓ ^ 2 ∣ p ^ 2 - 1 := by
            rw [sq, ← Nat.mul_div_cancel' hQ_dvd]
            exact Nat.mul_dvd_mul hℓQ hℓD
          rw [← Williams.Local.prod_neighbors hpr.one_lt.le] at hℓ2_dvd
          have hℓ_not_pm1 : ¬ ℓ ∣ p - 1 := fun hd => by
            have hℓ_pp1 : ℓ ∣ p + 1 := hℓQ.trans (bigPart_dvd x H₀ γ p)
            have heq : p + 1 = (p - 1) + 2 := by have := hpr.one_lt; omega
            have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hd).mp (heq ▸ hℓ_pp1))
            omega
          have hcop_ℓ2 : Nat.Coprime (ℓ ^ 2) (p - 1) := (hℓ.coprime_iff_not_dvd.mpr hℓ_not_pm1).pow_left 2
          exact hsq.2 (hcop_ℓ2.dvd_of_dvd_mul_left hℓ2_dvd)
        rw [← Nat.mul_div_cancel' hQ_dvd, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_Q]
        refine ⟨?_, ((hn_mod_p0.of_dvd hdM).trans halign).symm⟩
        have hQ_n1 : Qp ∣ n + 1 := hu_Q_dvd p hu
        have hQ_p1 : Qp ∣ p + 1 := bigPart_dvd x H₀ γ p
        exact Nat.ModEq.add_right_cancel' 1
          ((Nat.modEq_zero_iff_dvd.mpr hQ_p1).trans (Nat.modEq_zero_iff_dvd.mpr hQ_n1).symm)
  -- Discard accounting: n.primeFactors ∩ B_pool = v₀ ∩ v_set
  have hinter_eq : n.primeFactors ∩ B_pool = v₀ ∩ v_set := by
    rw [hn_pf]
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, S_all]
    constructor
    · rintro ⟨hq0 | hv | hu, hqB⟩
      · rw [hq0] at hqB; linarith only [hp₀_gt, (hB_range p₀ hqB).2, hx100]
      · by_cases hqv₀ : q ∈ v₀
        · exact ⟨hqv₀, hv⟩
        · exact absurd hqB (Finset.disjoint_left.mp hv_diff_out (Finset.mem_sdiff.mpr ⟨hv, hqv₀⟩))
      · exact absurd hu (Finset.disjoint_left.mp hdisj_Bu hqB)
    · rintro ⟨hqv₀, hqv⟩
      exact ⟨Or.inr (Or.inl hqv), ht_sub_B (hv₀_sub_t hqv₀)⟩
  have hinter_sub : n.primeFactors ∩ B_pool ⊆ t_init := by
    rw [hinter_eq]; exact Finset.inter_subset_left.trans hv₀_sub_t
  have hdiff_card : (t_init \ (n.primeFactors ∩ B_pool)).card = (t_init \ v₀).card + (v₀ \ v_set).card := by
    rw [hinter_eq]
    have hunion : t_init \ (v₀ ∩ v_set) = (t_init \ v₀) ∪ (v₀ \ v_set) := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hqt, hnot⟩
        by_cases hqv₀ : q ∈ v₀
        · exact Or.inr ⟨hqv₀, fun hqv => hnot ⟨hqv₀, hqv⟩⟩
        · exact Or.inl ⟨hqt, hqv₀⟩
      · rintro (⟨hqt, hnv₀⟩ | ⟨hqv₀, hnv⟩)
        · exact ⟨hqt, fun h => hnv₀ h.1⟩
        · exact ⟨hv₀_sub_t hqv₀, fun h => hnv h.2⟩
    have hdisj : Disjoint (t_init \ v₀) (v₀ \ v_set) :=
      Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Size bounds
  have hlog_lo : (v₀.card : ℝ) * Real.log (x / 2) ≤ Real.log (n : ℝ) := by
    have hv_prod_ge : (x / 2) ^ v_set.card ≤ ((∏ q ∈ v_set, q : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by linarith only [hx100]) fun q hq => (hv_pr q hq).2.1.le
    have hprod_le_n : ((∏ q ∈ v_set, q : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : (∏ q ∈ v_set, q) ≤ n := Nat.le_of_dvd hn_pos (by
        dsimp only [n]; exact dvd_mul_of_dvd_left (dvd_mul_left _ p₀) _)
      exact_mod_cast h1
    have h1 := Real.log_le_log (pow_pos (by linarith only [hx100]) _) (hv_prod_ge.trans hprod_le_n)
    rw [Real.log_pow, hv_card] at h1
    exact h1
  have hlog_hi : Real.log (n : ℝ) ≤ Real.log (p₀ : ℝ) + ((v₀.card + u_set.card : ℕ) : ℝ) * Real.log x := by
    have hv_le : ((∏ q ∈ v_set, q : ℕ) : ℝ) ≤ x ^ v_set.card := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq => (hv_pr q hq).2.2.1
    have hu_le : ((∏ q ∈ u_set, q : ℕ) : ℝ) ≤ x ^ u_set.card := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq => (hu_pr q hq).2.2.1
    have hn_le : (n : ℝ) ≤ (p₀ : ℝ) * x ^ (v₀.card + u_set.card) := by
      have hcast : (n : ℝ) = (p₀ : ℝ) * ((∏ q ∈ v_set, q : ℕ) : ℝ) * ((∏ q ∈ u_set, q : ℕ) : ℝ) := by
        dsimp only [n]; push_cast; rfl
      rw [hcast, pow_add, ← hv_card, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg p₀)) hu_le
        (Nat.cast_nonneg _) (by positivity)
    calc Real.log (n : ℝ)
        ≤ Real.log ((p₀ : ℝ) * x ^ (v₀.card + u_set.card)) :=
          Real.log_le_log (Nat.cast_pos.mpr hn_pos) hn_le
      _ = Real.log (p₀ : ℝ) + ((v₀.card + u_set.card : ℕ) : ℝ) * Real.log x := by
          rw [Real.log_mul (Nat.cast_ne_zero.mpr hp₀_pr.ne_zero) (pow_ne_zero _ hxpos.ne'), Real.log_pow]
  exact ⟨hfull, hn_pf, hn_B, hn_r, hinter_sub, hdiff_card, hlog_lo, hlog_hi⟩

/-! ### Part 3: Unified Section 9.3 assembler (`frob_assemble_from_window`) -/

/-- Pure real-analysis thresholds for `frob_assemble_from_window`. -/
private lemma frob_assemble_arith
    {γ H₀ R₁ c_w C_ch C_rep x_base : ℝ} {isCaseII : Bool} {d₀ : ℕ}
    (hγ0 : 0 < γ) (hγ_tiny : γ < 1 / 400000) (_hH₀_ge : 40 ≤ H₀) (_hH₀_lt : H₀ * γ < b0)
    (hR₁ : 2 ≤ R₁) (hc_w : 0 < c_w) (hC_ch : 0 < C_ch) (hC_rep : 0 < C_rep) (hx_base : 100 ≤ x_base) :
    let lam : ℝ := if isCaseII then (3 * (d₀ : ℝ) - 1) * γ else 99 * γ
    let C_Lstar : ℝ := 8 / γ + (if isCaseII then 20 * (d₀ : ℝ) + 2 else 202)
    let C_p0 : ℝ := C_ch * (C_Lstar + 4)
    let C_M : ℝ := 2 * C_p0 + 4
    (isCaseII = true → 40 < d₀ ∧ H₀ = 4 * (d₀ : ℝ)) →
    ∃ x₀ : ℝ, x_base ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        100 ≤ x ∧
        2 ≤ Real.log x ∧
        2 ≤ x ^ (γ / 5000) ∧
        2 ≤ x ^ (γ / 20) ∧
        (Real.log x) ^ (R₁ + 1) / c_w ≤ x ^ (γ / 1000) ∧
        (Real.log x) ^ R₁ < x / 2 ∧
        (Real.log x) ^ R₁ < x ^ (40 * γ) ∧
        x ^ (40 * γ) < x / 2 ∧
        2 * x ^ (γ / 2500) ≤ x ^ (γ / 1000) ∧
        2 * x ^ (γ / 2500) ≤ x / 2 ∧
        2 * x ^ (γ / 2500) < x ^ (40 * γ) ∧
        Real.log (max 2 (x ^ (γ / 5000))) + Real.log (max 2 (x ^ (γ / 5000))) +
          Real.log ((Real.log x) ^ R₁) + Real.log (2 * x ^ (γ / 2500)) +
          Real.log (x ^ (1 / 2 : ℝ)) + Real.log (4 * x + 4) ≤ 3 * x ^ γ ∧
        Real.log ((Real.log x) ^ R₁) + Real.log (x ^ (1 / 2 : ℝ)) ≤ 4 * x ^ γ ∧
        132 * x ^ (γ / 100) + 1 ≤ x ^ (2 * γ) ∧
        132 * x ^ (γ / 100) + 1 ≤ x ^ (22 * γ) ∧
        2 * C_M * x ^ γ + x ^ lam / 3 + 2 ≤ x ^ lam - 1 ∧
        C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ (1 / 2 : ℝ) * x ^ lam ∧
        (C_p0 + 2) * x ^ (2 * γ) ≤ (C_p0 + 3) * x ^ (2 * γ) := by
  intro lam C_Lstar C_p0 C_M hd₀_case
  have hlam_ge99 : 99 * γ ≤ lam := by
    dsimp only [lam]
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · simp [hC]
    · simp only [hC, ↓reduceIte]
      have hd : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (hd₀_case hC).1
      nlinarith only [hd, hγ0]
  have hCL_pos : 0 < C_Lstar := by
    dsimp only [C_Lstar]; split_ifs <;> positivity
  have hCp0_pos : 0 < C_p0 := mul_pos hC_ch (by linarith only [hCL_pos])
  have hCM_pos : 0 < C_M := by dsimp only [C_M]; linarith only [hCp0_pos]
  set ε : ℝ := γ / 5000
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  let K_m : ℝ := max (max (max 100000 (1 / c_w + 100)) (max (C_M + C_rep + 100) (100 / ε)))
    (((R₁ + 1) / ε) ^ (R₁ + 1) + 100)
  have hKm_pos : 0 < K_m := by
    have : (100000 : ℝ) ≤ K_m := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith
  let x₀ : ℝ := max x_base (K_m ^ (1 / ε))
  refine ⟨x₀, le_max_left _ _, fun x hx => ?_⟩
  have hx100 : 100 ≤ x := hx_base.trans ((le_max_left _ _).trans hx)
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hxε : K_m ≤ x ^ ε := by
    have h1 : K_m ^ (1 / ε) ≤ x := (le_max_right _ _).trans hx
    calc K_m = (K_m ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hKm_pos.le, one_div_mul_cancel hε0.ne', Real.rpow_one]
      _ ≤ x ^ ε := Real.rpow_le_rpow (by positivity) h1 hε0.le
  have hKm_100k : (100000 : ℝ) ≤ K_m := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hKm_cw : 1 / c_w + 100 ≤ K_m := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hKm_C : C_M + C_rep + 100 ≤ K_m := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKm_inv : 100 / ε ≤ K_m := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKm_pow : ((R₁ + 1) / ε) ^ (R₁ + 1) + 100 ≤ K_m := le_max_right _ _
  have hxε_100k : (100000 : ℝ) ≤ x ^ ε := hKm_100k.trans hxε
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → x ^ a ≤ x ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hx_ge1 hab
  have hpow_sep : ∀ {a b : ℝ}, a + ε ≤ b → 100000 * x ^ a ≤ x ^ b := fun {a b} hab => by
    calc 100000 * x ^ a ≤ x ^ ε * x ^ a := mul_le_mul_of_nonneg_right hxε_100k (by positivity)
      _ = x ^ (a + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
      _ ≤ x ^ b := hpow_mono hab
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 2 ≤ 100 := by
      have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 2 = Real.exp (((2 : ℕ) : ℝ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le this 2
        _ ≤ 100 := by norm_num
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) (h1.trans hx100))
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hlogx_le_2ε : Real.log x ≤ x ^ (2 * ε) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)
    rw [Real.log_rpow hxpos] at h1
    have h2 : 1 / ε ≤ x ^ ε :=
      ((div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 100) hε0.le).trans hKm_inv).trans hxε
    calc Real.log x = (1 / ε) * (ε * Real.log x) := by field_simp [hε0.ne']
      _ ≤ (1 / ε) * x ^ ε := mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
      _ ≤ x ^ ε * x ^ ε := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = x ^ (2 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hlogR1_le : (Real.log x) ^ (R₁ + 1) ≤ x ^ (3 * ε) := by
    have h1 : Real.log x ≤ ((R₁ + 1) / ε) * x ^ (ε / (R₁ + 1)) := by
      have ha := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (ε / (R₁ + 1)))
      rw [Real.log_rpow hxpos] at ha
      calc Real.log x = ((R₁ + 1) / ε) * ((ε / (R₁ + 1)) * Real.log x) := by
            field_simp [hε0.ne', (show R₁ + 1 ≠ 0 by linarith)]
        _ ≤ ((R₁ + 1) / ε) * x ^ (ε / (R₁ + 1)) := mul_le_mul_of_nonneg_left (by linarith only [ha]) (by positivity)
    calc (Real.log x) ^ (R₁ + 1)
        ≤ (((R₁ + 1) / ε) * x ^ (ε / (R₁ + 1))) ^ (R₁ + 1) :=
          Real.rpow_le_rpow hlogx_pos.le h1 (by linarith only [hR₁])
      _ = ((R₁ + 1) / ε) ^ (R₁ + 1) * x ^ ε := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hxpos.le,
            div_mul_cancel₀ _ (by linarith only [hR₁])]
      _ ≤ x ^ ε * x ^ ε := mul_le_mul_of_nonneg_right ((by linarith only [hKm_pow] : ((R₁ + 1) / ε) ^ (R₁ + 1) ≤ K_m).trans hxε) (by positivity)
      _ = x ^ (2 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (3 * ε) := hpow_mono (by linarith only [hε0])
  have hlogR_le : (Real.log x) ^ R₁ ≤ x ^ (3 * ε) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) (by linarith : R₁ ≤ R₁ + 1)).trans hlogR1_le
  have hcw_bd : (Real.log x) ^ (R₁ + 1) / c_w ≤ x ^ (γ / 1000) := by
    have hcw : 1 / c_w ≤ x ^ ε := (by linarith only [hKm_cw] : 1 / c_w ≤ K_m).trans hxε
    calc (Real.log x) ^ (R₁ + 1) / c_w
        = (Real.log x) ^ (R₁ + 1) * (1 / c_w) := by ring
      _ ≤ x ^ (3 * ε) * x ^ ε := mul_le_mul hlogR1_le hcw (by positivity) (by positivity)
      _ = x ^ (4 * ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ (γ / 1000) := hpow_mono (by dsimp only [ε]; linarith only [hγ0])
  have hlogR_lt_40γ : (Real.log x) ^ R₁ < x ^ (40 * γ) := by
    have h1 := hpow_sep (a := 3 * ε) (b := 40 * γ) (by dsimp only [ε]; linarith only [hγ0])
    have hp := Real.rpow_pos_of_pos hxpos (3 * ε)
    linarith only [hlogR_le, h1, hp]
  have h40γ_lt_half : x ^ (40 * γ) < x / 2 := by
    have h1 := hpow_sep (a := 40 * γ) (b := 1) (by dsimp only [ε]; linarith only [hγ_tiny])
    rw [Real.rpow_one] at h1
    linarith only [h1, Real.rpow_pos_of_pos hxpos (40 * γ)]
  have h2_2500_1000 : 2 * x ^ (γ / 2500) ≤ x ^ (γ / 1000) := by
    have h1 := hpow_sep (a := γ / 2500) (b := γ / 1000) (by dsimp only [ε]; linarith only [hγ0])
    linarith only [h1, Real.rpow_pos_of_pos hxpos (γ / 2500)]
  have h2_2500_40γ : 2 * x ^ (γ / 2500) < x ^ (40 * γ) := by
    have h1 := hpow_sep (a := γ / 2500) (b := 40 * γ) (by dsimp only [ε]; linarith only [hγ0])
    linarith only [h1, Real.rpow_pos_of_pos hxpos (γ / 2500)]
  have hlog_sum_3 : Real.log (max 2 (x ^ (γ / 5000))) + Real.log (max 2 (x ^ (γ / 5000))) +
      Real.log ((Real.log x) ^ R₁) + Real.log (2 * x ^ (γ / 2500)) +
      Real.log (x ^ (1 / 2 : ℝ)) + Real.log (4 * x + 4) ≤ 3 * x ^ γ := by
    have hmax_eq : max 2 (x ^ (γ / 5000)) = x ^ (γ / 5000) := max_eq_right (by linarith only [hxε_100k] : (2 : ℝ) ≤ x ^ ε)
    rw [hmax_eq]
    have ha : Real.log (x ^ (γ / 5000)) ≤ Real.log x := by
      rw [Real.log_rpow hxpos]; nlinarith only [hγ_tiny, hlogx_pos]
    have hb : Real.log ((Real.log x) ^ R₁) ≤ Real.log x :=
      (Real.log_le_log (by positivity) (hlogR_lt_40γ.le.trans (h40γ_lt_half.le.trans (by linarith only [hx100]))))
    have hc : Real.log (2 * x ^ (γ / 2500)) ≤ Real.log x :=
      Real.log_le_log (by positivity) (h2_2500_40γ.le.trans (h40γ_lt_half.le.trans (by linarith only [hx100])))
    have hd : Real.log (x ^ (1 / 2 : ℝ)) ≤ Real.log x := by
      rw [Real.log_rpow hxpos]; linarith only [hlogx_pos]
    have he : Real.log (4 * x + 4) ≤ 3 * Real.log x := by
      have hx2 : 100 * x ≤ x ^ 2 := by nlinarith only [hx100]
      have h1 : 4 * x + 4 ≤ x ^ (3 : ℕ) := by rw [pow_succ]; nlinarith only [hx100, hx2]
      exact (Real.log_le_log (by positivity) h1).trans_eq (by rw [Real.log_pow]; norm_num)
    have hlog_γ : Real.log x ≤ (1 / 3 : ℝ) * x ^ γ := by
      have h1 := hpow_sep (a := 2 * ε) (b := γ) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [hlogx_le_2ε, h1, Real.rpow_pos_of_pos hxpos (2 * ε)]
    linarith only [ha, hb, hc, hd, he, hlog_γ, Real.rpow_pos_of_pos hxpos γ]
  have hlog_4γ : Real.log ((Real.log x) ^ R₁) + Real.log (x ^ (1 / 2 : ℝ)) ≤ 4 * x ^ γ := by
    have hb : Real.log ((Real.log x) ^ R₁) ≤ Real.log x :=
      Real.log_le_log (by positivity) (hlogR_lt_40γ.le.trans (h40γ_lt_half.le.trans (by linarith only [hx100])))
    have hd : Real.log (x ^ (1 / 2 : ℝ)) ≤ Real.log x := by
      rw [Real.log_rpow hxpos]; linarith only [hlogx_pos]
    have hlog_γ : Real.log x ≤ x ^ γ := by
      have h1 := hpow_sep (a := 2 * ε) (b := γ) (by dsimp only [ε]; linarith only [hγ0])
      linarith only [hlogx_le_2ε, h1, Real.rpow_pos_of_pos hxpos (2 * ε)]
    linarith only [hb, hd, hlog_γ, Real.rpow_pos_of_pos hxpos γ]
  have h132_2γ : 132 * x ^ (γ / 100) + 1 ≤ x ^ (2 * γ) := by
    have h1 := hpow_sep (a := γ / 100) (b := 2 * γ) (by dsimp only [ε]; linarith only [hγ0])
    have hge1 : (1 : ℝ) ≤ x ^ (γ / 100) := Real.one_le_rpow hx_ge1 (by positivity)
    linarith only [h1, hge1]
  have hCM_le_ε : C_M ≤ x ^ ε := (by linarith only [hKm_C, hC_rep] : C_M ≤ K_m).trans hxε
  have hCrep_le_ε : C_rep ≤ x ^ ε := (by linarith only [hKm_C, hCM_pos] : C_rep ≤ K_m).trans hxε
  have hCM_lam : 2 * C_M * x ^ γ ≤ (1 / 4 : ℝ) * x ^ lam := by
    have h1 : 2 * C_M * x ^ γ ≤ 2 * x ^ (γ + ε) := by
      calc 2 * C_M * x ^ γ ≤ 2 * x ^ ε * x ^ γ := by nlinarith only [hCM_le_ε, Real.rpow_pos_of_pos hxpos γ]
        _ = 2 * (x ^ ε * x ^ γ) := by ring
        _ = 2 * x ^ (γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h2 := hpow_sep (a := γ + ε) (b := lam) (by dsimp only [ε]; linarith only [hlam_ge99, hγ0])
    linarith only [h1, h2, Real.rpow_pos_of_pos hxpos (γ + ε)]
  have hCrep_lam : C_rep * x ^ (21 * γ) ≤ (1 / 4 : ℝ) * x ^ lam := by
    have h1 : C_rep * x ^ (21 * γ) ≤ x ^ (21 * γ + ε) := by
      calc C_rep * x ^ (21 * γ) ≤ x ^ ε * x ^ (21 * γ) := mul_le_mul_of_nonneg_right hCrep_le_ε (by positivity)
        _ = x ^ (21 * γ + ε) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h2 := hpow_sep (a := 21 * γ + ε) (b := lam) (by dsimp only [ε]; linarith only [hlam_ge99, hγ0])
    linarith only [h1, h2, Real.rpow_pos_of_pos hxpos (21 * γ + ε)]
  have hlam_ge100 : (100000 : ℝ) ≤ x ^ lam := hxε_100k.trans (hpow_mono (by dsimp only [ε]; linarith only [hlam_ge99, hγ0]))
  refine ⟨hx100, hlogx_ge2,
    (by linarith only [hxε_100k] : (2 : ℝ) ≤ x ^ ε),
    (by linarith only [hxε_100k] : (2 : ℝ) ≤ x ^ ε).trans (hpow_mono (by dsimp only [ε]; linarith only [hγ0])),
    hcw_bd, hlogR_lt_40γ.trans h40γ_lt_half, hlogR_lt_40γ, h40γ_lt_half, h2_2500_1000,
    h2_2500_40γ.le.trans h40γ_lt_half.le, h2_2500_40γ, hlog_sum_3, hlog_4γ,
    h132_2γ, h132_2γ.trans (hpow_mono (by linarith only [hγ0])),
    by linarith only [hCM_lam, hlam_ge100],
    by linarith only [hCrep_lam, hCM_lam],
    by linarith only [Real.rpow_pos_of_pos hxpos (2 * γ)]⟩

/-- Steps 6–7 of `frob_assemble_from_window`: given `B_pool`, `pp`, `p₀`, `M`, `s`, `I`,
builds one full Williams number per `h₀`-subset `t_init ⊆ B_pool` and counts via
`count_reference_choices`. Factored out so the kernel checks each piece swiftly. -/
private lemma frob_assemble_finish
    {x α γ H₀ C_p0 C_M C_rep : ℝ} {isCaseII : Bool} {d₀ : ℕ}
    (hγ0 : 0 < γ) (hH₀_ge : 40 ≤ H₀) (hCp0_pos : 0 < C_p0)
    (hx100 : 100 ≤ x) (hlogx_ge2 : 2 ≤ Real.log x) (hxγ20 : 2 ≤ x ^ (γ / 20))
    (h132_22γ : 132 * x ^ (γ / 100) + 1 ≤ x ^ (22 * γ))
    {lp : LocalPrescription 1 3} {b a : ℕ} (hb : b ∈ lp.Ω)
    {wp : WindowPrimes x lp.g (lp.B / lp.g) a α γ H₀ isCaseII d₀}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {C : ConjClasses (E ≃ₐ[ℚ] E)} {P₀ : Finset ℕ}
    (hP₀_sub : P₀ ⊆ wp.S)
    (hP₀_props : ∀ p ∈ P₀, ¬ p ∣ (NumberField.discr E).natAbs ∧ frobClass E p = C)
    (hwp_B : ∀ p ∈ wp.S, p ≡ b [MOD lp.B])
    {rd : ReserveData x lp.g (lp.B / lp.g) α γ H₀ isCaseII d₀}
    (hrd_r : rd.r = wp.r) (hrd_sub : rd.F ∪ rd.P_rem ⊆ P₀)
    (hCaseII_rd : isCaseII = true → ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ wp.t_r [MOD rd.r])
    {p₀ M : ℕ} (hp₀_pr : p₀.Prime) (hp₀_unram : ¬ p₀ ∣ (NumberField.discr E).natAbs)
    (hp₀_frob : frobClass E p₀ = C) (hp₀_gt_2x : 2 * x < (p₀ : ℝ))
    (hp₀_B : p₀ ≡ b [MOD lp.B]) (hp₀_r : isCaseII = true → p₀ ≡ wp.t_r [MOD rd.r])
    (hlog_p0_bd : Real.log (p₀ : ℝ) ≤ C_p0 * x ^ γ)
    (hM_pos : 0 < M) (hB_M : lp.B ∣ M) (hr_M : rd.r ∣ M) (hp₀sq_M : p₀ ^ 2 - 1 ∣ M)
    (hL_M : rd.L ∣ M) (_hM_log_CM : Real.log (M : ℝ) ≤ C_M * x ^ γ)
    (hF_M : ∀ p ∈ rd.F, p ^ 2 - 1 ∣ M ∧ p₀ ≡ p [MOD p ^ 2 - 1])
    (hP_M : ∀ p ∈ rd.P_rem, (p ^ 2 - 1) / bigPart x H₀ γ p ∣ M ∧
      p₀ ≡ p [MOD (p ^ 2 - 1) / bigPart x H₀ γ p])
    (hhtL : Nat.Coprime rd.t rd.L)
    (_hL_cop_Q : ∀ p ∈ rd.P_rem, Nat.Coprime rd.L (bigPart x H₀ γ p))
    (pp : PrunedPool x γ H₀ rd.L M rd.t hL_M hhtL rd.P_rem)
    (hpp_K₀ : (pp.K₀ : ℝ) ≤ 33 * x ^ (γ / 100))
    (_hS_card_lo : x ^ (1 - γ / 100) / (2 * (rd.L : ℝ)) ≤ (pp.S.card : ℝ))
    (_hp₀_cop_Q : ∀ p ∈ pp.S, Nat.Coprime p₀ (bigPart x H₀ γ p))
    {p_circ s : ℕ} (hp_circ : p_circ ∈ pp.S)
    (hs_lo : x ^ (2 * γ) ≤ (s : ℝ)) (hs_hi : (s : ℝ) ≤ 2 * x ^ (2 * γ))
    (hp_circ_pow_D : (ZMod.unitOfCoprime p_circ (pp.hS_cop p_circ hp_circ)) ^ s ∈
      ratioSubgroup M pp.S pp.hS_cop)
    {B_pool : Finset ℕ} (hB_pool_sub_F : B_pool ⊆ rd.F)
    (hB_pool_copM : ∀ p ∈ B_pool, Nat.Coprime p M)
    (_hF_diff_card : C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ ((rd.F \ B_pool).card : ℝ))
    {h₀ : ℕ} (hh₀_pos : 1 ≤ h₀) (hh₀_le_B0 : h₀ ≤ B_pool.card)
    (hh₀_lo : x ^ (23 * γ) ≤ (h₀ : ℝ))
    (hassem_inst :
      ∀ v_0 ⊆ B_pool, (∀ p ∈ v_0, Nat.Coprime p M) → x ^ (22 * γ) ≤ (v_0.card : ℝ) →
        ∀ y : (ZMod M)ˣ,
          (∃ d ∈ ratioSubgroup M pp.S pp.hS_cop,
            (y : ZMod M) = (∏ p ∈ v_0, (p : ZMod M)) * (p_circ : ZMod M) ^ s * (d : ZMod M)) →
          ∃ v_set u_set : Finset ℕ,
            v_set ⊆ rd.F ∧ u_set ⊆ pp.S ∧ Disjoint v_set u_set ∧
            v_set.card = v_0.card ∧ u_set.card = s ∧
            ((v_0 \ v_set).card : ℝ) ≤ C_rep * x ^ (21 * γ) ∧
            v_set \ v_0 ⊆ rd.F \ B_pool ∧
            (∀ p ∈ v_set, Nat.Coprime p M) ∧
            (∏ p ∈ v_set, (p : ZMod M)) * (∏ p ∈ u_set, (p : ZMod M)) = (y : ZMod M) ∧
            (∀ p ∈ u_set, bigPart x H₀ γ p ∣ (p₀ * (∏ q ∈ v_set, q)) * (∏ q ∈ u_set, q) + 1)) :
    let I_max : ℕ := ⌊132 * x ^ (γ / 100)⌋₊
    ∃ N_out : Finset ℕ,
      (h₀ : ℝ) * Real.log ((B_pool.card : ℝ) / (h₀ : ℝ)) -
        ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B_pool.card : ℝ) + 1) ≤
        Real.log (N_out.card : ℝ) ∧
      ∀ n ∈ N_out,
        IsFullWilliams n ∧
        ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ) * Real.log x ∧
        n ≡ b [MOD lp.B] ∧
        (isCaseII = true → n ≡ wp.t_r [MOD wp.r]) ∧
        ∀ p ∈ n.primeFactors,
          x / 2 < (p : ℝ) ∧ p ≡ b [MOD lp.B] ∧
          (isCaseII = true → p ≡ wp.t_r [MOD wp.r]) ∧
          ¬ p ∣ (NumberField.discr E).natAbs ∧
          frobClass E p = C := by
  intro I_max
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  haveI : NeZero rd.L := ⟨rd.hL_pos.ne'⟩
  set Gt : Subgroup (ZMod M)ˣ := subgroupGt hL_M rd.t hhtL
  set D_sub : Subgroup Gt := (ratioSubgroup M pp.S pp.hS_cop).subgroupOf Gt
  set I : ℕ := D_sub.index
  have hI_le_max : I ≤ I_max := by
    have h1 : (I : ℝ) ≤ 4 * (pp.K₀ : ℝ) := by exact_mod_cast pp.hI_le
    exact Nat.le_floor (by linarith only [h1, hpp_K₀])
  have hmem_Gt : ∀ (p : ℕ) (hpM : Nat.Coprime p M), p ≡ rd.t [MOD rd.L] →
      ZMod.unitOfCoprime p hpM ∈ Gt := fun p hpM hpL => by
    change ZMod.unitsMap hL_M (ZMod.unitOfCoprime p hpM) ∈ Subgroup.zpowers (ZMod.unitOfCoprime rd.t hhtL)
    have hEq : ZMod.unitsMap hL_M (ZMod.unitOfCoprime p hpM) = ZMod.unitOfCoprime rd.t hhtL := by
      ext
      simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hL_M]
      exact (ZMod.natCast_eq_natCast_iff p rd.t rd.L).mpr hpL
    rw [hEq]; exact Subgroup.mem_zpowers _
  have hbuild_one : ∀ t_init ∈ B_pool.powersetCard h₀,
      ∃ n : ℕ,
        IsFullWilliams n ∧
        ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ) * Real.log x ∧
        n ≡ b [MOD lp.B] ∧
        (isCaseII = true → n ≡ wp.t_r [MOD wp.r]) ∧
        (∀ p ∈ n.primeFactors,
          x / 2 < (p : ℝ) ∧ p ≡ b [MOD lp.B] ∧
          (isCaseII = true → p ≡ wp.t_r [MOD wp.r]) ∧
          ¬ p ∣ (NumberField.discr E).natAbs ∧
          frobClass E p = C) ∧
        n.primeFactors ∩ B_pool ⊆ t_init ∧
        (t_init \ (n.primeFactors ∩ B_pool)).card ≤ I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ := by
    intro t_init ht_pow
    obtain ⟨ht_sub_B, ht_card⟩ := Finset.mem_powersetCard.mp ht_pow
    let fGt : ℕ → Gt := fun p =>
      if hp : p ∈ B_pool then
        ⟨ZMod.unitOfCoprime p (hB_pool_copM p hp),
          hmem_Gt p (hB_pool_copM p hp) (rd.hmem p (Finset.mem_union_left _ (hB_pool_sub_F hp))).2.2.2.2.2.2.2.1⟩
      else 1
    obtain ⟨v₀, hv₀_sub_t, hv₀_prod_D, ht_lt_v₀I⟩ := lem_delete_sublist D_sub fGt t_init
    have hv₀_sub_B : v₀ ⊆ B_pool := hv₀_sub_t.trans ht_sub_B
    have hv₀_copM : ∀ p ∈ v₀, Nat.Coprime p M := fun p hp => hB_pool_copM p (hv₀_sub_B hp)
    have hv₀_ge_x22 : x ^ (22 * γ) ≤ (v₀.card : ℝ) := by
      have h1 : (h₀ : ℝ) < (v₀.card : ℝ) + (I : ℝ) := by
        rw [← ht_card]; exact_mod_cast ht_lt_v₀I
      have h2 : (I : ℝ) ≤ x ^ (22 * γ) := by
        have hI1 : (I : ℝ) ≤ 132 * x ^ (γ / 100) := by
          have : (I : ℝ) ≤ 4 * (pp.K₀ : ℝ) := by exact_mod_cast pp.hI_le
          linarith only [this, hpp_K₀]
        linarith only [hI1, h132_22γ]
      have h3 : 2 * x ^ (22 * γ) ≤ x ^ (23 * γ) := by
        have h2' : (2 : ℝ) ≤ x ^ γ := hxγ20.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
        calc 2 * x ^ (22 * γ) ≤ x ^ γ * x ^ (22 * γ) :=
              mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hxpos.le _)
          _ = x ^ (23 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      linarith only [h1, h2, h3, hh₀_lo]
    have hcoset : ∃ d_r ∈ ratioSubgroup M pp.S pp.hS_cop,
        ((1 : (ZMod M)ˣ) : ZMod M) =
          (∏ p ∈ v₀, (p : ZMod M)) * (p_circ : ZMod M) ^ s * (d_r : ZMod M) := by
      let prod_v₀ : (ZMod M)ˣ := ∏ p ∈ v₀.attach, ZMod.unitOfCoprime p.1 (hv₀_copM p.1 p.2)
      have hv₀_in_D : prod_v₀ ∈ ratioSubgroup M pp.S pp.hS_cop := by
        have hprod_val : ((∏ p ∈ v₀, fGt p : Gt) : (ZMod M)ˣ) = prod_v₀ := by
          change Gt.subtype (∏ p ∈ v₀, fGt p) = prod_v₀
          rw [map_prod, ← Finset.prod_attach v₀ (fun p => Gt.subtype (fGt p))]
          refine Finset.prod_congr rfl fun p _ => ?_
          change (fGt p.1 : (ZMod M)ˣ) = _
          dsimp only [fGt]; rw [dif_pos (hv₀_sub_B p.2)]
        have hmem_D : ((∏ p ∈ v₀, fGt p : Gt) : (ZMod M)ˣ) ∈ ratioSubgroup M pp.S pp.hS_cop := hv₀_prod_D
        rwa [hprod_val] at hmem_D
      let u_c : (ZMod M)ˣ := ZMod.unitOfCoprime p_circ (pp.hS_cop p_circ hp_circ)
      refine ⟨(prod_v₀ * u_c ^ s)⁻¹,
        (ratioSubgroup M pp.S pp.hS_cop).inv_mem ((ratioSubgroup M pp.S pp.hS_cop).mul_mem hv₀_in_D hp_circ_pow_D), ?_⟩
      have hprod_eq : (prod_v₀ : ZMod M) = ∏ p ∈ v₀, (p : ZMod M) := by
        dsimp only [prod_v₀]
        change (Units.coeHom (ZMod M)) (∏ p ∈ v₀.attach, ZMod.unitOfCoprime p.1 (hv₀_copM p.1 p.2)) = _
        rw [map_prod, ← Finset.prod_attach v₀ (fun p => (p : ZMod M))]
        exact Finset.prod_congr rfl fun p _ => ZMod.coe_unitOfCoprime p.1 (hv₀_copM p.1 p.2)
      have huc_eq : ((u_c ^ s : (ZMod M)ˣ) : ZMod M) = (p_circ : ZMod M) ^ s := by
        change (Units.coeHom (ZMod M)) (u_c ^ s) = _
        rw [map_pow]; exact congrArg (· ^ s) (ZMod.coe_unitOfCoprime p_circ (pp.hS_cop p_circ hp_circ))
      rw [← hprod_eq, ← huc_eq, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel]
    obtain ⟨v_set, u_set, hv_sub_F, hu_sub_S, hdisj_vu, hv_card, hu_card, hv_diff_le, hv_diff_sub,
        _, hvu_modM, hu_Q_dvd⟩ :=
      hassem_inst v₀ hv₀_sub_B hv₀_copM hv₀_ge_x22 1 hcoset
    have hu_ne : u_set.Nonempty := Finset.card_pos.mp (by
      rw [hu_card]
      have : (1 : ℝ) ≤ (s : ℝ) := (Real.one_le_rpow hx_ge1 (by linarith only [hγ0])).trans hs_lo
      exact_mod_cast this)
    have hv_pr : ∀ p ∈ v_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B] ∧
        (isCaseII = true → p ≡ wp.t_r [MOD rd.r]) := fun p hp =>
      let hpU := Finset.mem_union_left rd.P_rem (hv_sub_F hp)
      let hm := rd.hmem p hpU
      ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hwp_B p (hP₀_sub (hrd_sub hpU)),
       fun hC => hCaseII_rd hC p hpU⟩
    have hu_pr : ∀ p ∈ u_set, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD lp.B] ∧
        (isCaseII = true → p ≡ wp.t_r [MOD rd.r]) := fun p hp =>
      let hpU := Finset.mem_union_right rd.F (pp.hS_sub (hu_sub_S hp))
      let hm := rd.hmem p hpU
      ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hwp_B p (hP₀_sub (hrd_sub hpU)),
       fun hC => hCaseII_rd hC p hpU⟩
    have hu_Q_sqf : ∀ p ∈ u_set, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ bigPart x H₀ γ p → 2 < ℓ ∧ ¬ ℓ ^ 2 ∣ p + 1 := fun p hp ℓ hℓ hℓQ => by
      have hpP := pp.hS_sub (hu_sub_S hp)
      have hm := rd.hmem p (Finset.mem_union_right _ hpP)
      have hℓ_gt := (hm.2.2.2.2.2.2.2.2.2.2.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓQ, (bigPart_pos x H₀ γ p).ne'⟩)).1
      have h2_lt : (2 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt (hxγ20.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1
        (by nlinarith only [hH₀_ge, hγ0]))) hℓ_gt
      have hγ_lt : x ^ γ < (ℓ : ℝ) := lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx_ge1
        (by nlinarith only [hH₀_ge, hγ0])) hℓ_gt
      exact ⟨by exact_mod_cast h2_lt, (wp.hmem p (hP₀_sub (hrd_sub (Finset.mem_union_right _ hpP)))).2.2.2.2.2.1 ℓ hℓ hγ_lt⟩
    obtain ⟨hfull, hn_pf, hn_B, hn_r, hinter_sub, hdiff_card, hlog_lo, hlog_hi⟩ :=
      verify_frob_williams_output hb hx100 hB_M hr_M hp₀sq_M hp₀_pr hp₀_gt_2x hp₀_B hp₀_r
        hv_pr hu_pr hdisj_vu hu_ne hv_card hv₀_sub_t ht_sub_B
        (fun p hp => let hm := rd.hmem p (Finset.mem_union_left _ (hB_pool_sub_F hp)); ⟨by linarith only [hm.2.1], hm.2.2.1⟩)
        (rd.hdisj.mono hB_pool_sub_F (hu_sub_S.trans pp.hS_sub))
        (Finset.disjoint_left.mpr fun p hp hpB => (Finset.mem_sdiff.mp (hv_diff_sub hp)).2 hpB)
        (fun p hp => hF_M p (hv_sub_F hp)) (fun p hp => hP_M p (pp.hS_sub (hu_sub_S hp)))
        hu_Q_sqf (by simpa using hvu_modM) hu_Q_dvd
    set n : ℕ := p₀ * (∏ q ∈ v_set, q) * (∏ q ∈ u_set, q)
    have hlog_lo' : ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) := by
      have h1 : (h₀ : ℝ) - (I_max : ℝ) ≤ (v₀.card : ℝ) := by
        have hlt : (h₀ : ℝ) < (v₀.card : ℝ) + (I : ℝ) := by rw [← ht_card]; exact_mod_cast ht_lt_v₀I
        have hI' : (I : ℝ) ≤ (I_max : ℝ) := Nat.cast_le.mpr hI_le_max
        linarith only [hlt, hI']
      have hlog_nn : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith only [hx100])
      exact (mul_le_mul_of_nonneg_right h1 hlog_nn).trans hlog_lo
    have hlog_hi' : Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ) * Real.log x := by
      have hv₀_le_h₀ : (v₀.card : ℝ) ≤ (h₀ : ℝ) := by
        rw [← ht_card]; exact Nat.cast_le.mpr (Finset.card_le_card hv₀_sub_t)
      have hp0_le : Real.log (p₀ : ℝ) ≤ C_p0 * x ^ (2 * γ) * Real.log x := by
        have h1 : x ^ γ ≤ x ^ (2 * γ) * Real.log x := by
          have ha : x ^ γ ≤ x ^ (2 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
          nlinarith only [ha, hlogx_ge2, Real.rpow_pos_of_pos hxpos (2 * γ)]
        calc Real.log (p₀ : ℝ) ≤ C_p0 * x ^ γ := hlog_p0_bd
          _ ≤ C_p0 * (x ^ (2 * γ) * Real.log x) := mul_le_mul_of_nonneg_left h1 hCp0_pos.le
          _ = C_p0 * x ^ (2 * γ) * Real.log x := by ring
      have hu_le : (u_set.card : ℝ) * Real.log x ≤ 2 * x ^ (2 * γ) * Real.log x := by
        rw [hu_card]; exact mul_le_mul_of_nonneg_right hs_hi hlogx_pos.le
      have hcast : ((v₀.card + u_set.card : ℕ) : ℝ) * Real.log x =
          (v₀.card : ℝ) * Real.log x + (u_set.card : ℝ) * Real.log x := by push_cast; ring
      rw [hcast] at hlog_hi
      have hv_mul : (v₀.card : ℝ) * Real.log x ≤ (h₀ : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_right hv₀_le_h₀ hlogx_pos.le
      have hx2_nn : 0 ≤ x ^ (2 * γ) * Real.log x := mul_nonneg (Real.rpow_nonneg hxpos.le _) hlogx_pos.le
      linarith only [hlog_hi, hp0_le, hv_mul, hu_le, hx2_nn]
    have hdiff_le : (t_init \ (n.primeFactors ∩ B_pool)).card ≤ I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ := by
      rw [hdiff_card]
      have h1 : (t_init \ v₀).card ≤ I_max := by
        rw [Finset.card_sdiff_of_subset hv₀_sub_t]; omega
      exact Nat.add_le_add h1 (Nat.le_floor hv_diff_le)
    refine ⟨n, hfull, hlog_lo', hlog_hi', hn_B, fun hC => hrd_r ▸ hn_r hC, fun p hp => ?_, hinter_sub, hdiff_le⟩
    rw [hn_pf] at hp
    rcases Finset.mem_insert.mp hp with rfl | hvu
    · exact ⟨by linarith only [hp₀_gt_2x, hx100], hp₀_B, fun hC => hrd_r ▸ hp₀_r hC, hp₀_unram, hp₀_frob⟩
    · rcases Finset.mem_union.mp hvu with hv | hu
      · have hpU := Finset.mem_union_left rd.P_rem (hv_sub_F hv)
        have hpr' := hv_pr p hv
        exact ⟨hpr'.2.1, hpr'.2.2.2.1, fun hC => hrd_r ▸ hpr'.2.2.2.2 hC,
          (hP₀_props p (hrd_sub hpU)).1, (hP₀_props p (hrd_sub hpU)).2⟩
      · have hpU := Finset.mem_union_right rd.F (pp.hS_sub (hu_sub_S hu))
        have hpr' := hu_pr p hu
        exact ⟨hpr'.2.1, hpr'.2.2.2.1, fun hC => hrd_r ▸ hpr'.2.2.2.2 hC,
          (hP₀_props p (hrd_sub hpU)).1, (hP₀_props p (hrd_sub hpU)).2⟩
  let out : Finset ℕ → ℕ := fun t_init => if ht : t_init ∈ B_pool.powersetCard h₀ then (hbuild_one t_init ht).choose else 0
  set m_rep : ℕ := I_max + ⌊C_rep * x ^ (21 * γ)⌋₊
  set N_out : Finset ℕ := (B_pool.powersetCard h₀).image out
  have hlog_cnt := count_reference_choices B_pool h₀ m_rep hh₀_pos hh₀_le_B0 out
    (fun t ht => by dsimp only [out]; rw [dif_pos ht]; exact (hbuild_one t ht).choose_spec.2.2.2.2.2.2.1)
    (fun t ht => by dsimp only [out]; rw [dif_pos ht]; exact (hbuild_one t ht).choose_spec.2.2.2.2.2.2.2)
  refine ⟨N_out, hlog_cnt, fun n hn => ?_⟩
  obtain ⟨t_init, ht, rfl⟩ := Finset.mem_image.mp hn
  dsimp only [out]; rw [dif_pos ht]
  have hs := (hbuild_one t_init ht).choose_spec
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩

/-- Steps 4–5 of `frob_assemble_from_window`: prunes the ratio group (Lemma 5.2),
selects `s ∈ [x^(2γ), 2 x^(2γ)]` divisible by `[G_t : D]`, selects `B_pool ⊆ rd.F` of
size `B₀`, and invokes `frob_assemble_finish`. -/
private lemma frob_assemble_step45
    {x α γ H₀ C_p0 C_M C_rep lam : ℝ} {isCaseII : Bool} {d₀ : ℕ}
    (hγ0 : 0 < γ) (hH₀_ge : 40 ≤ H₀) (hCp0_pos : 0 < C_p0) (hCM_ge4 : 4 ≤ C_M)
    (hx100 : 100 ≤ x) (hlogx_ge2 : 2 ≤ Real.log x) (hxγ20 : 2 ≤ x ^ (γ / 20))
    (h132_2γ : 132 * x ^ (γ / 100) + 1 ≤ x ^ (2 * γ))
    (h132_22γ : 132 * x ^ (γ / 100) + 1 ≤ x ^ (22 * γ))
    (hF_pool_ok' : 2 * C_M * x ^ γ + x ^ lam / 3 + 2 ≤ x ^ lam - 1)
    (hF_free_ok' : C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ (1 / 2 : ℝ) * x ^ lam)
    {lp : LocalPrescription 1 3} {b a : ℕ} (hb : b ∈ lp.Ω)
    {wp : WindowPrimes x lp.g (lp.B / lp.g) a α γ H₀ isCaseII d₀}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {C : ConjClasses (E ≃ₐ[ℚ] E)} {P₀ : Finset ℕ}
    (hP₀_sub : P₀ ⊆ wp.S)
    (hP₀_props : ∀ p ∈ P₀, ¬ p ∣ (NumberField.discr E).natAbs ∧ frobClass E p = C)
    (hwp_B : ∀ p ∈ wp.S, p ≡ b [MOD lp.B])
    {rd : ReserveData x lp.g (lp.B / lp.g) α γ H₀ isCaseII d₀}
    (hrd_r : rd.r = wp.r) (hrd_sub : rd.F ∪ rd.P_rem ⊆ P₀)
    (hrd_Prem_card : x ^ (1 - γ / 100) / (rd.L : ℝ) ≤ (rd.P_rem.card : ℝ))
    (hF_card_eq : rd.F.card = ⌊x ^ lam⌋₊)
    (hCaseI_rd : isCaseII = false → rd.r = 1)
    (hCaseII_rd : isCaseII = true → rd.r.Prime ∧ 2 < rd.r ∧ rd.r ∣ wp.t_r ^ 2 + 1 ∧
      ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ wp.t_r [MOD rd.r])
    {p₀ M : ℕ} (hp₀_pr : p₀.Prime) (hp₀_unram : ¬ p₀ ∣ (NumberField.discr E).natAbs)
    (hp₀_frob : frobClass E p₀ = C) (hp₀_gt_2x : 2 * x < (p₀ : ℝ))
    (hp₀_B : p₀ ≡ b [MOD lp.B]) (hp₀_r : isCaseII = true → p₀ ≡ wp.t_r [MOD rd.r])
    (hlog_p0_bd : Real.log (p₀ : ℝ) ≤ C_p0 * x ^ γ)
    (hM_pos : 0 < M) (hB_M : lp.B ∣ M) (hr_M : rd.r ∣ M) (hp₀sq_M : p₀ ^ 2 - 1 ∣ M)
    (hL_M : rd.L ∣ M) (hM_log_CM : Real.log (M : ℝ) ≤ C_M * x ^ γ)
    (hF_M : ∀ p ∈ rd.F, p ^ 2 - 1 ∣ M ∧ p₀ ≡ p [MOD p ^ 2 - 1])
    (hP_M : ∀ p ∈ rd.P_rem, (p ^ 2 - 1) / bigPart x H₀ γ p ∣ M ∧
      p₀ ≡ p [MOD (p ^ 2 - 1) / bigPart x H₀ γ p])
    {h₀ : ℕ} (hh₀_lo : x ^ (23 * γ) ≤ (h₀ : ℝ)) (hh₀_hi : (h₀ : ℝ) ≤ (1 / 6 : ℝ) * x ^ lam)
    (hprune_inst :
      ∀ (hhtL : Nat.Coprime rd.t rd.L),
        (∀ p ∈ rd.P_rem, Nat.Coprime rd.L (bigPart x H₀ γ p)) →
        ∃ pp : PrunedPool x γ H₀ rd.L M rd.t hL_M hhtL rd.P_rem,
          (pp.K₀ : ℝ) ≤ 33 * x ^ (γ / 100))
    (hassem_inst :
      ∀ (hhtL : Nat.Coprime rd.t rd.L)
        (pp : PrunedPool x γ H₀ rd.L M rd.t hL_M hhtL rd.P_rem),
        (pp.K₀ : ℝ) ≤ 33 * x ^ (γ / 100) →
        (∀ p ∈ rd.P_rem, Nat.Coprime rd.L (bigPart x H₀ γ p)) →
        x ^ (1 - γ / 100) / (2 * (rd.L : ℝ)) ≤ (pp.S.card : ℝ) →
        ∀ B_pool ⊆ rd.F,
          C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ ((rd.F \ B_pool).card : ℝ) →
          ∀ v_0 ⊆ B_pool, (∀ p ∈ v_0, Nat.Coprime p M) → x ^ (22 * γ) ≤ (v_0.card : ℝ) →
            ∀ p_circ ∈ pp.S, ∀ s : ℕ, x ^ (2 * γ) ≤ (s : ℝ) → (s : ℝ) ≤ 2 * x ^ (2 * γ) →
              (∀ p ∈ pp.S, Nat.Coprime p₀ (bigPart x H₀ γ p)) →
              ∀ y : (ZMod M)ˣ,
                (∃ d ∈ ratioSubgroup M pp.S pp.hS_cop,
                  (y : ZMod M) = (∏ p ∈ v_0, (p : ZMod M)) * (p_circ : ZMod M) ^ s * (d : ZMod M)) →
                ∃ v_set u_set : Finset ℕ,
                  v_set ⊆ rd.F ∧ u_set ⊆ pp.S ∧ Disjoint v_set u_set ∧
                  v_set.card = v_0.card ∧ u_set.card = s ∧
                  ((v_0 \ v_set).card : ℝ) ≤ C_rep * x ^ (21 * γ) ∧
                  v_set \ v_0 ⊆ rd.F \ B_pool ∧
                  (∀ p ∈ v_set, Nat.Coprime p M) ∧
                  (∏ p ∈ v_set, (p : ZMod M)) * (∏ p ∈ u_set, (p : ZMod M)) = (y : ZMod M) ∧
                  (∀ p ∈ u_set, bigPart x H₀ γ p ∣ (p₀ * (∏ q ∈ v_set, q)) * (∏ q ∈ u_set, q) + 1)) :
    let B₀ : ℕ := ⌊(⌊x ^ lam⌋₊ : ℝ) / 3⌋₊
    let I_max : ℕ := ⌊132 * x ^ (γ / 100)⌋₊
    ∃ N_out : Finset ℕ,
      (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) -
        ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1) ≤
        Real.log (N_out.card : ℝ) ∧
      ∀ n ∈ N_out,
        IsFullWilliams n ∧
        ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ) * Real.log x ∧
        n ≡ b [MOD lp.B] ∧
        (isCaseII = true → n ≡ wp.t_r [MOD wp.r]) ∧
        ∀ p ∈ n.primeFactors,
          x / 2 < (p : ℝ) ∧ p ≡ b [MOD lp.B] ∧
          (isCaseII = true → p ≡ wp.t_r [MOD wp.r]) ∧
          ¬ p ∣ (NumberField.discr E).natAbs ∧
          frobClass E p = C := by
  intro B₀ I_max
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hhtL : Nat.Coprime rd.t rd.L := by
    refine Nat.coprime_of_dvd fun q hq hqt hqL => ?_
    have h1 : q ∣ rd.t ^ 4 := dvd_pow hqt (by decide)
    have hmod : rd.t ^ 4 ≡ 1 [MOD q] := rd.ht_ord4.of_dvd hqL
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1)))
  have hL_cop_Q : ∀ p ∈ rd.P_rem, Nat.Coprime rd.L (bigPart x H₀ γ p) := fun p hp => by
    have hm := rd.hmem p (Finset.mem_union_right _ hp)
    rw [rd.hL_eq]
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.coprime_of_dvd fun q hq hqA hqQ => ?_
      rw [← hm.2.2.2.2.2.2.1] at hqA
      obtain ⟨ℓ, hℓ, hqℓ⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqA
      have hℓ_f := Finset.mem_filter.mp hℓ
      have hEq : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hℓ_f.1)).mp (hq.dvd_of_dvd_pow hqℓ)
      have hq_le : (q : ℝ) ≤ x ^ (H₀ * γ) := hEq ▸ hℓ_f.2.2
      have hq_gt : x ^ (H₀ * γ) < (q : ℝ) :=
        (hm.2.2.2.2.2.2.2.2.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqQ, (bigPart_pos x H₀ γ p).ne'⟩)).1
      linarith only [hq_le, hq_gt]
    · rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · rw [hCaseI_rd hC]; exact Nat.coprime_one_left _
      · obtain ⟨hr_pr, hr2, hr_sq, hr_list⟩ := hCaseII_rd hC
        refine hr_pr.coprime_iff_not_dvd.mpr fun hd => ?_
        have h1 : rd.r ∣ p + 1 := hd.trans (bigPart_dvd x H₀ γ p)
        have h2 : rd.r ∣ p ^ 2 - 1 := h1.trans (by rw [← Williams.Local.prod_neighbors hm.1.one_lt.le]; exact dvd_mul_left _ _)
        have h3 : rd.r ∣ p ^ 2 + 1 :=
          (((hr_list p (Finset.mem_union_right _ hp)).pow 2).add_right 1).dvd_iff dvd_rfl |>.mpr hr_sq
        have hge : 1 ≤ p ^ 2 := by have := hm.1.one_lt; nlinarith
        have heq : p ^ 2 + 1 = (p ^ 2 - 1) + 2 := by omega
        have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right h2).mp (heq ▸ h3))
        omega
  obtain ⟨pp, hpp_K₀⟩ := hprune_inst hhtL hL_cop_Q
  obtain ⟨p_circ, hp_circ⟩ := pp.hS_ne
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  haveI : NeZero rd.L := ⟨rd.hL_pos.ne'⟩
  set Gt : Subgroup (ZMod M)ˣ := subgroupGt hL_M rd.t hhtL
  set D_sub : Subgroup Gt := (ratioSubgroup M pp.S pp.hS_cop).subgroupOf Gt
  set I : ℕ := D_sub.index
  have hI_pos : 0 < I := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hI_le_2γ : (I : ℝ) ≤ x ^ (2 * γ) := by
    have h1 : (I : ℝ) ≤ 132 * x ^ (γ / 100) := by
      have : (I : ℝ) ≤ 4 * (pp.K₀ : ℝ) := by exact_mod_cast pp.hI_le
      linarith only [this, hpp_K₀]
    linarith only [h1, h132_2γ]
  set s : ℕ := I * (⌊x ^ (2 * γ) / (I : ℝ)⌋₊ + 1)
  have hs_lo : x ^ (2 * γ) ≤ (s : ℝ) := by
    have h1 : x ^ (2 * γ) / (I : ℝ) < (⌊x ^ (2 * γ) / (I : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ (Nat.cast_pos.mpr hI_pos)).mp h1
    dsimp only [s]; push_cast; linarith only [h2]
  have hs_hi : (s : ℝ) ≤ 2 * x ^ (2 * γ) := by
    have h1 : (⌊x ^ (2 * γ) / (I : ℝ)⌋₊ : ℝ) ≤ x ^ (2 * γ) / (I : ℝ) :=
      Nat.floor_le (div_nonneg (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg I))
    have h2 : (I : ℝ) * (⌊x ^ (2 * γ) / (I : ℝ)⌋₊ : ℝ) ≤ x ^ (2 * γ) := by
      calc (I : ℝ) * (⌊x ^ (2 * γ) / (I : ℝ)⌋₊ : ℝ) ≤ (I : ℝ) * (x ^ (2 * γ) / (I : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg I)
        _ = x ^ (2 * γ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hI_pos.ne')
    dsimp only [s]; push_cast; linarith only [h2, hI_le_2γ]
  have hmem_Gt : ∀ (p : ℕ) (hpM : Nat.Coprime p M), p ≡ rd.t [MOD rd.L] →
      ZMod.unitOfCoprime p hpM ∈ Gt := fun p hpM hpL => by
    change ZMod.unitsMap hL_M (ZMod.unitOfCoprime p hpM) ∈ Subgroup.zpowers (ZMod.unitOfCoprime rd.t hhtL)
    have hEq : ZMod.unitsMap hL_M (ZMod.unitOfCoprime p hpM) = ZMod.unitOfCoprime rd.t hhtL := by
      ext
      simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hL_M]
      exact (ZMod.natCast_eq_natCast_iff p rd.t rd.L).mpr hpL
    rw [hEq]; exact Subgroup.mem_zpowers _
  have hp_circ_pow_D : (ZMod.unitOfCoprime p_circ (pp.hS_cop p_circ hp_circ)) ^ s ∈ ratioSubgroup M pp.S pp.hS_cop := by
    let u_c : Gt := ⟨ZMod.unitOfCoprime p_circ (pp.hS_cop p_circ hp_circ),
      hmem_Gt p_circ (pp.hS_cop p_circ hp_circ) (rd.hmem p_circ (Finset.mem_union_right _ (pp.hS_sub hp_circ))).2.2.2.2.2.2.2.1⟩
    letI : Fintype (Gt ⧸ D_sub) := Fintype.ofFinite _
    have hcard_q : Fintype.card (Gt ⧸ D_sub) = I := by
      rw [← Nat.card_eq_fintype_card]; rfl
    have hpowI : u_c ^ I ∈ D_sub := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard_q]
      exact pow_card_eq_one
    have hpow_s : u_c ^ s ∈ D_sub := by
      dsimp only [s]; rw [pow_mul]; exact D_sub.pow_mem hpowI _
    exact hpow_s
  have hlam_ge12 : (12 : ℝ) ≤ x ^ lam := by
    have hxγ_ge2 : (2 : ℝ) ≤ x ^ γ :=
      hxγ20.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
    have h16 : (16 : ℝ) ≤ 2 * C_M * x ^ γ := by nlinarith only [hCM_ge4, hxγ_ge2]
    linarith only [hF_pool_ok', h16]
  have hF_copM_ge : B₀ ≤ (rd.F.filter (fun p => Nat.Coprime p M)).card := by
    have hbad_sub : rd.F.filter (fun p => ¬ Nat.Coprime p M) ⊆ M.primeFactors := fun p hp => by
      obtain ⟨hpF, hnc⟩ := Finset.mem_filter.mp hp
      have hpr := (rd.hmem p (Finset.mem_union_left _ hpF)).1
      exact Nat.mem_primeFactors.mpr ⟨hpr, by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), hM_pos.ne'⟩
    have hbad_le : ((rd.F.filter (fun p => ¬ Nat.Coprime p M)).card : ℝ) ≤ 2 * C_M * x ^ γ := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hbad_sub) |>.trans (primeFactors_card_le_two_log hM_pos)
      linarith only [h1, hM_log_CM]
    have hsum := Finset.card_filter_add_card_filter_not (s := rd.F) (p := fun p => Nat.Coprime p M)
    have hcast : ((rd.F.filter (fun p => Nat.Coprime p M)).card : ℝ) +
        ((rd.F.filter (fun p => ¬ Nat.Coprime p M)).card : ℝ) = (rd.F.card : ℝ) := by exact_mod_cast hsum
    have hF_lo : x ^ lam - 1 ≤ (rd.F.card : ℝ) := by rw [hF_card_eq]; exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have hB0_hi : (B₀ : ℝ) ≤ x ^ lam / 3 :=
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (by norm_num))).trans
        (div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hxpos.le _)) (by norm_num))
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hcast, hbad_le, hF_lo, hB0_hi, hF_pool_ok'])
  obtain ⟨B_pool, hB_pool_filt, hB_pool_card⟩ := Finset.exists_subset_card_eq hF_copM_ge
  have hB_pool_sub_F : B_pool ⊆ rd.F := hB_pool_filt.trans (Finset.filter_subset _ _)
  have hB_pool_copM : ∀ p ∈ B_pool, Nat.Coprime p M := fun p hp => (Finset.mem_filter.mp (hB_pool_filt hp)).2
  have hF_diff_card : C_rep * x ^ (21 * γ) + 2 * C_M * x ^ γ ≤ ((rd.F \ B_pool).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hB_pool_sub_F, Nat.cast_sub (Finset.card_le_card hB_pool_sub_F), hB_pool_card]
    have hF_lo : x ^ lam - 1 ≤ (rd.F.card : ℝ) := by rw [hF_card_eq]; exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have hB0_hi : (B₀ : ℝ) ≤ x ^ lam / 3 :=
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (by norm_num))).trans
        (div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hxpos.le _)) (by norm_num))
    linarith only [hF_lo, hB0_hi, hF_free_ok', hlam_ge12]
  have hh₀_le_B0 : h₀ ≤ B_pool.card := by
    rw [hB_pool_card]
    have h1 : (⌊x ^ lam⌋₊ : ℝ) / 3 - 1 ≤ (B₀ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have h2 : x ^ lam - 1 ≤ (⌊x ^ lam⌋₊ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hh₀_hi, h1, h2, hlam_ge12])
  have hh₀_pos : 1 ≤ h₀ := by
    have h1 : (1 : ℝ) ≤ (h₀ : ℝ) := (Real.one_le_rpow hx_ge1 (by linarith only [hγ0])).trans hh₀_lo
    exact_mod_cast h1
  have hS_card_lo : x ^ (1 - γ / 100) / (2 * (rd.L : ℝ)) ≤ (pp.S.card : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - x ^ (-(γ / 20)) := by
      rw [Real.rpow_neg hxpos.le]; have := inv_anti₀ (by norm_num) hxγ20; linarith only [this]
    calc x ^ (1 - γ / 100) / (2 * (rd.L : ℝ))
        = (1 / 2 : ℝ) * (x ^ (1 - γ / 100) / (rd.L : ℝ)) := by ring
      _ ≤ (1 - x ^ (-(γ / 20))) * (rd.P_rem.card : ℝ) :=
          mul_le_mul h1 hrd_Prem_card (div_nonneg (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg _))
            (by linarith only [h1])
      _ ≤ (pp.S.card : ℝ) := pp.hS_card
  have hp₀_cop_Q : ∀ p ∈ pp.S, Nat.Coprime p₀ (bigPart x H₀ γ p) := fun p hp => by
    have hm := rd.hmem p (Finset.mem_union_right _ (pp.hS_sub hp))
    refine hp₀_pr.coprime_iff_not_dvd.mpr fun hd => ?_
    have hqb := hm.2.2.2.2.2.2.2.2.2.2.2 p₀ (Nat.mem_primeFactors.mpr ⟨hp₀_pr, hd, (bigPart_pos x H₀ γ p).ne'⟩)
    have hx1γ : x ^ (1 - γ) ≤ x := by
      calc x ^ (1 - γ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
        _ = x := Real.rpow_one x
    linarith only [hp₀_gt_2x, hqb.2, hx1γ, hx100]
  obtain ⟨N_out, hlog_cnt, hN_out⟩ :=
    frob_assemble_finish hγ0 hH₀_ge hCp0_pos hx100 hlogx_ge2 hxγ20 h132_22γ hb hP₀_sub
      hP₀_props hwp_B hrd_r hrd_sub (fun hC => (hCaseII_rd hC).2.2.2) hp₀_pr hp₀_unram hp₀_frob
      hp₀_gt_2x hp₀_B hp₀_r hlog_p0_bd hM_pos hB_M hr_M hp₀sq_M hL_M hM_log_CM hF_M hP_M hhtL
      hL_cop_Q pp hpp_K₀ hS_card_lo hp₀_cop_Q hp_circ hs_lo hs_hi hp_circ_pow_D hB_pool_sub_F
      hB_pool_copM hF_diff_card hh₀_pos hh₀_le_B0 hh₀_lo
      (fun v₀ hv₀_sub hv₀_cop hv₀_ge y hy =>
        hassem_inst hhtL pp hpp_K₀ hL_cop_Q hS_card_lo B_pool hB_pool_sub_F hF_diff_card
          v₀ hv₀_sub hv₀_cop hv₀_ge p_circ hp_circ s hs_lo hs_hi hp₀_cop_Q y hy)
  rw [hB_pool_card] at hlog_cnt
  exact ⟨N_out, hlog_cnt, hN_out⟩

/-- **Unified Section 9.3 assembler (`frob_assemble_from_window`)**:
For either Case (i) (`isCaseII = false, d₀ = 0, H₀ = 40`) or Case (ii) (`isCaseII = true, d₀ > 40, H₀ = 4 d₀`),
given `WindowPrimes` at scale `x`, a finite Galois number field `E / ℚ` with
`log u_E + log P_E ≤ (γ / 5000) log x`, and a length parameter `h₀` with
`x^(23 γ) ≤ h₀ ≤ (1 / 6) x^λ`, constructs a conjugacy class `C ∈ ConjClasses Gal(E/ℚ)` and
a set `N_out` of full Williams numbers all sharing `frobClass E p = C`, with the exact
`count_reference_choices` lower bound and uniform log size bounds. -/
private theorem frob_assemble_from_window
    (hA : AnalyticInputs)
    {α γ H₀ R₁ c_w : ℝ} {isCaseII : Bool} {d₀ : ℕ}
    (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ_tiny : γ < 1 / 400000)
    (hα_lt : α < γ / 2) (hH₀_ge : 40 ≤ H₀) (hH₀_lt : H₀ * γ < b0)
    (hH₀_caseI : isCaseII = false → H₀ = 40 ∧ d₀ = 0)
    (hH₀_caseII : isCaseII = true → 40 < d₀ ∧ H₀ = 4 * (d₀ : ℝ))
    (hR₁ : 2 ≤ R₁) (hc_w : 0 < c_w) :
    let lam : ℝ := if isCaseII then (3 * (d₀ : ℝ) - 1) * γ else 99 * γ
    ∃ C_rep C_p0 x₀ : ℝ, 0 < C_rep ∧ 0 < C_p0 ∧ 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ (lp : LocalPrescription 1 3) (b a : ℕ),
          lp.d = 1 → lp.B = lp.H → b ∈ lp.Ω → lp.g * a + 1 = b →
          (lp.B : ℝ) ≤ (Real.log x) ^ R₁ →
          ∀ (wp : WindowPrimes x lp.g (lp.B / lp.g) a α γ H₀ isCaseII d₀),
            c_w ≤ wp.c_prop → (∀ p ∈ wp.S, p ≡ b [MOD lp.B]) →
          ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
            Real.log (Module.finrank ℚ E : ℝ) +
              Real.log ((((NumberField.discr E).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
              (γ / 5000) * Real.log x →
          ∀ (h₀ : ℕ), x ^ (23 * γ) ≤ (h₀ : ℝ) → (h₀ : ℝ) ≤ (1 / 6 : ℝ) * x ^ lam →
            let B₀ : ℕ := ⌊(⌊x ^ lam⌋₊ : ℝ) / 3⌋₊
            let I_max : ℕ := ⌊132 * x ^ (γ / 100)⌋₊
            ∃ (C : ConjClasses (E ≃ₐ[ℚ] E)) (N_out : Finset ℕ),
              (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) -
                ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1) ≤
                Real.log (N_out.card : ℝ) ∧
              ∀ n ∈ N_out,
                IsFullWilliams n ∧
                ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
                Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ) * Real.log x ∧
                n ≡ b [MOD lp.B] ∧
                (isCaseII = true → n ≡ wp.t_r [MOD wp.r]) ∧
                ∀ p ∈ n.primeFactors,
                  x / 2 < (p : ℝ) ∧ p ≡ b [MOD lp.B] ∧
                  (isCaseII = true → p ≡ wp.t_r [MOD wp.r]) ∧
                  ¬ p ∣ (NumberField.discr E).natAbs ∧
                  frobClass E p = C := by
  intro lam
  set C_Lstar : ℝ := 8 / γ + (if isCaseII then 20 * (d₀ : ℝ) + 2 else 202)
  obtain ⟨C_ch, hC_ch, hCheb⟩ := hA.chebotarev
  set C_p0 : ℝ := C_ch * (C_Lstar + 4)
  set C_M : ℝ := 2 * C_p0 + 4
  have hCL_pos : 0 < C_Lstar := by dsimp only [C_Lstar]; split_ifs <;> positivity
  have hCp0_pos : 0 < C_p0 := mul_pos hC_ch (by linarith only [hCL_pos])
  have hCM_pos : 0 < C_M := by dsimp only [C_M]; linarith only [hCp0_pos]
  obtain ⟨x₁, hx₁, hres⟩ := lem_reserve hA.pntMertens isCaseII d₀ (α := α) (γ := γ) (H₀ := H₀)
    (R₁ := R₁) (δ₀ := γ / 500) (δ := γ / 100)
    hα0 hγ0 hα_lt hH₀_ge hH₀_lt (fun h => (hH₀_caseI h).1) hH₀_caseII
    (by linarith only [hR₁]) (by positivity) (by linarith only [hγ0]) (by linarith only [hγ0])
  obtain ⟨x₂, hx₂, hprune⟩ := lem_prune_ratio_group hA.dirichletChar hγ0 hγ_tiny hH₀_ge
    (by positivity : (0 : ℝ) < γ / 100) (by linarith only [hγ0] : γ / 100 < γ / 40) hCM_pos
  obtain ⟨C_rep, x₃, hC_rep, hx₃, hassem⟩ := prop_assembly hA.primeIdeal hγ0 (by linarith only [hγ_tiny])
    hH₀_ge (by positivity : (0 : ℝ) < γ / 100) (by linarith only [hγ0] : γ / 100 < γ / 40) hCM_pos
  let x_base : ℝ := max (max x₁ x₂) x₃
  have hx_base100 : 100 ≤ x_base := hx₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨x₀, hx₀_base, harith⟩ :=
    frob_assemble_arith hγ0 hγ_tiny hH₀_ge hH₀_lt hR₁ hc_w hC_ch hC_rep hx_base100 hH₀_caseII
  refine ⟨C_rep, C_p0, x₀, hC_rep, hCp0_pos, hx_base100.trans hx₀_base,
    fun x hx lp b a _ hBH hb _ hB_x wp hcw_wp hwp_B E _ _ _ hE_log h₀ hh₀_lo hh₀_hi => ?_⟩
  obtain ⟨hx100, hlogx_ge2, hxγ5000, hxγ20, hcw_bd, hlogR_half, hlogR_40γ, h40γ_half, h2_2500_1000,
    h2_2500_half, h2_2500_40γ, hlog_sum3, hlog_4γ, h132_2γ, h132_22γ, hF_pool_ok, hF_free_ok, _⟩ :=
    harith x hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge2]
  have hx1 : x₁ ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans hx₀_base).trans hx
  have hx2 : x₂ ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans hx₀_base).trans hx
  have hx3 : x₃ ≤ x := ((le_max_right _ _).trans hx₀_base).trans hx
  -- Unpack Chebotarev conductor f ∣ 2 uE PE and verify 2 uE² PE ≤ x^(γ / 1000)
  set uE : ℕ := Module.finrank ℚ E
  set PE : ℕ := ((NumberField.discr E).natAbs.primeFactors).prod id
  have huE_pos : 0 < uE := Module.finrank_pos
  have hPE_pos : 0 < PE := Finset.prod_pos fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).pos
  obtain ⟨f, hf_pos, hf_dvd, hCheb_E⟩ := hCheb E
  have huE_le : (uE : ℝ) ≤ x ^ (γ / 5000) := by
    have hlog_PE_nn : 0 ≤ Real.log (PE : ℝ) := Real.log_nonneg (by exact_mod_cast hPE_pos)
    have h1 : Real.log (uE : ℝ) ≤ Real.log (x ^ (γ / 5000)) := by rw [Real.log_rpow hxpos]; linarith only [hE_log, hlog_PE_nn]
    exact (Real.log_le_log_iff (Nat.cast_pos.mpr huE_pos) (by positivity)).mp h1
  have hPE_le : (PE : ℝ) ≤ x ^ (γ / 5000) := by
    have hlog_uE_nn : 0 ≤ Real.log (uE : ℝ) := Real.log_nonneg (by exact_mod_cast huE_pos)
    have h1 : Real.log (PE : ℝ) ≤ Real.log (x ^ (γ / 5000)) := by rw [Real.log_rpow hxpos]; linarith only [hE_log, hlog_uE_nn]
    exact (Real.log_le_log_iff (Nat.cast_pos.mpr hPE_pos) (by positivity)).mp h1
  have h2uP_le : 2 * (uE : ℝ) * (PE : ℝ) ≤ 2 * x ^ (γ / 2500) := by
    calc 2 * (uE : ℝ) * (PE : ℝ)
        ≤ 2 * x ^ (γ / 5000) * x ^ (γ / 5000) := by
          have := mul_le_mul huE_le hPE_le (Nat.cast_nonneg PE) (by positivity); linarith only [this]
      _ = 2 * (x ^ (γ / 5000) * x ^ (γ / 5000)) := by ring
      _ = 2 * x ^ (γ / 2500) := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have h2u2P_le : 2 * (uE : ℝ) ^ 2 * (PE : ℝ) ≤ x ^ (γ / 1000) := by
    have h1 : (uE : ℝ) ^ 2 * (PE : ℝ) ≤ x ^ (3 * γ / 5000) := by
      have hu2 : (uE : ℝ) ^ 2 ≤ x ^ (2 * γ / 5000) := by
        calc (uE : ℝ) ^ 2 = (uE : ℝ) * (uE : ℝ) := sq _
          _ ≤ x ^ (γ / 5000) * x ^ (γ / 5000) := mul_le_mul huE_le huE_le (Nat.cast_nonneg _) (by positivity)
          _ = x ^ (2 * γ / 5000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      calc (uE : ℝ) ^ 2 * (PE : ℝ)
          ≤ x ^ (2 * γ / 5000) * x ^ (γ / 5000) := mul_le_mul hu2 hPE_le (Nat.cast_nonneg _) (by positivity)
        _ = x ^ (3 * γ / 5000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have h3 : (2 : ℝ) ≤ x ^ (2 * γ / 5000) :=
      hxγ5000.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
    calc 2 * (uE : ℝ) ^ 2 * (PE : ℝ)
        ≤ 2 * x ^ (3 * γ / 5000) := by linarith only [h1]
      _ ≤ x ^ (2 * γ / 5000) * x ^ (3 * γ / 5000) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = x ^ (γ / 1000) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hf_le : (f : ℝ) ≤ 2 * x ^ (γ / 2500) := by
    have h1 : f ≤ 2 * uE * PE := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) huE_pos) hPE_pos) hf_dvd
    have h2 : (f : ℝ) ≤ 2 * (uE : ℝ) * (PE : ℝ) := by exact_mod_cast h1
    exact h2.trans h2uP_le
  -- Step 1: Window lower bound and Frobenius-class pigeonhole -> P₀ ⊆ wp.S
  have hD_pos : 0 < lp.B / lp.g := Nat.div_pos (Nat.le_of_dvd lp.B_pos lp.g_dvd_B) lp.g_pos
  have hgD_eq : lp.g * (lp.B / lp.g) = lp.B := Nat.mul_div_cancel' lp.g_dvd_B
  have hgD_bd : ((lp.g * (lp.B / lp.g) : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ := by rwa [hgD_eq]
  have hr_pos : 0 < wp.r := by
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs; rw [hrs.1]; exact one_pos
    · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs; exact hrs.1.pos
  have hwp_card : x ^ (1 - γ / 1000) / (wp.r : ℝ) ≤ (wp.S.card : ℝ) := by
    have hgφ_le : (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) ≤ (Real.log x) ^ R₁ := by
      have h1 : lp.g * (lp.B / lp.g).totient ≤ lp.g * (lp.B / lp.g) := Nat.mul_le_mul_left _ (Nat.totient_le _)
      rw [hgD_eq] at h1
      exact (by exact_mod_cast h1 : (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) ≤ (lp.B : ℝ)).trans hB_x
    have hden_le : (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) * (wp.r : ℝ) * Real.log x ≤
        (Real.log x) ^ (R₁ + 1) * (wp.r : ℝ) := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      have h1 := mul_le_mul_of_nonneg_right hgφ_le hlogx_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg wp.r)
      linarith only [h2]
    have hden_pos : 0 < (lp.g : ℝ) * ((lp.B / lp.g).totient : ℝ) * (wp.r : ℝ) * Real.log x :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr lp.g_pos)
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD_pos))) (Nat.cast_pos.mpr hr_pos)) hlogx_pos
    have hlo1 : c_w * x / ((Real.log x) ^ (R₁ + 1) * (wp.r : ℝ)) ≤ (wp.S.card : ℝ) :=
      (div_le_div₀ (mul_nonneg (hc_w.le.trans hcw_wp) hxpos.le)
        (mul_le_mul_of_nonneg_right hcw_wp hxpos.le) hden_pos hden_le).trans wp.hcard
    have hlo2 : x ^ (1 - γ / 1000) / (wp.r : ℝ) ≤ c_w * x / ((Real.log x) ^ (R₁ + 1) * (wp.r : ℝ)) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := (div_le_iff₀ hc_w).mp hcw_bd
      have h4 : x * (Real.log x) ^ (R₁ + 1) ≤ c_w * x * x ^ (γ / 1000) := by
        calc x * (Real.log x) ^ (R₁ + 1) ≤ x * (x ^ (γ / 1000) * c_w) := mul_le_mul_of_nonneg_left h3 hxpos.le
          _ = c_w * x * x ^ (γ / 1000) := by ring
      have h5 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg wp.r)
      linarith only [h5]
    exact hlo2.trans hlo1
  have hwp_ne : wp.S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hwp_card))
  obtain ⟨C, b_f, P₀, hP₀_sub, hP₀_ne, _, _, hP₀_card_div, hP₀_props⟩ :=
    retain_frob_class E hf_pos hf_dvd hxpos hwp_ne
      (fun p hp => ⟨(wp.hmem p hp).1, by linarith only [(wp.hmem p hp).2.1]⟩)
      (h2uP_le.trans h2_2500_half)
  have hP₀_card : x ^ (1 - γ / 500) / (wp.r : ℝ) ≤ (P₀.card : ℝ) := by
    have h1 : x ^ (1 - γ / 500) / (wp.r : ℝ) ≤ (wp.S.card : ℝ) / (2 * (uE : ℝ) ^ 2 * (PE : ℝ)) := by
      calc x ^ (1 - γ / 500) / (wp.r : ℝ)
          = (x ^ (1 - γ / 1000) / x ^ (γ / 1000)) / (wp.r : ℝ) := by
            rw [← Real.rpow_sub hxpos]; congr 2; ring
        _ = (x ^ (1 - γ / 1000) / (wp.r : ℝ)) / x ^ (γ / 1000) := div_right_comm _ _ _
        _ ≤ (wp.S.card : ℝ) / x ^ (γ / 1000) := div_le_div_of_nonneg_right hwp_card (by positivity)
        _ ≤ (wp.S.card : ℝ) / (2 * (uE : ℝ) ^ 2 * (PE : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2u2P_le
    exact h1.trans hP₀_card_div
  -- Step 2: Reserve (Lemma 4.2) on P₀ -> F, P_rem
  obtain ⟨rd, hrd_r, hrd_sub, hrd_Prem_card⟩ :=
    hres x hx1 lp.g (lp.B / lp.g) a lp.g_pos hD_pos hgD_bd wp P₀ hP₀_sub hP₀_card
  have hF_ne : rd.F.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [rd.hF_card]
    refine Nat.floor_pos.mpr (Real.one_le_rpow hx_ge1 ?_)
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
    · simp only [hC, Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [hC, ↓reduceIte]
      have hd : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (hH₀_caseII hC).1
      nlinarith only [hd, hγ0]
  obtain ⟨p_ref, hp_ref⟩ := hF_ne
  -- Step 3: Auxiliary congruence b' mod D', Chebotarev prime p₀, and modulus M!
  have hCaseI_rd : isCaseII = false → rd.r = 1 := fun hC => by
    have hrs := wp.hr_spec; simp only [hC, Bool.false_eq_true, ↓reduceIte] at hrs
    exact hrd_r.trans hrs.1
  have hCaseII_rd : isCaseII = true → rd.r.Prime ∧ 2 < rd.r ∧ (f : ℝ) < (rd.r : ℝ) ∧
      (lp.B : ℝ) < (rd.r : ℝ) ∧ (rd.r : ℝ) < x ∧ rd.r ∣ wp.t_r ^ 2 + 1 ∧
      ∀ p ∈ rd.F ∪ rd.P_rem, p ≡ wp.t_r [MOD rd.r] := fun hC => by
    have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
    have hd : 40 < d₀ := (hH₀_caseII hC).1
    have h40_d0 : x ^ (40 * γ) ≤ x ^ ((d₀ : ℝ) * γ) := by
      have hdR : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hdR, hγ0])
    have h2d0_lt1 : 2 * (d₀ : ℝ) * γ < 1 := by
      have hH := (hH₀_caseII hC).2
      rw [hH] at hH₀_lt; unfold b0 at hH₀_lt; linarith only [hH₀_lt, hγ0]
    have h2_lt_r : 2 < wp.r := by
      have hdR : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd
      have hexp : γ / 20 ≤ (d₀ : ℝ) * γ := by
        have h40 : 40 * γ ≤ (d₀ : ℝ) * γ := by nlinarith only [hdR, hγ0]
        linarith only [h40, hγ0]
      have h1 : (2 : ℝ) < (wp.r : ℝ) :=
        lt_of_le_of_lt (hxγ20.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp)) hrs.2.1
      exact_mod_cast h1
    rw [hrd_r]
    refine ⟨hrs.1, h2_lt_r, lt_of_le_of_lt (hf_le.trans (h2_2500_40γ.le.trans h40_d0)) hrs.2.1,
      lt_of_le_of_lt (hB_x.trans (hlogR_40γ.le.trans h40_d0)) hrs.2.1,
      (calc (wp.r : ℝ) ≤ x ^ (2 * (d₀ : ℝ) * γ) := hrs.2.2.1
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx100]) h2d0_lt1
        _ = x := Real.rpow_one x),
      hrs.2.2.2.2, fun p hp => ?_⟩
    have hm := wp.hmem p (hP₀_sub (hrd_sub hp))
    simp only [hC, ↓reduceIte] at hm
    rw [Nat.ModEq, hm.2.2.2.2.2.2.2.2, Nat.mod_eq_of_lt hrs.2.2.2.1]
  obtain ⟨ℓ₀, D', b', _, hℓ₀_gt, _, hD'_ge3, hb'_cop, hB_D', _, hr_D', hℓ₀_D', hb'_B, hp_ref_f, hb'_ℓ₀, hb'_r,
      hD'_log, hF_align, hP_align⟩ :=
    build_frob_aux_congruence hb hx100 rd hf_pos hp_ref
      (fun p hp => hwp_B p (hP₀_sub (hrd_sub hp)))
      (fun p hp => (hP₀_props p (hrd_sub hp)).2.2)
      (hB_x.trans_lt hlogR_half) (hf_le.trans_lt (h2_2500_40γ.trans h40γ_half))
      hCaseI_rd hCaseII_rd
  have hp_ref_unram : ¬ p_ref ∣ (NumberField.discr E).natAbs :=
    (hP₀_props p_ref (hrd_sub (Finset.mem_union_left _ hp_ref))).1
  have hp_ref_frob : frobClass E p_ref = C :=
    (hP₀_props p_ref (hrd_sub (Finset.mem_union_left _ hp_ref))).2.1
  obtain ⟨p₀, hp₀_pr, hp₀_unram, hp₀_mod, hp₀_frob, hp₀_log_raw⟩ :=
    hCheb_E D' b' p_ref hD'_ge3 hb'_cop (rd.hmem p_ref (Finset.mem_union_left _ hp_ref)).1
      hp_ref_unram hp_ref_f
  rw [hp_ref_frob] at hp₀_frob
  obtain ⟨hp₀_gt_2x, hM_pos, hB_M, hr_M, hp₀sq_M, hL_M, hM_log_raw, hF_M, hP_M⟩ :=
    frob_modulus_props hb hBH rd hp_ref hCaseI_rd
      (fun hC => let h := hCaseII_rd hC; ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      hℓ₀_gt hℓ₀_D' hB_D' hb'_B hb'_ℓ₀
      (fun p hp => hwp_B p (hP₀_sub (hrd_sub hp))) hF_align hP_align hp₀_pr hp₀_mod
  set M : ℕ := Nat.lcm (Nat.lcm lp.B rd.r) (p₀ ^ 2 - 1)
  have hlog_p0_bd : Real.log (p₀ : ℝ) ≤ C_p0 * x ^ γ := by
    have hlog_r : Real.log (rd.r : ℝ) ≤ Real.log (x ^ (1 / 2 : ℝ)) := by
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · rw [hCaseI_rd hC, Nat.cast_one, Real.log_one]; exact Real.log_nonneg (Real.one_le_rpow hx_ge1 (by norm_num))
      · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
        have hH := (hH₀_caseII hC).2
        have h2d0 : 2 * (d₀ : ℝ) * γ ≤ 1 / 2 := by rw [hH] at hH₀_lt; unfold b0 at hH₀_lt; linarith only [hH₀_lt, hγ0]
        rw [hrd_r]
        exact Real.log_le_log (Nat.cast_pos.mpr hrs.1.pos) (hrs.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 h2d0))
    have hlog_B : Real.log (lp.B : ℝ) ≤ Real.log ((Real.log x) ^ R₁) :=
      Real.log_le_log (Nat.cast_pos.mpr lp.B_pos) hB_x
    have hlog_f : Real.log (f : ℝ) ≤ Real.log (2 * x ^ (γ / 2500)) :=
      Real.log_le_log (Nat.cast_pos.mpr hf_pos) hf_le
    have hlog_Lstar : Real.log (universalLcm x H₀ γ rd.F rd.P_rem : ℝ) ≤ C_Lstar * x ^ γ := by
      have h := rd.hLstar_log
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC <;>
        (simp only [hC, Bool.false_eq_true, ↓reduceIte] at h ⊢; dsimp only [C_Lstar]; simp only [hC, Bool.false_eq_true, ↓reduceIte]; linarith only [h])
    have hD'_ge2 : (2 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast (show 2 ≤ D' by omega)
    have hmax_D' : max 2 (D' : ℝ) = (D' : ℝ) := max_eq_right hD'_ge2
    have hmax_uE : Real.log (max 2 (uE : ℝ)) ≤ Real.log (max 2 (x ^ (γ / 5000))) :=
      Real.log_le_log (by positivity) (max_le_max_left 2 huE_le)
    have hmax_PE : Real.log (max 2 (PE : ℝ)) ≤ Real.log (max 2 (x ^ (γ / 5000))) :=
      Real.log_le_log (by positivity) (max_le_max_left 2 hPE_le)
    rw [hmax_D'] at hp₀_log_raw
    have hsum : Real.log (max 2 (uE : ℝ)) + Real.log (D' : ℝ) + Real.log (max 2 (PE : ℝ)) ≤ (C_Lstar + 4) * x ^ γ := by
      have hxγ_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hxpos γ
      linarith only [hmax_uE, hmax_PE, hD'_log, hlog_B, hlog_f, hlog_r, hlog_Lstar, hlog_sum3, hxγ_pos]
    calc Real.log (p₀ : ℝ) ≤ C_ch * (Real.log (max 2 (uE : ℝ)) + Real.log (D' : ℝ) + Real.log (max 2 (PE : ℝ))) := hp₀_log_raw
      _ ≤ C_ch * ((C_Lstar + 4) * x ^ γ) := mul_le_mul_of_nonneg_left hsum hC_ch.le
      _ = C_p0 * x ^ γ := by dsimp only [C_p0]; ring
  have hM_log_CM : Real.log (M : ℝ) ≤ C_M * x ^ γ := by
    have hlog_r : Real.log (rd.r : ℝ) ≤ Real.log (x ^ (1 / 2 : ℝ)) := by
      rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC
      · rw [hCaseI_rd hC, Nat.cast_one, Real.log_one]; exact Real.log_nonneg (Real.one_le_rpow hx_ge1 (by norm_num))
      · have hrs := wp.hr_spec; simp only [hC, ↓reduceIte] at hrs
        have hH := (hH₀_caseII hC).2
        have h2d0 : 2 * (d₀ : ℝ) * γ ≤ 1 / 2 := by rw [hH] at hH₀_lt; unfold b0 at hH₀_lt; linarith only [hH₀_lt, hγ0]
        rw [hrd_r]
        exact Real.log_le_log (Nat.cast_pos.mpr hrs.1.pos) (hrs.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 h2d0))
    have hlog_B : Real.log (lp.B : ℝ) ≤ Real.log ((Real.log x) ^ R₁) :=
      Real.log_le_log (Nat.cast_pos.mpr lp.B_pos) hB_x
    dsimp only [C_M]; linarith only [hM_log_raw, hlog_B, hlog_r, hlog_4γ, hlog_p0_bd]
  -- Steps 4–7 via `frob_assemble_step45`
  have hF_card_eq : rd.F.card = ⌊x ^ lam⌋₊ := by
    have h := rd.hF_card
    dsimp only [lam]
    rcases (Bool.eq_false_or_eq_true isCaseII).symm with hC | hC <;> simpa [hC] using h
  have hCM_ge4 : (4 : ℝ) ≤ C_M := by dsimp only [C_M]; linarith only [hCp0_pos]
  have hp₀_B : p₀ ≡ b [MOD lp.B] := (hp₀_mod.of_dvd hB_D').trans hb'_B
  have hp₀_r : isCaseII = true → p₀ ≡ wp.t_r [MOD rd.r] := fun hC =>
    (hp₀_mod.of_dvd hr_D').trans (hb'_r hC)
  obtain ⟨N_out, hlog_cnt, hN_out⟩ :=
    frob_assemble_step45 hγ0 hH₀_ge hCp0_pos hCM_ge4 hx100 hlogx_ge2 hxγ20 h132_2γ h132_22γ
      hF_pool_ok hF_free_ok hb hP₀_sub (fun p hp => ⟨(hP₀_props p hp).1, (hP₀_props p hp).2.1⟩)
      hwp_B hrd_r hrd_sub hrd_Prem_card hF_card_eq hCaseI_rd
      (fun hC => let h := hCaseII_rd hC; ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      hp₀_pr hp₀_unram hp₀_frob hp₀_gt_2x hp₀_B hp₀_r hlog_p0_bd hM_pos hB_M hr_M hp₀sq_M hL_M
      hM_log_CM hF_M hP_M hh₀_lo hh₀_hi
      (fun hhtL hL_cop_Q =>
        hprune x hx2 rd.L M rd.t rd.hL_pos rd.hL_le hL_M hM_pos hM_log_CM hhtL rd.ht_ord4 rd.P_rem
          (fun p hp => let hm := rd.hmem p (Finset.mem_union_right _ hp)
            ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1, hL_cop_Q p hp,
             hm.2.2.2.2.2.2.2.2.2.1, fun q hq => (hm.2.2.2.2.2.2.2.2.2.2.2 q hq).1⟩)
          hrd_Prem_card)
      (fun hhtL pp hpp_K₀ hL_cop_Q hS_card_lo B_pool hB_pool_sub_F hF_diff_card v₀ hv₀_sub hv₀_cop
          hv₀_ge p_circ hp_circ s hs_lo hs_hi hp₀_cop_Q y hy =>
        hassem x hx3 rd.L M rd.t rd.hL_pos rd.hL_le hL_M hM_pos hM_log_CM hhtL rd.F rd.P_rem rd.hdisj
          (fun p hp => let hm := rd.hmem p (Finset.mem_union_left _ hp); ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1⟩)
          pp hpp_K₀
          (fun p hp => let hm := rd.hmem p (Finset.mem_union_right _ (pp.hS_sub hp))
            ⟨hm.1, by linarith only [hm.2.1], hm.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1,
             hL_cop_Q p (pp.hS_sub hp), hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2⟩)
          hS_card_lo B_pool hB_pool_sub_F hF_diff_card v₀ hv₀_sub hv₀_cop hv₀_ge
          p_circ hp_circ s hs_lo hs_hi p₀ hp₀_pr.pos hp₀_cop_Q y hy)
  exact ⟨C, N_out, hlog_cnt, hN_out⟩

/-! ### Part 4: Theorem 9.1(i) and Theorem 9.1(ii) -/

/-- CRT compatibility lemma: given coprime residue classes `a mod m` and `b mod n` agreeing
modulo `gcd m n`, constructs a unit class `c mod lcm m n` reducing to both. -/
private lemma crt_lcm_coprime {m a n b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : Nat.Coprime a m) (hb : Nat.Coprime b n) (hcompat : a ≡ b [MOD Nat.gcd m n]) :
    let M := Nat.lcm m n
    ∃ c : ℕ, 0 < M ∧ m ∣ M ∧ n ∣ M ∧ Nat.Coprime c M ∧ c ≡ a [MOD m] ∧ c ≡ b [MOD n] := by
  intro M
  have hM_pos : 0 < M := Nat.lcm_pos hm hn
  let cLoc : ℕ → ℕ := fun ℓ => if n.factorization ℓ ≤ m.factorization ℓ then a else b
  obtain ⟨c, _, hc_crt⟩ := crt_exists_unique (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)
    (fun ℓ => M.factorization ℓ) cLoc
  have hM_fac : ∀ ℓ : ℕ, M.factorization ℓ = max (m.factorization ℓ) (n.factorization ℓ) := fun ℓ => by
    dsimp only [M]; rw [Nat.factorization_lcm hm.ne' hn.ne', Finsupp.sup_apply]
  have hg_fac : ∀ ℓ : ℕ, (Nat.gcd m n).factorization ℓ = min (m.factorization ℓ) (n.factorization ℓ) := fun ℓ => by
    rw [Nat.factorization_gcd hm.ne' hn.ne', Finsupp.inf_apply]
  have hM_prod : ∏ ℓ ∈ M.primeFactors, ℓ ^ (M.factorization ℓ) = M := by
    have h := Nat.prod_factorization_pow_eq_self hM_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hc_cop : Nat.Coprime c M := by
    rw [← hM_prod]
    refine Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => ?_
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hv_pos : 1 ≤ M.factorization ℓ := hℓ_pr.factorization_pos_of_dvd hM_pos.ne' (Nat.dvd_of_mem_primeFactors hℓ)
    have hmod := (hc_crt ℓ hℓ).of_dvd (dvd_pow_self ℓ (by omega))
    refine Nat.Coprime.pow_right _ ((coprime_of_modEq hℓ_pr hmod).mpr ?_)
    dsimp only [cLoc]
    split_ifs with hle
    · have hm1 : 1 ≤ m.factorization ℓ := by rw [hM_fac ℓ] at hv_pos; omega
      have hℓm : ℓ ∣ m := (dvd_pow_self ℓ (by omega)).trans ((hℓ_pr.pow_dvd_iff_le_factorization hm.ne').mpr hm1)
      exact ha.coprime_dvd_right hℓm
    · have hn1 : 1 ≤ n.factorization ℓ := by rw [hM_fac ℓ] at hv_pos; omega
      have hℓn : ℓ ∣ n := (dvd_pow_self ℓ (by omega)).trans ((hℓ_pr.pow_dvd_iff_le_factorization hn.ne').mpr hn1)
      exact hb.coprime_dvd_right hℓn
  have hc_m : c ≡ a [MOD m] := by
    have hm_prod : ∏ ℓ ∈ m.primeFactors, ℓ ^ (m.factorization ℓ) = m := by
      have h := Nat.prod_factorization_pow_eq_self hm.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [← hm_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓM : ℓ ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hℓ_pr, (Nat.dvd_of_mem_primeFactors hℓ).trans (Nat.dvd_lcm_left _ _), hM_pos.ne'⟩
    have h1 := (hc_crt ℓ hℓM).of_dvd
      (show ℓ ^ (m.factorization ℓ) ∣ ℓ ^ (M.factorization ℓ) from
        pow_dvd_pow ℓ (by rw [hM_fac ℓ]; exact le_max_left _ _))
    dsimp only [cLoc] at h1
    split_ifs at h1 with hle
    · exact h1
    · have hgdvd : ℓ ^ (m.factorization ℓ) ∣ Nat.gcd m n :=
        (hℓ_pr.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_left n hm).ne').mpr
          (by rw [hg_fac ℓ]; exact le_min le_rfl (by omega))
      exact h1.trans (hcompat.of_dvd hgdvd).symm
  have hc_n : c ≡ b [MOD n] := by
    have hn_prod : ∏ ℓ ∈ n.primeFactors, ℓ ^ (n.factorization ℓ) = n := by
      have h := Nat.prod_factorization_pow_eq_self hn.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [← hn_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓM : ℓ ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hℓ_pr, (Nat.dvd_of_mem_primeFactors hℓ).trans (Nat.dvd_lcm_right _ _), hM_pos.ne'⟩
    have h1 := (hc_crt ℓ hℓM).of_dvd
      (show ℓ ^ (n.factorization ℓ) ∣ ℓ ^ (M.factorization ℓ) from
        pow_dvd_pow ℓ (by rw [hM_fac ℓ]; exact le_max_right _ _))
    dsimp only [cLoc] at h1
    split_ifs at h1 with hle
    · have hgdvd : ℓ ^ (n.factorization ℓ) ∣ Nat.gcd m n :=
        (hℓ_pr.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_left n hm).ne').mpr
          (by rw [hg_fac ℓ]; exact le_min hle le_rfl)
      exact h1.trans (hcompat.of_dvd hgdvd)
    · exact h1
  exact ⟨c, hM_pos, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _, hc_cop, hc_m, hc_n⟩

/-- **Theorem 9.1(i) (`thm_frob_i`)**:
For fixed `0 < κ < 1/4`, `ε > 0`, and lower prime cutoff `L_min`, for every sufficiently
large `T`, every reduced progression `a mod m` with `m ≤ (log log T)^κ`, and every finite
Galois number field `E / ℚ` with `log [E:ℚ] + log rad(disc E) ≤ (γ₀ / 10000) log log T`,
there exist a conjugacy class `C ∈ ConjClasses Gal(E/ℚ)` and at least `T^(10 γ₀)` full
Williams numbers `n ∈ [T^(1 - ε), T)` such that `n ≡ a [MOD m]` and every prime `p ∣ n`
satisfies `L_min < p`, `p ≡ a [MOD m]`, `p ∤ disc E`, and `frobClass E p = C`. -/
theorem thm_frob_i
    (hA : AnalyticInputs) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1 / 4)
    {ε : ℝ} (hε : 0 < ε) (L_min : ℕ) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∀ {m a : ℕ}, 0 < m → Nat.Coprime a m →
          (m : ℝ) ≤ (Real.log (Real.log T)) ^ κ →
          ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
            Real.log (Module.finrank ℚ E : ℝ) +
              Real.log ((((NumberField.discr E).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
              (gamma0 / 10000) * Real.log (Real.log T) →
            ∃ (C : ConjClasses (E ≃ₐ[ℚ] E)) (N_out : Finset ℕ),
              T ^ (10 * gamma0) ≤ (N_out.card : ℝ) ∧
              ∀ n ∈ N_out,
                IsFullWilliams n ∧
                T ^ (1 - ε) ≤ (n : ℝ) ∧ (n : ℝ) < T ∧
                n ≡ a [MOD m] ∧
                ∀ p ∈ n.primeFactors,
                  L_min < p ∧ p ≡ a [MOD m] ∧
                  ¬ p ∣ (NumberField.discr E).natAbs ∧
                  frobClass E p = C := by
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
  obtain ⟨c_w, hc_w, x_win, hx_win, hwin⟩ :=
    localPrescription_window_i hA.smoothMass hA.hughes hA.pntMertens
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2)
  obtain ⟨C_rep, C_p0, x_as, hC_rep, hC_p0, hx_as, hassem⟩ :=
    frob_assemble_from_window hA (α := γ / 4) (γ := γ) (H₀ := 40) (R₁ := 2) (c_w := c_w)
      (isCaseII := false) (d₀ := 0) (by positivity) hγ0 hγ_tiny (by linarith only [hγ0])
      le_rfl h40γ_lt_b0 (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) le_rfl hc_w
  -- Auxiliary parameters for selecting x_min
  set ε_eff : ℝ := min ε (1 / 2)
  have hε_pos : 0 < ε_eff := lt_min hε (by norm_num)
  have hε_le : ε_eff ≤ ε := min_le_left _ _
  have hε_half : ε_eff ≤ 1 / 2 := min_le_right _ _
  set η : ℝ := (1 / 3 - κ) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hκ]
  -- Choose large threshold x_min ≥ max x_win x_as
  set M_log : ℝ := max (max (720 ^ (1 / η)) (((2 / η) ^ (2 / η)) + 100))
    (max (4 / ε_eff ^ 2 + 16 / ε_eff) (720 ^ (2 / 3 : ℝ) + 10))
  set M_pow : ℝ := max (max ((C_p0 + 4) * (1 / γ)) ((C_rep + 133) / γ))
    (max ((133 * 4 / ε_eff) + 100) ((2 / γ) + 100))
  set x_min : ℝ := max (max x_win x_as)
    (max (max (2 * (L_min : ℝ) + 100) (Real.exp M_log)) (M_pow ^ (1 / γ)))
  have hx_min100 : 100 ≤ x_min :=
    hx_win.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hx_min_pos : 0 < x_min := by linarith only [hx_min100]
  set T₀ : ℝ := max (Real.exp (x_min ^ (24 * γ) * Real.log x_min)) (max x_min 100)
  have hT₀100 : 100 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T₀, hT₀100, fun T hT {m a} hm hcop hm_bd E _ _ _ hE_bd => ?_⟩
  have hT100 : 100 ≤ T := hT₀100.trans hT
  have hT_pos : 0 < T := by linarith only [hT100]
  have hx_min_le_T : x_min ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  -- Solve x^(24 γ) * log x = log T on [x_min, T] by IVT!
  let f_ivt : ℝ → ℝ := fun t => t ^ (24 * γ) * Real.log t
  have hf_cont : ContinuousOn f_ivt (Set.Icc x_min T) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hx_min_pos ht.1).ne')
      (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hx_min_pos ht.1).ne')
  have hf_lo : f_ivt x_min ≤ Real.log T := by
    have h1 : Real.exp (x_min ^ (24 * γ) * Real.log x_min) ≤ T := (le_max_left _ _).trans hT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hf_hi : Real.log T ≤ f_ivt T := by
    have h1 : (1 : ℝ) ≤ T ^ (24 * γ) := Real.one_le_rpow (by linarith only [hT100]) (by positivity)
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT100])
    dsimp only [f_ivt]; nlinarith only [h1, hlogT_nn]
  obtain ⟨x, ⟨hx_ge_min, _⟩, hx_eq⟩ := intermediate_value_Icc hx_min_le_T hf_cont ⟨hf_lo, hf_hi⟩
  have hx_win_le : x_win ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_ge_min
  have hx_as_le : x_as ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_ge_min
  have hx100 : 100 ≤ x := hx_min100.trans hx_ge_min
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hlogx_ge_Mlog : M_log ≤ Real.log x := by
    have h1 : Real.exp M_log ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx_ge_min
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hxγ_ge_Mpow : M_pow ≤ x ^ γ := by
    have hM_pos : 0 < M_pow := lt_of_lt_of_le (by norm_num)
      ((by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hγ0] : (100 : ℝ) ≤ 2 / γ + 100).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have h1 : M_pow ^ (1 / γ) ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge_min
    calc M_pow = (M_pow ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
      _ ≤ x ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ0.le
  have hlogx_ge10 : 10 ≤ Real.log x := by
    have : (10 : ℝ) ≤ 720 ^ (2 / 3 : ℝ) + 10 := by
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 720) (2 / 3 : ℝ)]
    exact (this.trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogx_ge_Mlog
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge10]
  have hxγ_ge100 : 100 ≤ x ^ γ :=
    ((by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hγ0] : (100 : ℝ) ≤ 2 / γ + 100).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hxγ_ge_Mpow
  -- Key relation: log T = x^(24 γ) * log x ≤ x, so log log T ≤ log x!
  have hlogT_eq : Real.log T = x ^ (24 * γ) * Real.log x := hx_eq.symm
  have hlogT_le_x : Real.log T ≤ x := by
    have hlog_le : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ))
      rw [Real.log_rpow hxpos] at h1
      have h2 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith only [h1]
      have h4 : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx_ge1 (show γ ≤ 1 / 4 by linarith only [hγ_tiny])
        linarith only [hxγ_ge100, this]
      calc Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := h2
        _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    calc Real.log T = x ^ (24 * γ) * Real.log x := hlogT_eq
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_tiny]))
            hlog_le hlogx_pos.le (by positivity)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  have hlogT_pos : 0 < Real.log T := by rw [hlogT_eq]; positivity
  have hllT_le_lx : Real.log (Real.log T) ≤ Real.log x := Real.log_le_log hlogT_pos hlogT_le_x
  have hllT_pos : 0 < Real.log (Real.log T) := by
    have h1 : (1 : ℝ) < Real.log T := by
      rw [hlogT_eq]
      have : (1 : ℝ) ≤ x ^ (24 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
      nlinarith only [this, hlogx_ge10]
    exact Real.log_pos h1
  -- Bound E and lift (m, a) via common_local_lift_bounds!
  have hE_x : Real.log (Module.finrank ℚ E : ℝ) +
      Real.log ((((NumberField.discr E).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
      (γ / 5000) * Real.log x := by
    have h1 : (γ / 10000) * Real.log (Real.log T) ≤ (γ / 10000) * Real.log x :=
      mul_le_mul_of_nonneg_left hllT_le_lx (by positivity)
    nlinarith only [hE_bd, h1, hlogx_pos, hγ0]
  have hm_lx : (m : ℝ) ≤ (Real.log x) ^ κ :=
    hm_bd.trans (Real.rpow_le_rpow hllT_pos.le hllT_le_lx hκ0.le)
  obtain ⟨lp, hd1, hBH, hmB, hb_mod, _, hB_le, hratio_le⟩ :=
    common_local_lift_bounds hm hcop (Or.inl rfl) le_rfl (fun h => absurd h (by decide))
  have hB_x : (lp.B : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := by
    have h720 : (720 : ℝ) ≤ (Real.log x) ^ (3 / 2 : ℝ) := by
      have h1 : (720 : ℝ) ^ (2 / 3 : ℝ) ≤ Real.log x :=
        ((by linarith : (720 : ℝ) ^ (2 / 3 : ℝ) ≤ 720 ^ (2 / 3 : ℝ) + 10).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans hlogx_ge_Mlog
      calc (720 : ℝ) = ((720 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (Real.log x) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hm2 : (m : ℝ) ^ 2 ≤ (Real.log x) ^ (1 / 2 : ℝ) := by
      calc (m : ℝ) ^ 2 ≤ ((Real.log x) ^ κ) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_lx 2
        _ = (Real.log x) ^ (2 * κ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le, Nat.cast_ofNat, mul_comm]
        _ ≤ (Real.log x) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge10]) (by linarith only [hκ])
    calc (lp.B : ℝ) ≤ 720 * (m : ℝ) ^ 2 := hB_le
      _ ≤ (Real.log x) ^ (3 / 2 : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) := mul_le_mul h720 hm2 (by positivity) (by positivity)
      _ = (Real.log x) ^ (2 : ℝ) := by rw [← Real.rpow_add hlogx_pos]; norm_num
  have hratio_x : (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log x) ^ (1 / 3 : ℝ) := by
    have h720 : (720 : ℝ) ≤ (Real.log x) ^ η := by
      have h1 : (720 : ℝ) ^ (1 / η) ≤ Real.log x :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hlogx_ge_Mlog
      calc (720 : ℝ) = ((720 : ℝ) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
        _ ≤ (Real.log x) ^ η := Real.rpow_le_rpow (by positivity) h1 hη_pos.le
    have hlogm1 : Real.log (m : ℝ) + 1 ≤ (Real.log x) ^ η := by
      have h1 : Real.log (m : ℝ) ≤ Real.log ((Real.log x) ^ κ) :=
        Real.log_le_log (Nat.cast_pos.mpr hm) hm_lx
      rw [Real.log_rpow hlogx_pos] at h1
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogx_pos (η / 2))
      rw [Real.log_rpow hlogx_pos] at h2
      have h3 : Real.log (Real.log x) ≤ (2 / η) * (Real.log x) ^ (η / 2) := by
        have hpos : 0 < η / 2 := by linarith only [hη_pos]
        have hmul := (le_div_iff₀' hpos).mpr (by linarith only [h2] : (η / 2) * Real.log (Real.log x) ≤ (Real.log x) ^ (η / 2))
        calc Real.log (Real.log x) ≤ (Real.log x) ^ (η / 2) / (η / 2) := hmul
          _ = (2 / η) * (Real.log x) ^ (η / 2) := by field_simp [hη_pos.ne']
      have h4 : 2 / η ≤ (Real.log x) ^ (η / 2) := by
        have hle : (2 / η) ^ (2 / η) ≤ Real.log x :=
          ((by linarith : (2 / η) ^ (2 / η) ≤ (2 / η) ^ (2 / η) + 100).trans
            ((le_max_right _ _).trans (le_max_left _ _))).trans hlogx_ge_Mlog
        calc 2 / η = ((2 / η) ^ (2 / η)) ^ (η / 2) := by
              rw [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη_pos.ne'], Real.rpow_one]
          _ ≤ (Real.log x) ^ (η / 2) := Real.rpow_le_rpow (by positivity) hle (by linarith only [hη_pos])
      have hll_le : Real.log (Real.log x) ≤ (Real.log x) ^ η := by
        calc Real.log (Real.log x) ≤ (2 / η) * (Real.log x) ^ (η / 2) := h3
          _ ≤ (Real.log x) ^ (η / 2) * (Real.log x) ^ (η / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (Real.log x) ^ η := by rw [← Real.rpow_add hlogx_pos]; congr 1; ring
      have hκ_le : κ * Real.log (Real.log x) ≤ (1 / 2 : ℝ) * (Real.log x) ^ η := by
        have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith only [hlogx_ge10])
        nlinarith only [hκ, hll_le, hll_nn]
      have h2_le : (2 : ℝ) ≤ (Real.log x) ^ η := by linarith only [h720]
      linarith only [h1, hκ_le, h2_le]
    calc (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ 720 * (m : ℝ) * (Real.log (m : ℝ) + 1) := hratio_le
      _ ≤ (Real.log x) ^ η * (Real.log x) ^ κ * (Real.log x) ^ η :=
          mul_le_mul (mul_le_mul h720 hm_lx (Nat.cast_nonneg _) (by positivity)) hlogm1
            (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)]) (by positivity)
      _ = (Real.log x) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]; congr 1; dsimp only [η]; ring
  -- Call window & unified Section 9.3 assembler!
  obtain ⟨b, hb, a_w, ha_w, wp, hcw_wp, hwp_B⟩ := hwin x hx_win_le lp hB_x hratio_x
  set h₀ : ℕ := ⌊(1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * x ^ (24 * γ)⌋₊
  have hlx_mhalf : (Real.log x) ^ (-(1 / 2 : ℝ)) ≤ ε_eff / 2 := by
    have h1 : 4 / ε_eff ^ 2 ≤ Real.log x :=
      ((by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hε_pos] : 4 / ε_eff ^ 2 ≤ 4 / ε_eff ^ 2 + 16 / ε_eff).trans
        ((le_max_left _ _).trans (le_max_right _ _))).trans hlogx_ge_Mlog
    rw [Real.rpow_neg hlogx_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hlogx_pos _) (by positivity)]
    have h2 : (2 / ε_eff) = (4 / ε_eff ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (4 / ε_eff ^ 2 : ℝ) = (2 / ε_eff) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [show (ε_eff / 2)⁻¹ = 2 / ε_eff by field_simp [hε_pos.ne'], h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hh₀_hi_raw : (h₀ : ℝ) ≤ (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * x ^ (24 * γ) :=
    Nat.floor_le (mul_nonneg (by linarith only [hlx_mhalf, hε_half]) (by positivity))
  have hh₀_lo_raw : (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * x ^ (24 * γ) - 1 ≤ (h₀ : ℝ) :=
    sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  have hh₀_lo : x ^ (23 * γ) ≤ (h₀ : ℝ) := by
    have h1 : (1 / 2 : ℝ) * x ^ (24 * γ) ≤ (h₀ : ℝ) := by
      have h2 : (4 : ℝ) ≤ x ^ (24 * γ) := by
        have := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : γ ≤ 24 * γ))
        linarith only [this]
      have h3 : (3 / 4 : ℝ) ≤ 1 - (Real.log x) ^ (-(1 / 2 : ℝ)) := by linarith only [hlx_mhalf, hε_half]
      nlinarith only [hh₀_lo_raw, h2, h3]
    have h2 : 2 * x ^ (23 * γ) ≤ x ^ (24 * γ) := by
      calc 2 * x ^ (23 * γ) ≤ x ^ γ * x ^ (23 * γ) := mul_le_mul_of_nonneg_right (by linarith only [hxγ_ge100]) (by positivity)
        _ = x ^ (24 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith only [h1, h2]
  have hh₀_hi : (h₀ : ℝ) ≤ (1 / 6 : ℝ) * x ^ (99 * γ) := by
    have h1 : (h₀ : ℝ) ≤ x ^ (24 * γ) := by
      have : (Real.log x) ^ (-(1 / 2 : ℝ)) ≥ 0 := Real.rpow_nonneg hlogx_pos.le _
      nlinarith only [hh₀_hi_raw, this, Real.rpow_pos_of_pos hxpos (24 * γ)]
    have h2 : 6 * x ^ (24 * γ) ≤ x ^ (99 * γ) := by
      have h6 : (6 : ℝ) ≤ x ^ (75 * γ) := by
        have := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : γ ≤ 75 * γ))
        linarith only [this]
      calc 6 * x ^ (24 * γ) ≤ x ^ (75 * γ) * x ^ (24 * γ) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = x ^ (99 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith only [h1, h2]
  obtain ⟨C, N_out, hlog_cnt, hN_out⟩ :=
    hassem x hx_as_le lp b a_w hd1 hBH hb ha_w hB_x wp hcw_wp hwp_B E hE_x h₀ hh₀_lo
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hh₀_hi)
  simp only [Bool.false_eq_true, ↓reduceIte] at hlog_cnt hN_out
  -- Verify T^(10 γ) ≤ |N_out|
  have hcard_ge : T ^ (10 * γ) ≤ (N_out.card : ℝ) := by
    set B₀ : ℕ := ⌊(⌊x ^ (99 * γ)⌋₊ : ℝ) / 3⌋₊
    set I_max : ℕ := ⌊132 * x ^ (γ / 100)⌋₊
    have hB0_lo : (1 / 4 : ℝ) * x ^ (99 * γ) ≤ (B₀ : ℝ) := by
      have h1 : (⌊x ^ (99 * γ)⌋₊ : ℝ) / 3 - 1 ≤ (B₀ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
      have h2 : x ^ (99 * γ) - 1 ≤ (⌊x ^ (99 * γ)⌋₊ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
      have h99 : (100 : ℝ) ≤ x ^ (99 * γ) := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
      linarith only [h1, h2, h99]
    have hB0_hi : (B₀ : ℝ) + 1 ≤ x := by
      have h1 : (B₀ : ℝ) ≤ x ^ (99 * γ) / 3 :=
        (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
      have h2 : x ^ (99 * γ) ≤ x := by
        calc x ^ (99 * γ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_tiny])
          _ = x := Real.rpow_one x
      linarith only [h1, h2, hx100]
    have hB0_div_h0 : x ^ (70 * γ) ≤ (B₀ : ℝ) / (h₀ : ℝ) := by
      have hh₀_le_24 : (h₀ : ℝ) ≤ x ^ (24 * γ) := by
        have : 0 ≤ (Real.log x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlogx_pos.le _
        nlinarith only [hh₀_hi_raw, this, Real.rpow_pos_of_pos hxpos (24 * γ)]
      have hh₀_pos : (0 : ℝ) < (h₀ : ℝ) := lt_of_lt_of_le (by positivity) hh₀_lo
      rw [le_div_iff₀ hh₀_pos]
      have h4 : (4 : ℝ) ≤ x ^ (5 * γ) := by
        have := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : γ ≤ 5 * γ))
        linarith only [this]
      calc x ^ (70 * γ) * (h₀ : ℝ) ≤ x ^ (70 * γ) * x ^ (24 * γ) := mul_le_mul_of_nonneg_left hh₀_le_24 (by positivity)
        _ = (1 / 4 : ℝ) * (4 * x ^ (94 * γ)) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (1 / 4 : ℝ) * (x ^ (5 * γ) * x ^ (94 * γ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by norm_num)
        _ = (1 / 4 : ℝ) * x ^ (99 * γ) := by rw [← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ (B₀ : ℝ) := hB0_lo
    have hlog_ratio : 70 * γ * Real.log x ≤ Real.log ((B₀ : ℝ) / (h₀ : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hxpos (70 * γ)) hB0_div_h0
      rwa [Real.log_rpow hxpos] at h1
    have hmain : 35 * γ * Real.log T ≤ (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) := by
      have hh₀_half : (1 / 2 : ℝ) * x ^ (24 * γ) ≤ (h₀ : ℝ) := by
        have h2 : (4 : ℝ) ≤ x ^ (24 * γ) := by
          have := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0] : γ ≤ 24 * γ))
          linarith only [this]
        have h3 : (3 / 4 : ℝ) ≤ 1 - (Real.log x) ^ (-(1 / 2 : ℝ)) := by linarith only [hlx_mhalf, hε_half]
        nlinarith only [hh₀_lo_raw, h2, h3]
      calc 35 * γ * Real.log T = ((1 / 2 : ℝ) * x ^ (24 * γ)) * (70 * γ * Real.log x) := by rw [hlogT_eq]; ring
        _ ≤ (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) := mul_le_mul hh₀_half hlog_ratio (by positivity) (by positivity)
    have herr : ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1) ≤ γ * Real.log T := by
      have hm_le : ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) ≤ (C_rep + 133) * x ^ (21 * γ) := by
        push_cast
        have hI : (I_max : ℝ) ≤ 132 * x ^ (γ / 100) := Nat.floor_le (by positivity)
        have hR : (⌊C_rep * x ^ (21 * γ)⌋₊ : ℝ) ≤ C_rep * x ^ (21 * γ) := Nat.floor_le (by positivity)
        have hpow : x ^ (γ / 100) ≤ x ^ (21 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
        nlinarith only [hI, hR, hpow, Real.rpow_pos_of_pos hxpos (21 * γ)]
      have hC_le : C_rep + 133 ≤ γ * x ^ (3 * γ) := by
        have h1 : (C_rep + 133) / γ ≤ x ^ γ := ((le_max_right _ _).trans (le_max_left _ _)).trans hxγ_ge_Mpow
        have h2 := (div_le_iff₀ hγ0).mp h1
        have h3 : x ^ γ ≤ x ^ (3 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])
        nlinarith only [h2, h3, hγ0]
      have hlogB : Real.log ((B₀ : ℝ) + 1) ≤ Real.log x := Real.log_le_log (by positivity) hB0_hi
      calc ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1)
          ≤ ((C_rep + 133) * x ^ (21 * γ)) * Real.log x := mul_le_mul hm_le hlogB (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B₀])) (by positivity)
        _ ≤ (γ * x ^ (3 * γ) * x ^ (21 * γ)) * Real.log x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity)) hlogx_pos.le
        _ = γ * Real.log T := by rw [hlogT_eq, mul_assoc γ, ← Real.rpow_add hxpos]; ring_nf
    have hlog_N : 10 * γ * Real.log T ≤ Real.log (N_out.card : ℝ) := by
      nlinarith only [hlog_cnt, hmain, herr, hγ0, hlogT_pos]
    have hN_pos : 0 < (N_out.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : N_out.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      rw [h0, Nat.cast_zero, Real.log_zero] at hlog_N
      nlinarith only [hlog_N, hγ0, hlogT_pos]
    calc T ^ (10 * γ) = Real.exp (10 * γ * Real.log T) := by rw [Real.rpow_def_of_pos hT_pos]; ring_nf
      _ ≤ Real.exp (Real.log (N_out.card : ℝ)) := Real.exp_le_exp.mpr hlog_N
      _ = (N_out.card : ℝ) := Real.exp_log hN_pos
  refine ⟨C, N_out, hcard_ge, fun n hn => ?_⟩
  obtain ⟨hfull, hlog_lo, hlog_hi, hn_B, _, hpf⟩ := hN_out n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hfull.1.pos
  -- Upper bound: n < T
  have hn_lt_T : (n : ℝ) < T := by
    have hCp_small : (C_p0 + 3) * x ^ (2 * γ) < (Real.log x) ^ (-(1 / 2 : ℝ)) * x ^ (24 * γ) := by
      have h1 : C_p0 + 4 ≤ γ * x ^ γ := by
        have ha : (C_p0 + 4) * (1 / γ) ≤ x ^ γ := ((le_max_left _ _).trans (le_max_left _ _)).trans hxγ_ge_Mpow
        have hb : (C_p0 + 4) / γ ≤ x ^ γ := by simpa only [mul_one_div] using ha
        exact (div_le_iff₀' hγ0).mp hb
      have hlog_le : (Real.log x) ^ (1 / 2 : ℝ) ≤ x ^ γ := by
        have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos γ)
        rw [Real.log_rpow hxpos] at h2
        have h3 : Real.log x ≤ (1 / γ) * x ^ γ := by
          have := (le_div_iff₀' hγ0).mpr (by linarith only [h2] : γ * Real.log x ≤ x ^ γ)
          simpa only [one_div_mul_eq_div] using this
        have h4 : 1 / γ ≤ x ^ γ := by
          have h12 : 1 / γ ≤ 2 / γ + 100 := by
            have := div_pos (by norm_num : (0 : ℝ) < 1) hγ0
            have h2eq : 2 / γ = 2 * (1 / γ) := by ring
            linarith only [this, h2eq]
          exact (h12.trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxγ_ge_Mpow
        have h5 : Real.log x ≤ x ^ (2 * γ) := by
          calc Real.log x ≤ (1 / γ) * x ^ γ := h3
            _ ≤ x ^ γ * x ^ γ := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = x ^ (2 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        calc (Real.log x) ^ (1 / 2 : ℝ) ≤ (x ^ (2 * γ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hlogx_pos.le h5 (by norm_num)
          _ = x ^ γ := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
      have hprod : (C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ) < x ^ (22 * γ) := by
        have h1' : C_p0 + 3 < x ^ γ := by
          have : γ * x ^ γ ≤ x ^ γ := by nlinarith only [hγ_tiny, Real.rpow_pos_of_pos hxpos γ]
          linarith only [h1, this]
        have hmul : (C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ) < x ^ (2 * γ) := by
          calc (C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ)
              < x ^ γ * (Real.log x) ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hlogx_pos _)
            _ ≤ x ^ γ * x ^ γ := mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = x ^ (2 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        exact hmul.trans_le (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0]))
      rw [Real.rpow_neg hlogx_pos.le, inv_mul_eq_div, lt_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      calc (C_p0 + 3) * x ^ (2 * γ) * (Real.log x) ^ (1 / 2 : ℝ)
          = ((C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ)) * x ^ (2 * γ) := by ring
        _ < x ^ (22 * γ) * x ^ (2 * γ) := mul_lt_mul_of_pos_right hprod (by positivity)
        _ = x ^ (24 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have hlog_lt : Real.log (n : ℝ) < Real.log T := by
      have h1 : (h₀ : ℝ) * Real.log x ≤ (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * x ^ (24 * γ) * Real.log x :=
        mul_le_mul_of_nonneg_right hh₀_hi_raw hlogx_pos.le
      have h2 : (C_p0 + 3) * x ^ (2 * γ) * Real.log x < (Real.log x) ^ (-(1 / 2 : ℝ)) * x ^ (24 * γ) * Real.log x :=
        mul_lt_mul_of_pos_right hCp_small hlogx_pos
      rw [hlogT_eq]; linarith only [hlog_hi, h1, h2]
    exact (Real.log_lt_log_iff hn_pos hT_pos).mp hlog_lt
  -- Lower bound: T^(1 - ε) ≤ n
  have hn_ge_T : T ^ (1 - ε) ≤ (n : ℝ) := by
    have hI_small : ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) + 1 ≤ (ε_eff / 4) * x ^ (24 * γ) := by
      have hI_le : ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) ≤ 132 * x ^ (γ / 100) := Nat.floor_le (by positivity)
      have h1 : (133 * 4 / ε_eff) ≤ x ^ γ :=
        ((by linarith : 133 * 4 / ε_eff ≤ 133 * 4 / ε_eff + 100).trans
          ((le_max_left _ _).trans (le_max_right _ _))).trans hxγ_ge_Mpow
      have h2 : 133 ≤ (ε_eff / 4) * x ^ γ := by
        have := (div_le_iff₀ hε_pos).mp h1; linarith only [this]
      have h3 : (1 : ℝ) ≤ x ^ (γ / 100) := Real.one_le_rpow hx_ge1 (by positivity)
      calc ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) + 1 ≤ 133 * x ^ (γ / 100) := by linarith only [hI_le, h3]
        _ ≤ ((ε_eff / 4) * x ^ γ) * x ^ (γ / 100) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε_eff / 4) * x ^ (γ + γ / 100) := by rw [mul_assoc, ← Real.rpow_add hxpos]
        _ ≤ (ε_eff / 4) * x ^ (24 * γ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ0])) (by positivity)
    have hlog2_small : Real.log 2 ≤ (ε_eff / 4) * Real.log x := by
      have h1 : 16 / ε_eff ≤ Real.log x :=
        ((by linarith [div_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hε_pos 2)] : 16 / ε_eff ≤ 4 / ε_eff ^ 2 + 16 / ε_eff).trans
          ((le_max_left _ _).trans (le_max_right _ _))).trans hlogx_ge_Mlog
      have h2 : 4 ≤ (ε_eff / 4) * Real.log x := by
        have := (div_le_iff₀ hε_pos).mp h1; linarith only [this]
      linarith only [h2, Real.log_two_lt_d9]
    have hlog_ge : (1 - ε_eff) * Real.log T ≤ Real.log (n : ℝ) := by
      have h1 : (1 - 3 * ε_eff / 4) * x ^ (24 * γ) ≤ (h₀ : ℝ) - ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlx_mhalf (Real.rpow_nonneg hxpos.le (24 * γ))
        linarith only [hh₀_lo_raw, hI_small, this]
      have h2 : (1 - ε_eff / 4) * Real.log x ≤ Real.log (x / 2) := by
        rw [Real.log_div hxpos.ne' (by norm_num)]; linarith only [hlog2_small]
      have hmul : (1 - ε_eff) * Real.log T ≤ ((1 - 3 * ε_eff / 4) * x ^ (24 * γ)) * ((1 - ε_eff / 4) * Real.log x) := by
        rw [hlogT_eq]
        have hcoef : 1 - ε_eff ≤ (1 - 3 * ε_eff / 4) * (1 - ε_eff / 4) := by nlinarith only [hε_pos]
        have hnn : 0 ≤ x ^ (24 * γ) * Real.log x := by positivity
        nlinarith only [hcoef, hnn]
      have h1_nn : 0 ≤ (h₀ : ℝ) - ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) :=
        le_trans (by nlinarith only [hε_half, Real.rpow_pos_of_pos hxpos (24 * γ)]) h1
      exact hmul.trans ((mul_le_mul h1 h2 (by nlinarith only [hε_half, hlogx_pos]) h1_nn).trans hlog_lo)
    have hT_eff : T ^ (1 - ε_eff) ≤ (n : ℝ) := by
      calc T ^ (1 - ε_eff) = Real.exp ((1 - ε_eff) * Real.log T) := by rw [Real.rpow_def_of_pos hT_pos]; ring_nf
        _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_ge
        _ = (n : ℝ) := Real.exp_log hn_pos
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT100]) (by linarith only [hε_le])).trans hT_eff
  have hn_m : n ≡ a [MOD m] := (hn_B.of_dvd hmB).trans (hb_mod b hb)
  refine ⟨hfull, hn_ge_T, hn_lt_T, hn_m, fun p hp => ?_⟩
  obtain ⟨hp_gt, hp_B, _, hp_unram, hp_frob⟩ := hpf p hp
  have hL_lt_p : L_min < p := by
    have h1 : 2 * (L_min : ℝ) + 100 ≤ x :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx_ge_min
    exact (Nat.cast_lt (α := ℝ)).mp (by linarith only [h1, hp_gt])
  exact ⟨hL_lt_p, (hp_B.of_dvd hmB).trans (hb_mod b hb), hp_unram, hp_frob⟩

/-- Helper finishing `thm_frob_ii` once the single scale `x` and `WindowPrimes` at `i₀`
have been chosen (plain real parameters so `x` is never unfolded). -/
private lemma thm_frob_ii_finish
    {K θ ε γ_min γ C_rep C_p0 x T₁ : ℝ} {d₀ m a R_min L_min r t_r : ℕ}
    (hK : 1 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε)
    (hd₀R : (40 : ℝ) < (d₀ : ℝ)) (hd₀_div_K : 40 < (d₀ : ℝ) / K)
    (hγ_min_pos : 0 < γ_min) (hγ_ge_min : γ_min ≤ γ) (hγ_tiny : γ < 1 / 400000)
    (h4d0γ : (4 * (d₀ : ℝ)) * γ < b0)
    (hCrep_pos : 0 < C_rep) (_hCp0_pos : 0 < C_p0)
    (hx100 : 100 ≤ x) (hlogx_ge100 : 100 ≤ Real.log x)
    (h2L_le : 2 * (L_min : ℝ) + 100 ≤ x)
    (hlogx_eps : 64 / (min ε (1 / 2)) ^ 2 + 16 / (min ε (1 / 2)) ≤ Real.log x)
    (hxγmin_100 : 100 ≤ x ^ γ_min)
    (hxγmin_R : (R_min : ℝ) ≤ x ^ γ_min)
    (hxγmin_T1 : Real.log (max 1 T₁) / (θ * Real.log 2) ≤ x ^ γ_min)
    (hxγmin_4 : 4 / (θ * Real.log 2 * γ_min) ≤ x ^ γ_min)
    (hxγmin_Cp0 : (C_p0 + 4) * (1 / γ_min) ≤ x ^ γ_min)
    (hxγmin_Crep : 4 * (C_rep + 133) / (((d₀ : ℝ) - 1) * γ_min) ≤ x ^ γ_min)
    (hxγmin_eps : 133 * 4 / (min ε (1 / 2)) ≤ x ^ γ_min)
    (hxγmin_inv : 2 / γ_min ≤ x ^ γ_min)
    (hr_pr : r.Prime) (hr_lo : x ^ ((d₀ : ℝ) * γ) < (r : ℝ))
    (hr_hi : (r : ℝ) ≤ x ^ (2 * (d₀ : ℝ) * γ)) (hr_sq : r ∣ t_r ^ 2 + 1)
    {lp : LocalPrescription 1 3} {b : ℕ} (hmB : m ∣ lp.B) (h240B : 240 ∣ lp.B)
    (hb_m : b ≡ a [MOD m]) (hb_240 : b ≡ 83 [MOD 240])
    (E : ℝ → Type) [∀ T, Field (E T)] [∀ T, NumberField (E T)] [∀ T, IsGalois ℚ (E T)]
    (hT₁ : ∀ T : ℝ, T₁ ≤ T →
      Real.log (Module.finrank ℚ (E T) : ℝ) +
        Real.log ((((NumberField.discr (E T)).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
        (1 / (10000 * (d₀ : ℝ))) * Real.log (Real.log T))
    (hassem_call :
      let T_r : ℝ := (2 : ℝ) ^ (θ * (r : ℝ) ^ K⁻¹)
      Real.log (Module.finrank ℚ (E T_r) : ℝ) +
        Real.log ((((NumberField.discr (E T_r)).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
        (γ / 5000) * Real.log x →
      ∀ (h₀ : ℕ), x ^ (23 * γ) ≤ (h₀ : ℝ) →
        (h₀ : ℝ) ≤ (1 / 6 : ℝ) * x ^ ((3 * (d₀ : ℝ) - 1) * γ) →
        let B₀ : ℕ := ⌊(⌊x ^ ((3 * (d₀ : ℝ) - 1) * γ)⌋₊ : ℝ) / 3⌋₊
        let I_max : ℕ := ⌊132 * x ^ (γ / 100)⌋₊
        ∃ (C : ConjClasses (E T_r ≃ₐ[ℚ] E T_r)) (N_out : Finset ℕ),
          (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) -
            ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1) ≤
            Real.log (N_out.card : ℝ) ∧
          ∀ n ∈ N_out,
            IsFullWilliams n ∧
            ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
            Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ) * Real.log x ∧
            n ≡ b [MOD lp.B] ∧
            n ≡ t_r [MOD r] ∧
            ∀ p ∈ n.primeFactors,
              x / 2 < (p : ℝ) ∧ p ≡ b [MOD lp.B] ∧ p ≡ t_r [MOD r] ∧
              ¬ p ∣ (NumberField.discr (E T_r)).natAbs ∧
              frobClass (E T_r) p = C) :
    let T_r : ℝ := (2 : ℝ) ^ (θ * (r : ℝ) ^ K⁻¹)
    r.Prime ∧ R_min ≤ r ∧ 5 ≤ r ∧ r ∣ t_r ^ 2 + 1 ∧
      ∃ (C : ConjClasses (E T_r ≃ₐ[ℚ] E T_r)) (N_out : Finset ℕ),
        T_r ^ (((d₀ : ℝ) - 1) * γ_min / 2) ≤ (N_out.card : ℝ) ∧
        ∀ n ∈ N_out,
          IsFullWilliams n ∧
          T_r ^ (1 - ε) ≤ (n : ℝ) ∧ (n : ℝ) < T_r ∧
          n ≡ a [MOD m] ∧ n % 240 = 83 ∧ n ≡ t_r [MOD r] ∧
          ∀ p ∈ n.primeFactors,
            L_min < p ∧ p ≡ a [MOD m] ∧ p % 240 = 83 ∧ p ≡ t_r [MOD r] ∧
            ¬ p ∣ (NumberField.discr (E T_r)).natAbs ∧
            frobClass (E T_r) p = C := by
  intro T_r
  have hK_pos : 0 < K := by linarith only [hK]
  have hxpos : 0 < x := by linarith only [hx100]
  have hx_ge1 : 1 ≤ x := by linarith only [hx100]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge100]
  have hγ_pos0 : 0 < γ := lt_of_lt_of_le hγ_min_pos hγ_ge_min
  have hxγ_ge_min : x ^ γ_min ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx_ge1 hγ_ge_min
  have hxγ_ge100 : 100 ≤ x ^ γ := hxγmin_100.trans hxγ_ge_min
  set ε_eff : ℝ := min ε (1 / 2)
  have hε_pos : 0 < ε_eff := lt_min hε (by norm_num)
  have hε_le : ε_eff ≤ ε := min_le_left _ _
  have hε_half : ε_eff ≤ 1 / 2 := min_le_right _ _
  set c_K : ℝ := ((d₀ : ℝ) - 1) * γ_min / 2
  have hc_K_pos : 0 < c_K := by dsimp only [c_K]; nlinarith only [hd₀R, hγ_min_pos]
  have hr_ge_Rmin : R_min ≤ r := by
    have h2 : x ^ γ_min ≤ x ^ ((d₀ : ℝ) * γ) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hd₀R, hγ_ge_min, hγ_min_pos])
    exact (Nat.cast_le (α := ℝ)).mp (hxγmin_R.trans (h2.trans hr_lo.le))
  have hr_ge5 : 5 ≤ r := by
    have h1 : (5 : ℝ) ≤ x ^ ((d₀ : ℝ) * γ) :=
      (by linarith only [hxγ_ge100] : (5 : ℝ) ≤ x ^ γ).trans
        (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hd₀R, hγ_pos0]))
    exact (Nat.cast_le (α := ℝ)).mp (h1.trans hr_lo.le)
  have hT_r_pos : 0 < T_r := Real.rpow_pos_of_pos (by norm_num) _
  have hlogTr_eq : Real.log T_r = θ * (r : ℝ) ^ K⁻¹ * Real.log 2 := by
    dsimp only [T_r]; rw [Real.log_rpow (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have hrK_lo : x ^ (40 * γ) ≤ (r : ℝ) ^ K⁻¹ := by
    calc x ^ (40 * γ) ≤ x ^ ((d₀ : ℝ) / K * γ) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hd₀_div_K, hγ_pos0])
      _ = (x ^ ((d₀ : ℝ) * γ)) ^ K⁻¹ := by rw [← Real.rpow_mul hxpos.le]; congr 1; field_simp [hK_pos.ne']
      _ ≤ (r : ℝ) ^ K⁻¹ := Real.rpow_le_rpow (by positivity) hr_lo.le (by positivity)
  have hrK_hi : (r : ℝ) ^ K⁻¹ ≤ x ^ (2 * (d₀ : ℝ) * γ) := by
    calc (r : ℝ) ^ K⁻¹ ≤ (x ^ (2 * (d₀ : ℝ) * γ)) ^ K⁻¹ := Real.rpow_le_rpow (Nat.cast_nonneg _) hr_hi (by positivity)
      _ = x ^ (2 * (d₀ : ℝ) * γ * K⁻¹) := (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ x ^ (2 * (d₀ : ℝ) * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by
          have hK1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
          have hnn : 0 ≤ 2 * (d₀ : ℝ) * γ := by positivity
          nlinarith only [hK1, hnn])
  have hlogTr_hi : Real.log T_r ≤ x ^ (2 * (d₀ : ℝ) * γ) := by
    rw [hlogTr_eq]
    have h1 : θ * Real.log 2 ≤ 1 := by nlinarith only [hθ0, hθ1, hlog2_pos, hlog2_lt1]
    calc θ * (r : ℝ) ^ K⁻¹ * Real.log 2 = (θ * Real.log 2) * (r : ℝ) ^ K⁻¹ := by ring
      _ ≤ 1 * x ^ (2 * (d₀ : ℝ) * γ) :=
          mul_le_mul h1 hrK_hi (Real.rpow_nonneg (Nat.cast_nonneg r) _) zero_le_one
      _ = x ^ (2 * (d₀ : ℝ) * γ) := one_mul _
  have hlogx_le_xγ : Real.log x ≤ (1 / γ_min) * x ^ γ_min := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos γ_min)
    rw [Real.log_rpow hxpos] at h1
    have h2 := (le_div_iff₀' hγ_min_pos).mpr (by linarith only [h1] : γ_min * Real.log x ≤ x ^ γ_min)
    simpa only [one_div_mul_eq_div] using h2
  have hlogTr_lo_24 : 4 * x ^ (24 * γ) * Real.log x ≤ Real.log T_r := by
    have h2 : 4 * (1 / γ_min) ≤ θ * Real.log 2 * x ^ γ_min := by
      have hpos : 0 < θ * Real.log 2 * γ_min := mul_pos (mul_pos hθ0 hlog2_pos) hγ_min_pos
      have h3 := (div_le_iff₀ hpos).mp hxγmin_4
      have heq : x ^ γ_min * (θ * Real.log 2 * γ_min) = (θ * Real.log 2 * x ^ γ_min) * γ_min := by ring
      rw [heq] at h3
      have h4 := (div_le_iff₀ hγ_min_pos).mpr h3
      simpa only [mul_one_div] using h4
    have h4lx : 4 * Real.log x ≤ θ * Real.log 2 * x ^ (2 * γ) := by
      calc 4 * Real.log x ≤ 4 * ((1 / γ_min) * x ^ γ_min) := mul_le_mul_of_nonneg_left hlogx_le_xγ (by norm_num)
        _ = (4 * (1 / γ_min)) * x ^ γ_min := by ring
        _ ≤ (θ * Real.log 2 * x ^ γ_min) * x ^ γ_min := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = θ * Real.log 2 * x ^ (2 * γ_min) := by rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ θ * Real.log 2 * x ^ (2 * γ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_ge_min])) (by positivity)
    calc 4 * x ^ (24 * γ) * Real.log x = x ^ (24 * γ) * (4 * Real.log x) := by ring
      _ ≤ x ^ (24 * γ) * (θ * Real.log 2 * x ^ (2 * γ)) := mul_le_mul_of_nonneg_left h4lx (by positivity)
      _ = θ * (x ^ (24 * γ) * x ^ (2 * γ)) * Real.log 2 := by ring
      _ = θ * x ^ (26 * γ) * Real.log 2 := by rw [← Real.rpow_add hxpos, show 24 * γ + 2 * γ = 26 * γ by ring]
      _ ≤ θ * x ^ (40 * γ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_pos0])) hθ0.le) hlog2_pos.le
      _ ≤ θ * (r : ℝ) ^ K⁻¹ * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrK_lo hθ0.le) hlog2_pos.le
      _ = Real.log T_r := hlogTr_eq.symm
  have hlogTr_pos : 0 < Real.log T_r := lt_of_lt_of_le (by positivity) hlogTr_lo_24
  have hT_r_ge100 : 100 ≤ T_r := by
    have h1 : Real.log 100 ≤ Real.log T_r := by
      have hl100 : Real.log 100 ≤ Real.log x := Real.log_le_log (by norm_num) hx100
      have h4 : (4 : ℝ) ≤ 4 * x ^ (24 * γ) := by
        have : (1 : ℝ) ≤ x ^ (24 * γ) := Real.one_le_rpow hx_ge1 (by positivity)
        linarith only [this]
      nlinarith only [hl100, h4, hlogTr_lo_24, hlogx_pos]
    exact (Real.log_le_log_iff (by norm_num) hT_r_pos).mp h1
  have hT₁_le_Tr : T₁ ≤ T_r := by
    have h2 : Real.log (max 1 T₁) ≤ θ * Real.log 2 * x ^ γ_min := (div_le_iff₀' (mul_pos hθ0 hlog2_pos)).mp hxγmin_T1
    have h3 : x ^ γ_min ≤ x ^ (40 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_ge_min, hγ_min_pos])
    have h4 : Real.log (max 1 T₁) ≤ Real.log T_r := by
      rw [hlogTr_eq]
      calc Real.log (max 1 T₁) ≤ θ * Real.log 2 * x ^ γ_min := h2
        _ ≤ θ * Real.log 2 * x ^ (40 * γ) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ θ * Real.log 2 * (r : ℝ) ^ K⁻¹ := mul_le_mul_of_nonneg_left hrK_lo (by positivity)
        _ = θ * (r : ℝ) ^ K⁻¹ * Real.log 2 := by ring
    exact (le_max_right 1 T₁).trans ((Real.log_le_log_iff (by positivity) hT_r_pos).mp h4)
  have hE_Tr : Real.log (Module.finrank ℚ (E T_r) : ℝ) +
      Real.log ((((NumberField.discr (E T_r)).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
      (γ / 5000) * Real.log x := by
    have h1 := hT₁ T_r hT₁_le_Tr
    have h2 : Real.log (Real.log T_r) ≤ 2 * (d₀ : ℝ) * γ * Real.log x := by
      have := Real.log_le_log hlogTr_pos hlogTr_hi
      rwa [Real.log_rpow hxpos] at this
    have h3 : 1 / (10000 * (d₀ : ℝ)) * Real.log (Real.log T_r) ≤ (γ / 5000) * Real.log x := by
      calc 1 / (10000 * (d₀ : ℝ)) * Real.log (Real.log T_r)
          ≤ 1 / (10000 * (d₀ : ℝ)) * (2 * (d₀ : ℝ) * γ * Real.log x) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (γ / 5000) * Real.log x := by field_simp [(by linarith only [hd₀R] : (d₀ : ℝ) ≠ 0)]; ring
    exact h1.trans h3
  set h₀ : ℕ := ⌊(1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * (Real.log T_r / Real.log x)⌋₊
  have hlx_mhalf : (Real.log x) ^ (-(1 / 2 : ℝ)) ≤ ε_eff / 8 := by
    have h1 : 64 / ε_eff ^ 2 ≤ Real.log x := by
      have := div_pos (by norm_num : (0 : ℝ) < 16) hε_pos
      linarith only [hlogx_eps, this]
    rw [Real.rpow_neg hlogx_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hlogx_pos _) (by positivity)]
    have h2 : (8 / ε_eff) = (64 / ε_eff ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (64 / ε_eff ^ 2 : ℝ) = (8 / ε_eff) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [show (ε_eff / 8)⁻¹ = 8 / ε_eff by field_simp [hε_pos.ne'], h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ_lo : 4 * x ^ (24 * γ) ≤ Real.log T_r / Real.log x :=
    (le_div_iff₀ hlogx_pos).mpr hlogTr_lo_24
  have hQ_hi : Real.log T_r / Real.log x ≤ x ^ (2 * (d₀ : ℝ) * γ) :=
    (div_le_iff₀ hlogx_pos).mpr (hlogTr_hi.trans (by nlinarith only [hlogx_ge100, Real.rpow_pos_of_pos hxpos (2 * (d₀ : ℝ) * γ)]))
  have hh₀_hi_raw : (h₀ : ℝ) ≤ (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * (Real.log T_r / Real.log x) :=
    Nat.floor_le (mul_nonneg (by linarith only [hlx_mhalf, hε_half]) (by positivity))
  have hh₀_lo_raw : (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * (Real.log T_r / Real.log x) - 1 ≤ (h₀ : ℝ) :=
    sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  have hh₀_lo : x ^ (23 * γ) ≤ (h₀ : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (Real.log T_r / Real.log x) ≤ (h₀ : ℝ) := by
      have h2 : (16 : ℝ) ≤ Real.log T_r / Real.log x := by
        have : (100 : ℝ) ≤ x ^ (24 * γ) := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_pos0]))
        linarith only [hQ_lo, this]
      have h3 : (7 / 8 : ℝ) ≤ 1 - (Real.log x) ^ (-(1 / 2 : ℝ)) := by linarith only [hlx_mhalf, hε_half]
      nlinarith only [hh₀_lo_raw, h2, h3]
    have h2 : x ^ (23 * γ) ≤ x ^ (24 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_pos0])
    linarith only [h1, hQ_lo, h2]
  have hh₀_hi : (h₀ : ℝ) ≤ (1 / 6 : ℝ) * x ^ ((3 * (d₀ : ℝ) - 1) * γ) := by
    have h1 : (h₀ : ℝ) ≤ x ^ (2 * (d₀ : ℝ) * γ) := by
      have : 0 ≤ (Real.log x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlogx_pos.le _
      have : (h₀ : ℝ) ≤ Real.log T_r / Real.log x := by nlinarith only [hh₀_hi_raw, this, div_pos hlogTr_pos hlogx_pos]
      exact this.trans hQ_hi
    have h6 : (6 : ℝ) ≤ x ^ (((d₀ : ℝ) - 1) * γ) :=
      (by linarith only [hxγ_ge100] : (6 : ℝ) ≤ x ^ γ).trans
        (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hd₀R, hγ_pos0]))
    have h2 : 6 * x ^ (2 * (d₀ : ℝ) * γ) ≤ x ^ ((3 * (d₀ : ℝ) - 1) * γ) := by
      calc 6 * x ^ (2 * (d₀ : ℝ) * γ) ≤ x ^ (((d₀ : ℝ) - 1) * γ) * x ^ (2 * (d₀ : ℝ) * γ) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = x ^ ((3 * (d₀ : ℝ) - 1) * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith only [h1, h2]
  obtain ⟨C, N_out, hlog_cnt, hN_out⟩ := hassem_call hE_Tr h₀ hh₀_lo hh₀_hi
  have hcard_ge : T_r ^ c_K ≤ (N_out.card : ℝ) := by
    set lam : ℝ := (3 * (d₀ : ℝ) - 1) * γ
    set B₀ : ℕ := ⌊(⌊x ^ lam⌋₊ : ℝ) / 3⌋₊
    set I_max : ℕ := ⌊132 * x ^ (γ / 100)⌋₊
    have hB0_lo : (1 / 4 : ℝ) * x ^ lam ≤ (B₀ : ℝ) := by
      have h1 : (⌊x ^ lam⌋₊ : ℝ) / 3 - 1 ≤ (B₀ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
      have h2 : x ^ lam - 1 ≤ (⌊x ^ lam⌋₊ : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
      have hlam100 : (100 : ℝ) ≤ x ^ lam :=
        hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by dsimp only [lam]; nlinarith only [hd₀R, hγ_pos0]))
      linarith only [h1, h2, hlam100]
    have hB0_hi : (B₀ : ℝ) + 1 ≤ x := by
      have h1 : (B₀ : ℝ) ≤ x ^ lam / 3 :=
        (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
      have hlam_lt1 : lam ≤ 1 := by
        unfold b0 at h4d0γ; dsimp only [lam]; nlinarith only [h4d0γ, hγ_pos0]
      have h2 : x ^ lam ≤ x := by
        calc x ^ lam ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 hlam_lt1
          _ = x := Real.rpow_one x
      linarith only [h1, h2, hx100]
    have hB0_div_h0 : x ^ ((3 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ) ≤ (B₀ : ℝ) / (h₀ : ℝ) := by
      have hh₀_le_2d : (h₀ : ℝ) ≤ x ^ (2 * (d₀ : ℝ) * γ) := by
        have : 0 ≤ (Real.log x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlogx_pos.le _
        exact (show (h₀ : ℝ) ≤ Real.log T_r / Real.log x by nlinarith only [hh₀_hi_raw, this, div_pos hlogTr_pos hlogx_pos]).trans hQ_hi
      have hh₀_pos : (0 : ℝ) < (h₀ : ℝ) := lt_of_lt_of_le (by positivity) hh₀_lo
      rw [le_div_iff₀ hh₀_pos]
      have h4 : (4 : ℝ) ≤ x ^ ((1 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ) :=
        (by linarith only [hxγ_ge100] : (4 : ℝ) ≤ x ^ γ).trans
          (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by nlinarith only [hd₀R, hγ_pos0]))
      calc x ^ ((3 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ) * (h₀ : ℝ)
          ≤ x ^ ((3 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ) * x ^ (2 * (d₀ : ℝ) * γ) := mul_le_mul_of_nonneg_left hh₀_le_2d (by positivity)
        _ = (1 / 4 : ℝ) * (4 * x ^ (((3 / 4 : ℝ) * ((d₀ : ℝ) - 1) + 2 * (d₀ : ℝ)) * γ)) := by
            rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (1 / 4 : ℝ) * (x ^ ((1 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ) *
              x ^ (((3 / 4 : ℝ) * ((d₀ : ℝ) - 1) + 2 * (d₀ : ℝ)) * γ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by norm_num)
        _ = (1 / 4 : ℝ) * x ^ lam := by rw [← Real.rpow_add hxpos]; congr 2; dsimp only [lam]; ring
        _ ≤ (B₀ : ℝ) := hB0_lo
    have hlog_ratio : (3 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ * Real.log x ≤ Real.log ((B₀ : ℝ) / (h₀ : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hB0_div_h0
      rwa [Real.log_rpow hxpos] at h1
    have hmain : (9 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ * Real.log T_r ≤ (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) := by
      have hh₀_34 : (3 / 4 : ℝ) * (Real.log T_r / Real.log x) ≤ (h₀ : ℝ) := by
        have h2 : (16 : ℝ) ≤ Real.log T_r / Real.log x := by
          have : (100 : ℝ) ≤ x ^ (24 * γ) := hxγ_ge100.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_pos0]))
          linarith only [hQ_lo, this]
        have h3 : (7 / 8 : ℝ) ≤ 1 - (Real.log x) ^ (-(1 / 2 : ℝ)) := by linarith only [hlx_mhalf, hε_half]
        nlinarith only [hh₀_lo_raw, h2, h3]
      have hd1 : 0 < (d₀ : ℝ) - 1 := by linarith only [hd₀R]
      calc (9 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ * Real.log T_r
          = ((3 / 4 : ℝ) * (Real.log T_r / Real.log x)) * ((3 / 4 : ℝ) * ((d₀ : ℝ) - 1) * γ * Real.log x) := by
            field_simp [hlogx_pos.ne']; ring
        _ ≤ (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) :=
            mul_le_mul hh₀_34 hlog_ratio (by positivity) (by positivity)
    have herr : ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1) ≤
        (1 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * Real.log T_r := by
      have hm_le : ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) ≤ (C_rep + 133) * x ^ (21 * γ) := by
        push_cast
        have hI : (I_max : ℝ) ≤ 132 * x ^ (γ / 100) := Nat.floor_le (by positivity)
        have hR : (⌊C_rep * x ^ (21 * γ)⌋₊ : ℝ) ≤ C_rep * x ^ (21 * γ) := Nat.floor_le (by positivity)
        have hpow : x ^ (γ / 100) ≤ x ^ (21 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_pos0])
        nlinarith only [hI, hR, hpow, Real.rpow_pos_of_pos hxpos (21 * γ)]
      have hC_le : 4 * (C_rep + 133) ≤ ((d₀ : ℝ) - 1) * γ_min * x ^ (3 * γ) := by
        have hpos : 0 < ((d₀ : ℝ) - 1) * γ_min := by nlinarith only [hd₀R, hγ_min_pos]
        have h2 := (div_le_iff₀' hpos).mp hxγmin_Crep
        have h3 : x ^ γ_min ≤ x ^ (3 * γ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_ge_min, hγ_min_pos])
        nlinarith only [h2, h3, hpos]
      have hlogB : Real.log ((B₀ : ℝ) + 1) ≤ Real.log x := Real.log_le_log (by positivity) hB0_hi
      have hmul_pow : x ^ (3 * γ) * x ^ (21 * γ) = x ^ (24 * γ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      calc ((I_max + ⌊C_rep * x ^ (21 * γ)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1)
          ≤ ((C_rep + 133) * x ^ (21 * γ)) * Real.log x :=
            mul_le_mul hm_le hlogB (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B₀])) (by positivity)
        _ = (1 / 16 : ℝ) * (4 * (C_rep + 133)) * (4 * x ^ (21 * γ) * Real.log x) := by ring
        _ ≤ (1 / 16 : ℝ) * (((d₀ : ℝ) - 1) * γ_min * x ^ (3 * γ)) * (4 * x ^ (21 * γ) * Real.log x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num)) (by positivity)
        _ = (1 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * (4 * (x ^ (3 * γ) * x ^ (21 * γ)) * Real.log x) := by ring
        _ = (1 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * (4 * x ^ (24 * γ) * Real.log x) := by rw [hmul_pow]
        _ ≤ (1 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * Real.log T_r :=
            mul_le_mul_of_nonneg_left hlogTr_lo_24 (by nlinarith only [hd₀R, hγ_min_pos])
    have hlog_N : c_K * Real.log T_r ≤ Real.log (N_out.card : ℝ) := by
      have hmono : (9 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * Real.log T_r ≤
          (9 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ * Real.log T_r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_ge_min (by linarith only [hd₀R])) hlogTr_pos.le
      have hcomb : c_K * Real.log T_r =
          (9 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * Real.log T_r -
          (1 / 16 : ℝ) * ((d₀ : ℝ) - 1) * γ_min * Real.log T_r := by dsimp only [c_K]; ring
      linarith only [hlog_cnt, hmain, hmono, herr, hcomb]
    have hN_pos : 0 < (N_out.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : N_out.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      rw [h0, Nat.cast_zero, Real.log_zero] at hlog_N
      nlinarith only [hlog_N, hc_K_pos, hlogTr_pos]
    calc T_r ^ c_K = Real.exp (c_K * Real.log T_r) := by rw [Real.rpow_def_of_pos hT_r_pos]; ring_nf
      _ ≤ Real.exp (Real.log (N_out.card : ℝ)) := Real.exp_le_exp.mpr hlog_N
      _ = (N_out.card : ℝ) := Real.exp_log hN_pos
  refine ⟨hr_pr, hr_ge_Rmin, hr_ge5, hr_sq, C, N_out, hcard_ge, fun n hn => ?_⟩
  obtain ⟨hfull, hlog_lo, hlog_hi, hn_B, hn_r, hpf⟩ := hN_out n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hfull.1.pos
  have hn_lt_Tr : (n : ℝ) < T_r := by
    have hCp_small : (C_p0 + 3) * x ^ (2 * γ) * Real.log x <
        (Real.log x) ^ (-(1 / 2 : ℝ)) * Real.log T_r := by
      have h1 : C_p0 + 4 ≤ γ_min * x ^ γ_min :=
        (div_le_iff₀' hγ_min_pos).mp (by simpa only [mul_one_div] using hxγmin_Cp0)
      have hlog_le : (Real.log x) ^ (1 / 2 : ℝ) ≤ x ^ γ_min := by
        have h4 : 1 / γ_min ≤ x ^ γ_min := by
          have h2eq : 2 / γ_min = 2 * (1 / γ_min) := by ring
          have hpos := div_pos (by norm_num : (0 : ℝ) < 1) hγ_min_pos
          linarith only [hxγmin_inv, h2eq, hpos]
        have h5 : Real.log x ≤ x ^ (2 * γ_min) := by
          calc Real.log x ≤ (1 / γ_min) * x ^ γ_min := hlogx_le_xγ
            _ ≤ x ^ γ_min * x ^ γ_min := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = x ^ (2 * γ_min) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        calc (Real.log x) ^ (1 / 2 : ℝ) ≤ (x ^ (2 * γ_min)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hlogx_pos.le h5 (by norm_num)
          _ = x ^ γ_min := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
      have hprod : (C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ) < x ^ (22 * γ) := by
        have h1' : C_p0 + 3 < x ^ γ_min := by
          have hlt1 : γ_min < 1 := hγ_ge_min.trans_lt (by linarith only [hγ_tiny])
          have : γ_min * x ^ γ_min ≤ x ^ γ_min := by nlinarith only [hlt1, Real.rpow_pos_of_pos hxpos γ_min]
          linarith only [h1, this]
        have hmul : (C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ) < x ^ (2 * γ_min) := by
          calc (C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ)
              < x ^ γ_min * (Real.log x) ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hlogx_pos _)
            _ ≤ x ^ γ_min * x ^ γ_min := mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = x ^ (2 * γ_min) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        exact hmul.trans_le (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_ge_min, hγ_min_pos]))
      rw [Real.rpow_neg hlogx_pos.le, inv_mul_eq_div, lt_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      calc (C_p0 + 3) * x ^ (2 * γ) * Real.log x * (Real.log x) ^ (1 / 2 : ℝ)
          = ((C_p0 + 3) * (Real.log x) ^ (1 / 2 : ℝ)) * (x ^ (2 * γ) * Real.log x) := by ring
        _ < x ^ (22 * γ) * (x ^ (2 * γ) * Real.log x) := mul_lt_mul_of_pos_right hprod (by positivity)
        _ = x ^ (24 * γ) * Real.log x := by rw [← mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ Real.log T_r := by nlinarith only [hlogTr_lo_24, Real.rpow_pos_of_pos hxpos (24 * γ), hlogx_pos]
    have hlog_lt : Real.log (n : ℝ) < Real.log T_r := by
      have h1 : (h₀ : ℝ) * Real.log x ≤ (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * Real.log T_r := by
        calc (h₀ : ℝ) * Real.log x
            ≤ ((1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * (Real.log T_r / Real.log x)) * Real.log x :=
              mul_le_mul_of_nonneg_right hh₀_hi_raw hlogx_pos.le
          _ = (1 - (Real.log x) ^ (-(1 / 2 : ℝ))) * Real.log T_r := by
              rw [mul_assoc, div_mul_cancel₀ _ hlogx_pos.ne']
      linarith only [hlog_hi, h1, hCp_small]
    exact (Real.log_lt_log_iff hn_pos hT_r_pos).mp hlog_lt
  have hn_ge_Tr : T_r ^ (1 - ε) ≤ (n : ℝ) := by
    have hI_small : ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) + 1 ≤ (ε_eff / 4) * (Real.log T_r / Real.log x) := by
      have hI_le : ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) ≤ 132 * x ^ (γ / 100) := Nat.floor_le (by positivity)
      have h2 : 133 ≤ (ε_eff / 4) * x ^ γ_min := by
        have := (div_le_iff₀ hε_pos).mp hxγmin_eps; linarith only [this]
      have h3 : (1 : ℝ) ≤ x ^ (γ / 100) := Real.one_le_rpow hx_ge1 (by positivity)
      calc ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) + 1 ≤ 133 * x ^ (γ / 100) := by linarith only [hI_le, h3]
        _ ≤ ((ε_eff / 4) * x ^ γ_min) * x ^ (γ / 100) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε_eff / 4) * x ^ (γ_min + γ / 100) := by rw [mul_assoc, ← Real.rpow_add hxpos]
        _ ≤ (ε_eff / 4) * x ^ (24 * γ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hγ_ge_min, hγ_min_pos])) (by positivity)
        _ ≤ (ε_eff / 4) * (Real.log T_r / Real.log x) :=
            mul_le_mul_of_nonneg_left (by linarith only [hQ_lo, Real.rpow_pos_of_pos hxpos (24 * γ)]) (by positivity)
    have hlog2_small : Real.log 2 ≤ (ε_eff / 4) * Real.log x := by
      have h1 : 16 / ε_eff ≤ Real.log x := by
        have := div_pos (by norm_num : (0 : ℝ) < 64) (pow_pos hε_pos 2)
        linarith only [hlogx_eps, this]
      have h2 : 4 ≤ (ε_eff / 4) * Real.log x := by
        have := (div_le_iff₀ hε_pos).mp h1; linarith only [this]
      linarith only [h2, Real.log_two_lt_d9]
    have hlog_ge : (1 - ε_eff) * Real.log T_r ≤ Real.log (n : ℝ) := by
      have h1 : (1 - 3 * ε_eff / 4) * (Real.log T_r / Real.log x) ≤
          (h₀ : ℝ) - ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlx_mhalf (div_nonneg hlogTr_pos.le hlogx_pos.le)
        linarith only [hh₀_lo_raw, hI_small, this]
      have h2 : (1 - ε_eff / 4) * Real.log x ≤ Real.log (x / 2) := by
        rw [Real.log_div hxpos.ne' (by norm_num)]; linarith only [hlog2_small]
      have hmul : (1 - ε_eff) * Real.log T_r ≤
          ((1 - 3 * ε_eff / 4) * (Real.log T_r / Real.log x)) * ((1 - ε_eff / 4) * Real.log x) := by
        have heq : ((1 - 3 * ε_eff / 4) * (Real.log T_r / Real.log x)) * ((1 - ε_eff / 4) * Real.log x) =
            (1 - 3 * ε_eff / 4) * (1 - ε_eff / 4) * Real.log T_r := by
          field_simp [hlogx_pos.ne']
        rw [heq]
        have hcoef : 1 - ε_eff ≤ (1 - 3 * ε_eff / 4) * (1 - ε_eff / 4) := by nlinarith only [hε_pos]
        nlinarith only [hcoef, hlogTr_pos]
      have h1_nn : 0 ≤ (h₀ : ℝ) - ((⌊132 * x ^ (γ / 100)⌋₊ : ℕ) : ℝ) :=
        le_trans (by nlinarith only [hε_half, div_pos hlogTr_pos hlogx_pos]) h1
      exact hmul.trans ((mul_le_mul h1 h2 (by nlinarith only [hε_half, hlogx_pos]) h1_nn).trans hlog_lo)
    have hT_eff : T_r ^ (1 - ε_eff) ≤ (n : ℝ) := by
      calc T_r ^ (1 - ε_eff) = Real.exp ((1 - ε_eff) * Real.log T_r) := by rw [Real.rpow_def_of_pos hT_r_pos]; ring_nf
        _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_ge
        _ = (n : ℝ) := Real.exp_log hn_pos
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_r_ge100]) (by linarith only [hε_le])).trans hT_eff
  have hn_m : n ≡ a [MOD m] := (hn_B.of_dvd hmB).trans hb_m
  have hn_240 : n % 240 = 83 := by
    have h1 : n ≡ 83 [MOD 240] := (hn_B.of_dvd h240B).trans hb_240
    simpa [Nat.ModEq] using h1
  refine ⟨hfull, hn_ge_Tr, hn_lt_Tr, hn_m, hn_240, hn_r, fun p hp => ?_⟩
  obtain ⟨hp_gt, hp_B, hp_r, hp_unram, hp_frob⟩ := hpf p hp
  have hL_lt_p : L_min < p := (Nat.cast_lt (α := ℝ)).mp (by linarith only [h2L_le, hp_gt])
  have hp_240 : p % 240 = 83 := by
    have h1 : p ≡ 83 [MOD 240] := (hp_B.of_dvd h240B).trans hb_240
    simpa [Nat.ModEq] using h1
  exact ⟨hL_lt_p, (hp_B.of_dvd hmB).trans hb_m, hp_240, hp_r, hp_unram, hp_frob⟩

/-- **Theorem 9.1(ii) (`thm_frob_ii`)**:
For every fixed `K ≥ 1`, there exists `c_K > 0` (independent of `θ`, `m`, `a`, `E`, `ε`)
such that for every reduced progression `a mod m` compatible with `83 mod 240`, every
`θ ∈ (0, 1]`, every family of finite Galois number fields `E_T / ℚ` with
`log [E_T:ℚ] + log rad(disc E_T) = o(log log T)`, every `ε > 0`, and every cutoffs
`R_min, L_min`, there exist a prime `r ≥ max 5 R_min` and `t_r` with `r ∣ t_r² + 1` such
that with `T_r = 2^(θ r^(1/K))`, there exist a conjugacy class `C ∈ ConjClasses Gal(E_{T_r}/ℚ)`
and at least `T_r^(c_K)` full Williams numbers `n ∈ [T_r^(1 - ε), T_r)` satisfying
`n ≡ a [MOD m]`, `n % 240 = 83`, `n ≡ t_r [MOD r]`, and every prime `p ∣ n` satisfies
`L_min < p`, `p ≡ a [MOD m]`, `p % 240 = 83`, `p ≡ t_r [MOD r]`, `p ∤ disc E_{T_r}`,
and `frobClass (E T_r) p = C`. -/
theorem thm_frob_ii
    (hA : AnalyticInputs) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c_K : ℝ, 0 < c_K ∧
      ∀ {m a : ℕ}, 0 < m → Nat.Coprime a m → a ≡ 83 [MOD Nat.gcd m 240] →
      ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∀ (E : ℝ → Type) [∀ T, Field (E T)] [∀ T, NumberField (E T)] [∀ T, IsGalois ℚ (E T)],
        (∀ δ : ℝ, 0 < δ → ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
          Real.log (Module.finrank ℚ (E T) : ℝ) +
            Real.log ((((NumberField.discr (E T)).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
            δ * Real.log (Real.log T)) →
      ∀ {ε : ℝ}, 0 < ε → ∀ (R_min L_min : ℕ),
        ∃ (r t_r : ℕ),
          r.Prime ∧ R_min ≤ r ∧ 5 ≤ r ∧ r ∣ t_r ^ 2 + 1 ∧
          let T_r : ℝ := (2 : ℝ) ^ (θ * (r : ℝ) ^ K⁻¹)
          ∃ (C : ConjClasses (E T_r ≃ₐ[ℚ] E T_r)) (N_out : Finset ℕ),
            T_r ^ c_K ≤ (N_out.card : ℝ) ∧
            ∀ n ∈ N_out,
              IsFullWilliams n ∧
              T_r ^ (1 - ε) ≤ (n : ℝ) ∧ (n : ℝ) < T_r ∧
              n ≡ a [MOD m] ∧ n % 240 = 83 ∧ n ≡ t_r [MOD r] ∧
              ∀ p ∈ n.primeFactors,
                L_min < p ∧ p ≡ a [MOD m] ∧ p % 240 = 83 ∧ p ≡ t_r [MOD r] ∧
                ¬ p ∣ (NumberField.discr (E T_r)).natAbs ∧
                frobClass (E T_r) p = C := by
  have hK_pos : 0 < K := by linarith only [hK]
  set d₀ : ℕ := ⌊40 * K⌋₊ + 1
  have hd₀ : 40 < d₀ := by
    have h40 : 40 ≤ ⌊40 * K⌋₊ := Nat.le_floor (by push_cast; linarith only [hK])
    dsimp only [d₀]; omega
  have hd₀R : (40 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀
  have hd₀_div_K : 40 < (d₀ : ℝ) / K := by
    rw [lt_div_iff₀ hK_pos]
    dsimp only [d₀]; push_cast; exact Nat.lt_floor_add_one (40 * K)
  obtain ⟨α, hα0, _hα1, N, γ_scale, hN_pos, hscale_ok, c_w, hc_w, x_win, hx_win, hwin⟩ :=
    localPrescription_window_ii hA.smoothMass hA.hughes hA.pntMertens
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2) hd₀
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  have hγ_pos : ∀ i : Fin N, 0 < γ_scale i := fun i => by linarith only [hα0, (hscale_ok i).1]
  have hγ_tiny : ∀ i : Fin N, γ_scale i < 1 / 400000 := fun i => by
    have hb := (hscale_ok i).2
    unfold b0 at hb
    have h160 : 160 * γ_scale i < 1 / 10000 := by nlinarith only [hb, hd₀R, hγ_pos i]
    -- Wait: 4 * 41 = 164; we only need γ_scale i < 1 / 400000 — check!
    -- Wait: 4 * d₀ * γ_scale i < 1/10000 gives γ_scale i < 1/(40000 * d₀) ≤ 1/1640000 < 1/400000!
    nlinarith only [h160]
  -- Assemble per-scale Section 9.3 data and take uniform inf/sup over Fin N
  have hassem_i : ∀ i : Fin N,
      ∃ C_rep C_p0 x_as : ℝ, 0 < C_rep ∧ 0 < C_p0 ∧ 100 ≤ x_as ∧
        ∀ x : ℝ, x_as ≤ x →
          ∀ (lp : LocalPrescription 1 3) (b a : ℕ),
            lp.d = 1 → lp.B = lp.H → b ∈ lp.Ω → lp.g * a + 1 = b →
            (lp.B : ℝ) ≤ (Real.log x) ^ (2 : ℝ) →
            ∀ (wp : WindowPrimes x lp.g (lp.B / lp.g) a α (γ_scale i) (4 * (d₀ : ℝ)) true d₀),
              c_w ≤ wp.c_prop → (∀ p ∈ wp.S, p ≡ b [MOD lp.B]) →
            ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
              Real.log (Module.finrank ℚ E : ℝ) +
                Real.log ((((NumberField.discr E).natAbs.primeFactors).prod id : ℕ) : ℝ) ≤
                (γ_scale i / 5000) * Real.log x →
            ∀ (h₀ : ℕ), x ^ (23 * γ_scale i) ≤ (h₀ : ℝ) →
              (h₀ : ℝ) ≤ (1 / 6 : ℝ) * x ^ ((3 * (d₀ : ℝ) - 1) * γ_scale i) →
              let B₀ : ℕ := ⌊(⌊x ^ ((3 * (d₀ : ℝ) - 1) * γ_scale i)⌋₊ : ℝ) / 3⌋₊
              let I_max : ℕ := ⌊132 * x ^ (γ_scale i / 100)⌋₊
              ∃ (C : ConjClasses (E ≃ₐ[ℚ] E)) (N_out : Finset ℕ),
                (h₀ : ℝ) * Real.log ((B₀ : ℝ) / (h₀ : ℝ)) -
                  ((I_max + ⌊C_rep * x ^ (21 * γ_scale i)⌋₊ : ℕ) : ℝ) * Real.log ((B₀ : ℝ) + 1) ≤
                  Real.log (N_out.card : ℝ) ∧
                ∀ n ∈ N_out,
                  IsFullWilliams n ∧
                  ((h₀ : ℝ) - (I_max : ℝ)) * Real.log (x / 2) ≤ Real.log (n : ℝ) ∧
                  Real.log (n : ℝ) ≤ (h₀ : ℝ) * Real.log x + (C_p0 + 3) * x ^ (2 * γ_scale i) * Real.log x ∧
                  n ≡ b [MOD lp.B] ∧
                  n ≡ wp.t_r [MOD wp.r] ∧
                  ∀ p ∈ n.primeFactors,
                    x / 2 < (p : ℝ) ∧ p ≡ b [MOD lp.B] ∧ p ≡ wp.t_r [MOD wp.r] ∧
                    ¬ p ∣ (NumberField.discr E).natAbs ∧
                    frobClass E p = C := fun i => by
    obtain ⟨C_rep, C_p0, x_as, h1, h2, h3, h4⟩ :=
      frob_assemble_from_window hA (α := α) (γ := γ_scale i) (H₀ := 4 * (d₀ : ℝ)) (R₁ := 2) (c_w := c_w)
        (isCaseII := true) (d₀ := d₀) hα0 (hγ_pos i) (hγ_tiny i) (hscale_ok i).1
        (by linarith only [hd₀R]) (hscale_ok i).2 (fun h => absurd h (by decide))
        (fun _ => ⟨hd₀, rfl⟩) le_rfl hc_w
    refine ⟨C_rep, C_p0, x_as, h1, h2, h3, fun x hx lp b a hd1 hBH hb ha hB wp hcw hwp E _ _ _ hE h₀ hlo hhi => ?_⟩
    obtain ⟨C, N_out, hcnt, hmem⟩ := h4 x hx lp b a hd1 hBH hb ha hB wp hcw hwp E hE h₀ hlo
      (by simpa only [↓reduceIte] using hhi)
    simp only [↓reduceIte, forall_const] at hcnt hmem
    exact ⟨C, N_out, hcnt, hmem⟩
  let C_rep_fn : Fin N → ℝ := fun i => (hassem_i i).choose
  let C_p0_fn : Fin N → ℝ := fun i => (hassem_i i).choose_spec.choose
  let x_as_fn : Fin N → ℝ := fun i => (hassem_i i).choose_spec.choose_spec.choose
  set γ_min : ℝ := Finset.univ.inf' hN_ne γ_scale
  have hγ_min_pos : 0 < γ_min := (Finset.lt_inf'_iff hN_ne).mpr fun i _ => hγ_pos i
  have hγ_min_le : ∀ i : Fin N, γ_min ≤ γ_scale i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  set C_rep_max : ℝ := Finset.univ.sup' hN_ne C_rep_fn
  set C_p0_max : ℝ := Finset.univ.sup' hN_ne C_p0_fn
  set x_as_max : ℝ := Finset.univ.sup' hN_ne x_as_fn
  have hCrep_pos : 0 < C_rep_max := lt_of_lt_of_le (hassem_i ⟨0, hN_pos⟩).choose_spec.choose_spec.choose_spec.1
    (Finset.le_sup' C_rep_fn (Finset.mem_univ _))
  have hCp0_pos : 0 < C_p0_max := lt_of_lt_of_le (hassem_i ⟨0, hN_pos⟩).choose_spec.choose_spec.choose_spec.2.1
    (Finset.le_sup' C_p0_fn (Finset.mem_univ _))
  have hx_as_ge100 : 100 ≤ x_as_max :=
    (hassem_i ⟨0, hN_pos⟩).choose_spec.choose_spec.choose_spec.2.2.1.trans (Finset.le_sup' x_as_fn (Finset.mem_univ _))
  -- Export c_K = ((d₀ - 1) * γ_min) / 2 (strictly positive, depends ONLY on K!)
  set c_K : ℝ := ((d₀ : ℝ) - 1) * γ_min / 2
  have hc_K_pos : 0 < c_K := by dsimp only [c_K]; nlinarith only [hd₀R, hγ_min_pos]
  refine ⟨c_K, hc_K_pos, fun {m a} hm hcop hcompat {θ} hθ0 hθ1 E _ _ _ hE_o {ε} hε R_min L_min => ?_⟩
  -- Combine a mod m and 83 mod 240 into a' mod m'
  obtain ⟨a', hm'_pos, hm_m', h240_m', ha'_cop, ha'_m, ha'_240⟩ :=
    crt_lcm_coprime hm (by decide : 0 < 240) hcop (by decide : Nat.Coprime 83 240) hcompat
  set m' : ℕ := Nat.lcm m 240
  obtain ⟨lp, hd1, hBH, hm'B, hb_mod, _, hB_le, hratio_le⟩ :=
    common_local_lift_bounds hm'_pos ha'_cop (Or.inl rfl) le_rfl (fun h => absurd h (by decide))
  have hmB : m ∣ lp.B := hm_m'.trans hm'B
  have h240B : 240 ∣ lp.B := h240_m'.trans hm'B
  -- Get T₁ from E's o(log log T) hypothesis at δ_E = 1 / (10000 * d₀)
  obtain ⟨T₁, hT₁⟩ := hE_o (1 / (10000 * (d₀ : ℝ))) (by positivity)
  set ε_eff : ℝ := min ε (1 / 2)
  have hε_pos : 0 < ε_eff := lt_min hε (by norm_num)
  have hε_le : ε_eff ≤ ε := min_le_left _ _
  have hε_half : ε_eff ≤ 1 / 2 := min_le_right _ _
  -- Choose ONE sufficiently large opaque x satisfying all bounds uniformly for every i : Fin N!
  set M_B : ℝ := max ((lp.B : ℝ) ^ (1 / 2 : ℝ)) (((lp.B : ℝ) / (lp.Ω.card : ℝ)) ^ (3 : ℝ))
  set M_log : ℝ := max (max M_B (64 / ε_eff ^ 2 + 16 / ε_eff)) 100
  set M_pow : ℝ := max
    (max (max (R_min : ℝ) 100) (max (Real.log (max 1 T₁) / (θ * Real.log 2) + 100) (4 / (θ * Real.log 2 * γ_min) + 100)))
    (max (max ((C_p0_max + 4) * (1 / γ_min) + 100) (4 * (C_rep_max + 133) / (((d₀ : ℝ) - 1) * γ_min) + 100))
      (max (133 * 4 / ε_eff + 100) (2 / γ_min + 100)))
  obtain ⟨x, hx_eq⟩ : ∃ x : ℝ, x = max (max x_win x_as_max)
      (max (max (2 * (L_min : ℝ) + 100) (Real.exp M_log)) (M_pow ^ (1 / γ_min))) := ⟨_, rfl⟩
  have hx_win_le : x_win ≤ x := hx_eq ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hx_as_le : x_as_max ≤ x := hx_eq ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hx100 : 100 ≤ x := hx_win.trans hx_win_le
  have hlogx_ge_Mlog : M_log ≤ Real.log x := by
    have h1 : Real.exp M_log ≤ x := hx_eq ▸ ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogx_ge100 : 100 ≤ Real.log x := (le_max_right _ _).trans hlogx_ge_Mlog
  have hMpow_pos : 0 < M_pow := by
    have : (100 : ℝ) ≤ max (R_min : ℝ) 100 := le_max_right _ _
    exact lt_of_lt_of_le (by norm_num) ((this.trans (le_max_left _ _)).trans (le_max_left _ _))
  have hxγmin_ge_Mpow : M_pow ≤ x ^ γ_min := by
    have h1 : M_pow ^ (1 / γ_min) ≤ x := hx_eq ▸ (le_max_right _ _).trans (le_max_right _ _)
    calc M_pow = (M_pow ^ (1 / γ_min)) ^ γ_min := by
          rw [← Real.rpow_mul hMpow_pos.le, one_div_mul_cancel hγ_min_pos.ne', Real.rpow_one]
      _ ≤ x ^ γ_min := Real.rpow_le_rpow (Real.rpow_nonneg hMpow_pos.le _) h1 hγ_min_pos.le
  have hxγmin_ge100 : 100 ≤ x ^ γ_min :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hxγmin_ge_Mpow
  -- Check B ≤ (log x)^2 and B / |Ω| ≤ (log x)^(1/3)
  have hB_x : (lp.B : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := by
    have h1 : (lp.B : ℝ) ^ (1 / 2 : ℝ) ≤ Real.log x :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hlogx_ge_Mlog
    calc (lp.B : ℝ) = ((lp.B : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 (by norm_num)
  have hratio_x : (lp.B : ℝ) / (lp.Ω.card : ℝ) ≤ (Real.log x) ^ (1 / 3 : ℝ) := by
    have h1 : ((lp.B : ℝ) / (lp.Ω.card : ℝ)) ^ (3 : ℝ) ≤ Real.log x :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hlogx_ge_Mlog
    have hnn : 0 ≤ (lp.B : ℝ) / (lp.Ω.card : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (lp.B : ℝ) / (lp.Ω.card : ℝ) = (((lp.B : ℝ) / (lp.Ω.card : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul hnn]; norm_num
      _ ≤ (Real.log x) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 (by norm_num)
  -- Call Case (ii) window -> b, a_w, i₀, wp, then delegate to `thm_frob_ii_finish`!
  obtain ⟨b, hb, a_w, ha_w, i₀, wp, hcw_wp, hwp_B⟩ := hwin x hx_win_le lp hB_x hratio_x
  have hrs : wp.r.Prime ∧ x ^ ((d₀ : ℝ) * γ_scale i₀) < (wp.r : ℝ) ∧
      (wp.r : ℝ) ≤ x ^ (2 * (d₀ : ℝ) * γ_scale i₀) ∧ wp.t_r < wp.r ∧ wp.r ∣ wp.t_r ^ 2 + 1 := wp.hr_spec
  have hx_asi : x_as_fn i₀ ≤ x := (Finset.le_sup' x_as_fn (Finset.mem_univ i₀)).trans hx_as_le
  have hCrep_i : C_rep_fn i₀ ≤ C_rep_max := Finset.le_sup' C_rep_fn (Finset.mem_univ i₀)
  have hCp0_i : C_p0_fn i₀ ≤ C_p0_max := Finset.le_sup' C_p0_fn (Finset.mem_univ i₀)
  have hCrep_i_pos : 0 < C_rep_fn i₀ := (hassem_i i₀).choose_spec.choose_spec.choose_spec.1
  have hCp0_i_pos : 0 < C_p0_fn i₀ := (hassem_i i₀).choose_spec.choose_spec.choose_spec.2.1
  have h2L_le : 2 * (L_min : ℝ) + 100 ≤ x :=
    hx_eq ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hlogx_eps : 64 / ε_eff ^ 2 + 16 / ε_eff ≤ Real.log x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlogx_ge_Mlog
  have hxγmin_R : (R_min : ℝ) ≤ x ^ γ_min :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hxγmin_ge_Mpow
  have hxγmin_T1 : Real.log (max 1 T₁) / (θ * Real.log 2) ≤ x ^ γ_min :=
    ((by linarith : Real.log (max 1 T₁) / (θ * Real.log 2) ≤ Real.log (max 1 T₁) / (θ * Real.log 2) + 100).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hxγmin_ge_Mpow
  have hxγmin_4 : 4 / (θ * Real.log 2 * γ_min) ≤ x ^ γ_min :=
    ((by linarith : 4 / (θ * Real.log 2 * γ_min) ≤ 4 / (θ * Real.log 2 * γ_min) + 100).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hxγmin_ge_Mpow
  have hxγmin_Cp0 : (C_p0_fn i₀ + 4) * (1 / γ_min) ≤ x ^ γ_min :=
    (mul_le_mul_of_nonneg_right (by linarith only [hCp0_i]) (by positivity)).trans
      (((by linarith : (C_p0_max + 4) * (1 / γ_min) ≤ (C_p0_max + 4) * (1 / γ_min) + 100).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hxγmin_ge_Mpow)
  have hxγmin_Crep : 4 * (C_rep_fn i₀ + 133) / (((d₀ : ℝ) - 1) * γ_min) ≤ x ^ γ_min :=
    (div_le_div_of_nonneg_right (by linarith only [hCrep_i]) (by nlinarith only [hd₀R, hγ_min_pos])).trans
      (((by linarith : 4 * (C_rep_max + 133) / (((d₀ : ℝ) - 1) * γ_min) ≤
          4 * (C_rep_max + 133) / (((d₀ : ℝ) - 1) * γ_min) + 100).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hxγmin_ge_Mpow)
  have hxγmin_eps : 133 * 4 / ε_eff ≤ x ^ γ_min :=
    ((by linarith : 133 * 4 / ε_eff ≤ 133 * 4 / ε_eff + 100).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxγmin_ge_Mpow
  have hxγmin_inv : 2 / γ_min ≤ x ^ γ_min :=
    ((by linarith : 2 / γ_min ≤ 2 / γ_min + 100).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxγmin_ge_Mpow
  have hb_m : b ≡ a [MOD m] := ((hb_mod b hb).of_dvd hm_m').trans ha'_m
  have hb_240 : b ≡ 83 [MOD 240] := ((hb_mod b hb).of_dvd h240_m').trans ha'_240
  exact ⟨wp.r, wp.t_r, thm_frob_ii_finish hK hθ0 hθ1 hε hd₀R hd₀_div_K hγ_min_pos (hγ_min_le i₀)
    (hγ_tiny i₀) (hscale_ok i₀).2 hCrep_i_pos hCp0_i_pos hx100 hlogx_ge100 h2L_le hlogx_eps
    hxγmin_ge100 hxγmin_R hxγmin_T1 hxγmin_4 hxγmin_Cp0 hxγmin_Crep hxγmin_eps hxγmin_inv
    hrs.1 hrs.2.1 hrs.2.2.1 hrs.2.2.2.2 hmB h240B hb_m hb_240 E hT₁
    (fun hE h₀ hlo hhi =>
      (hassem_i i₀).choose_spec.choose_spec.choose_spec.2.2.2 x hx_asi lp b a_w hd1 hBH hb ha_w hB_x
        wp hcw_wp hwp_B _ hE h₀ hlo hhi)⟩

end

end Williams.FrobeniusClass