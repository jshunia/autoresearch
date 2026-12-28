/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
Portions of `smooth_ap_equidistribution` (character orthogonality reduction from
nonprincipal smooth character sums to eq. (3.5)) are adapted from V. Mele's
Apache-2.0 Prove2Me formalization (`ShuniaWilliams.smooth_progression_equidistribution`,
December 2026).
-/
import WilliamsAnalyticInputs

/-!
# Section 3 (Parts 2–4): Smooth progressions, single-shift lower bound, and Selberg sieve

This module proves the main results of Section 3 of *Infinitely many Williams numbers*
from the explicit external hypotheses in `WilliamsAnalyticInputs`:

* **Lemma 3.2(ii) (`smooth_ap_equidistribution`, eq. (3.5))**: equidistribution of
  `W_α(u)` in reduced progressions `u ≡ a (mod m)` for `m ≤ x^(1/10)`, derived from the
  nonprincipal smooth character-sum bound by Dirichlet character orthogonality.
* **Discrete Abel summation (`weighted_hughes_transfer`)**: transfers Hughes's sharp-cutoff
  comparison (3.7) to any smooth compactly supported window `W` on `(1/2, 1)`.
* **Lemma 3.3 (`union_of_lifts_hughes_transfer`, `single_shift_lower_bound`, eq. (3.8))**:
  detects `u mod D ∈ A` by bounded multiplicative functions with `ℓ¹`-norm `≤ 6^ω(D)`,
  applies Hughes's comparison, evaluates the pre-sieved right-hand side via Bonferroni
  truncation + eq. (3.5) + the `3/4` Euler product bound, and averages over `a ∈ A`.
* **Eq. (3.13) (`divisor_cost_expansion`, `divisor_cost_sum_bound`)**: exact squarefree
  expansion of `C_D(u) = ∏_{ℓ ∣ u, ℓ ∤ D} (1 - 1/(ℓ - 1))⁻¹` and uniform bound
  `∑_{(u, D) = 1} W_α(u) C_D(u) ≤ (2 + ε) (h_α x / g) (φ(D) / D)`.
* **Lemma 3.4 (`selberg_P2_model_transfer`, `selberg_sieve_upper_bound`, eq. (3.9))**:
  combines the two-sided conditioned Selberg sieve (3.11), the logarithmic upper bound
  (3.10), eq. (3.5), and eq. (3.13) to bound `∑ W_α(u) (log p) F(B(p))` by
  `(4000 * E[F(Z)] + ε) V`.
-/

namespace Williams.Smooth

open Finset BigOperators AstraShunia Williams.Progressions Williams.Analytic
open Classical

noncomputable section

/-! ### Part 1: Lemma 3.2(ii) — Smooth integers in reduced progressions (eq. (3.5)) -/

/-- **Lemma 3.2(ii) (eq. (3.5))**: for any `0 < α < 1`, smooth window `win`, and `R₁ > 0`,
given the nonprincipal smooth character-sum bound of `HasSmoothMass`, the sum of `W_α(u)`
over `u ≡ a (mod m)` equals `(1 / φ(m)) ∑_{(u, m) = 1} W_α(u) + O(x^(2/3) m)` uniformly
for `g ≤ (log x)^R₁`, `2 ≤ m ≤ x^(1/10)`, and `Coprime a m`. -/
theorem smooth_ap_equidistribution
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (win : SmoothWindow) (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hSmooth : HasSmoothMass) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ g m a : ℕ, 0 < g → 2 ≤ m →
        ((g : ℝ) ≤ (Real.log x) ^ R₁) → ((m : ℝ) ≤ x ^ (1 / 10 : ℝ)) →
        Nat.Coprime a m →
          |(∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
              if u ≡ a [MOD m] then smoothWeight win α x g u else 0) -
            (1 / (m.totient : ℝ)) *
              (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
                if Nat.Coprime u m then smoothWeight win α x g u else 0)| ≤
            C * x ^ (2 / 3 : ℝ) * (m : ℝ) := by
  obtain ⟨_, _, _, C, hCpos, x₀, hx₀, hchar⟩ := hSmooth α hα0 hα1 win R₁ hR₁
  refine ⟨C, hCpos, x₀, hx₀, ?_⟩
  intro x hx g m a hg hm2 hg_bd hm_bd hcop
  haveI : NeZero m := ⟨by omega⟩
  set N : Finset ℕ := Finset.range (⌊x / g⌋₊ + 1)
  set U : ℕ → ℝ := fun u => smoothWeight win α x g u
  set Sa : ℝ := ∑ u ∈ N, if u ≡ a [MOD m] then U u else 0
  set Su : ℝ := ∑ u ∈ N, if Nat.Coprime u m then U u else 0
  set T : DirichletCharacter ℂ m → ℂ := fun χ => ∑ u ∈ N, (U u : ℂ) * χ (u : ZMod m)
  have hφ_pos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hφ_neR : (m.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
  have hφ_neC : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
  have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
  have hunitInv : IsUnit ((a : ZMod m)⁻¹) :=
    isUnit_iff_exists.mpr ⟨(a : ZMod m), ZMod.inv_mul_of_unit _ hunit, ZMod.mul_inv_of_unit _ hunit⟩
  -- Character orthogonality swap
  have hswap : (Sa : ℂ) * (m.totient : ℂ) =
      ∑ χ : DirichletCharacter ℂ m, χ ((a : ZMod m)⁻¹) * T χ := by
    have h1 : (Sa : ℂ) * (m.totient : ℂ) =
        ∑ u ∈ N, (U u : ℂ) * (if (a : ZMod m) = (u : ZMod m) then (m.totient : ℂ) else 0) := by
      dsimp only [Sa]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : u ≡ a [MOD m] ↔ (a : ZMod m) = (u : ZMod m) := by
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm]
      by_cases h : u ≡ a [MOD m]
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]; simp
    rw [h1]
    calc ∑ u ∈ N, (U u : ℂ) * (if (a : ZMod m) = (u : ZMod m) then (m.totient : ℂ) else 0)
        = ∑ u ∈ N, (U u : ℂ) *
            (∑ χ : DirichletCharacter ℂ m, χ ((a : ZMod m)⁻¹) * χ (u : ZMod m)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := m) hunit (u : ZMod m)]
      _ = ∑ χ : DirichletCharacter ℂ m, χ ((a : ZMod m)⁻¹) * T χ := by
            dsimp only [T]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun u _ => by ring
  have hTriv : T 1 = (Su : ℂ) := by
    dsimp only [T, Su]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hc : Nat.Coprime u m
    · rw [if_pos hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime u m).mpr hc), mul_one]
    · rw [if_neg hc, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime u m).mp hc), mul_zero,
        Complex.ofReal_zero]
  have hdiff : ((Sa - (1 / (m.totient : ℝ)) * Su : ℝ) : ℂ) =
      (m.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((a : ZMod m)⁻¹) * T χ := by
    have hsplit : ∑ χ : DirichletCharacter ℂ m, χ ((a : ZMod m)⁻¹) * T χ =
        (Su : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
          χ ((a : ZMod m)⁻¹) * T χ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ m)),
        MulChar.one_apply hunitInv, one_mul, hTriv]
    rw [hsplit] at hswap
    have hmul : ((Sa - (1 / (m.totient : ℝ)) * Su : ℝ) : ℂ) * (m.totient : ℂ) =
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((a : ZMod m)⁻¹) * T χ := by
      push_cast
      have hsub : (Sa : ℂ) * (m.totient : ℂ) - (Su : ℂ) =
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((a : ZMod m)⁻¹) * T χ :=
        sub_eq_of_eq_add' hswap
      rw [← hsub]
      field_simp [hφ_neC]
    calc ((Sa - (1 / (m.totient : ℝ)) * Su : ℝ) : ℂ)
        = (m.totient : ℂ)⁻¹ * (((Sa - (1 / (m.totient : ℝ)) * Su : ℝ) : ℂ) * (m.totient : ℂ)) := by
          field_simp [hφ_neC]
      _ = _ := by rw [hmul]
  -- Take norms and apply triangle inequality + nonprincipal bound
  have habs : |Sa - (1 / (m.totient : ℝ)) * Su| =
      ‖((Sa - (1 / (m.totient : ℝ)) * Su : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
  rw [habs, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  have hcard_erase : (Finset.univ.erase (1 : DirichletCharacter ℂ m)).card ≤ m.totient := by
    calc (Finset.univ.erase (1 : DirichletCharacter ℂ m)).card
        ≤ (Finset.univ : Finset (DirichletCharacter ℂ m)).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = Fintype.card (DirichletCharacter ℂ m) := Finset.card_univ
      _ = m.totient := by
          simpa [Nat.card_eq_fintype_card] using
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  have hsum_bd : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((a : ZMod m)⁻¹) * T χ‖ ≤
      (m.totient : ℝ) * (C * x ^ (2 / 3 : ℝ) * (m : ℝ)) := by
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((a : ZMod m)⁻¹) * T χ‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), ‖χ ((a : ZMod m)⁻¹) * T χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), (C * x ^ (2 / 3 : ℝ) * (m : ℝ)) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rw [norm_mul, dirichlet_norm_of_isUnit χ hunitInv, one_mul]
          exact hchar x hx g m hg hm2 hg_bd hm_bd χ (Finset.mem_erase.mp hχ).1
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ m)).card : ℝ) *
            (C * x ^ (2 / 3 : ℝ) * (m : ℝ)) := by simp
      _ ≤ (m.totient : ℝ) * (C * x ^ (2 / 3 : ℝ) * (m : ℝ)) := by
          have hnn : 0 ≤ C * x ^ (2 / 3 : ℝ) * (m : ℝ) := by
            have hxpos : 0 < x := by linarith
            positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_erase) hnn
  calc (m.totient : ℝ)⁻¹ *
        ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((a : ZMod m)⁻¹) * T χ‖
      ≤ (m.totient : ℝ)⁻¹ * ((m.totient : ℝ) * (C * x ^ (2 / 3 : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = C * x ^ (2 / 3 : ℝ) * (m : ℝ) := by field_simp [hφ_neR]

/-! ### Part 2: Discrete Abel summation and Lemma 3.3 (single-shift lower bound) -/

/-- Exact discrete Abel summation on `Icc a b` (`a ≤ b`): for any real weight `w` vanishing
outside `[a, b]` (specifically `w (b + 1) = 0`), writing `S k = ∑ n ∈ Icc a k, c n`,
`∑ n ∈ Icc a b, w n * c n = ∑ k ∈ Icc a b, (w k - w (k + 1)) * S k`. -/
theorem abel_summation_Icc {a b : ℕ} (_ : a ≤ b) (w : ℕ → ℝ) (hw : w (b + 1) = 0)
    (c : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc a b, (w n : ℂ) * c n) =
      ∑ k ∈ Finset.Icc a b, ((w k - w (k + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc a k, c n) := by
  have hinner : ∀ n ∈ Finset.Icc a b,
      (w n : ℂ) = ∑ k ∈ Finset.Icc n b, ((w k - w (k + 1) : ℝ) : ℂ) := by
    intro n hn
    have hnb := (Finset.mem_Icc.mp hn).2
    have htel : ∀ d : ℕ,
        ∑ k ∈ Finset.Icc n (n + d), ((w k - w (k + 1) : ℝ) : ℂ) =
          (w n : ℂ) - (w (n + d + 1) : ℂ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show n + (d + 1) = (n + d) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : n ≤ n + d + 1), ih]
        push_cast; ring
    obtain ⟨d, hd⟩ : ∃ d, b = n + d := ⟨b - n, by omega⟩
    rw [hd, htel d, ← hd, hw, Complex.ofReal_zero, sub_zero]
  calc ∑ n ∈ Finset.Icc a b, (w n : ℂ) * c n
      = ∑ n ∈ Finset.Icc a b, (∑ k ∈ Finset.Icc n b, ((w k - w (k + 1) : ℝ) : ℂ)) * c n :=
        Finset.sum_congr rfl fun n hn => by rw [hinner n hn]
    _ = ∑ n ∈ Finset.Icc a b, ∑ k ∈ Finset.Icc a b,
          if n ≤ k then ((w k - w (k + 1) : ℝ) : ℂ) * c n else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : (Finset.Icc a b).filter (fun k => n ≤ k) = Finset.Icc n b := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
          have ha := (Finset.mem_Icc.mp hn).1; omega
        rw [hfilt]
    _ = ∑ k ∈ Finset.Icc a b, ∑ n ∈ Finset.Icc a b,
          if n ≤ k then ((w k - w (k + 1) : ℝ) : ℂ) * c n else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc a b, ((w k - w (k + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc a k, c n) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hfilt : (Finset.Icc a b).filter (fun n => n ≤ k) = Finset.Icc a k := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
          have hb := (Finset.mem_Icc.mp hk).2; omega
        rw [hfilt]

/-- A smooth compactly supported window `win` is globally Lipschitz on `ℝ`. -/
theorem smoothWindow_lipschitz (win : SmoothWindow) :
    ∃ L : ℝ, 0 < L ∧ ∀ s t : ℝ, |win.W s - win.W t| ≤ L * |s - t| := by
  have hcont : Continuous (deriv win.W) :=
    win.smooth.continuous_deriv (by simp)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hcont.continuousOn)
  refine ⟨max M 1, by positivity, fun s t => ?_⟩
  have hderiv_bd : ∀ u : ℝ, ‖deriv win.W u‖ ≤ max M 1 := by
    intro u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact (hM u hu).trans (le_max_left M 1)
    · have hnot : u ∉ tsupport win.W := fun hm => hu (by
        have := win.supp hm; exact ⟨by linarith [this.1], this.2.le⟩)
      have hzero : deriv win.W u = 0 := by
        have hmem : (tsupport win.W)ᶜ ∈ nhds u :=
          (isClosed_tsupport win.W).isOpen_compl.mem_nhds hnot
        have heq : win.W =ᶠ[nhds u] fun _ => (0 : ℝ) := by
          filter_upwards [hmem] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [heq.deriv_eq, deriv_const]
      rw [hzero, norm_zero]; positivity
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ win.W u := fun u =>
    (win.smooth.differentiable (by simp)) u
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := win.W) (C := max M 1)
    (fun u _ => hdiff u) (fun u _ => hderiv_bd u) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using hlip

/-- Support vanishing for `SmoothWindow`: if `t ≤ 1/2` or `1 ≤ t`, then `win.W t = 0`. -/
theorem smoothWindow_eq_zero_of_not_Ioo (win : SmoothWindow) {t : ℝ}
    (ht : ¬ (1 / 2 < t ∧ t < 1)) : win.W t = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => ht (win.supp h))

/-- **Smooth-windowed Hughes transfer**: transfers `HasHughesComparison` (eq. (3.7)) from
sharp cutoffs `p ≤ y` to the smooth weight `W((n - 1) / x)` for ANY bounded multiplicative
function `f : ℕ → ℂ`, with error `O_{W, η}(x (log x)^(-1/2 + η))`. -/
theorem weighted_hughes_transfer (win : SmoothWindow) (hHughes : HasHughesComparison) :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
          ∀ x w : ℝ, x₀ ≤ x →
            (Real.log (x + 1)) ^ B₀ ≤ w → w ≤ Real.exp (Real.sqrt (Real.log (x / 2))) →
            ∀ f : ℕ → ℂ, IsBoundedMult f →
              ‖(∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
                  (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) *
                    (if n.Prime then (Real.log n : ℂ) else 0) * f (n - 1)) -
                (∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
                  (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (lambdaW w n : ℂ) * f (n - 1))‖ ≤
                C * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) := by
  obtain ⟨B₀, hB₀, hH⟩ := hHughes
  obtain ⟨L, hLpos, hLip⟩ := smoothWindow_lipschitz win
  refine ⟨B₀, hB₀, fun η hη0 hη1 => ?_⟩
  obtain ⟨CH, hCHpos, xH, hxH, hHbd⟩ := hH η hη0 hη1
  refine ⟨2 * L * CH, by positivity, max xH 10, le_max_right _ _, ?_⟩
  intro x w hx hw_lo hw_hi f hf
  have hxH' : xH ≤ x := (le_max_left _ _).trans hx
  have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  -- Define c n = (if n.Prime then log n else 0) * f (n - 1) - lambdaW w n * f (n - 1)
  let c : ℕ → ℂ := fun n =>
    ((if n.Prime then (Real.log n : ℂ) else 0) - (lambdaW w n : ℂ)) * f (n - 1)
  let b := ⌊x⌋₊ + 1
  have hab : 2 ≤ b := by
    have : 10 ≤ ⌊x⌋₊ := Nat.le_floor hx10
    omega
  have hwb : win.W ((((b + 1) - 1 : ℕ) : ℝ) / x) = 0 := by
    apply smoothWindow_eq_zero_of_not_Ioo win
    rintro ⟨_, hlt1⟩
    have h1 : x < ((b : ℕ) : ℝ) := by
      dsimp only [b]; push_cast; exact Nat.lt_floor_add_one x
    have hge1 : 1 ≤ ((b : ℕ) : ℝ) / x := (one_le_div hxpos).mpr h1.le
    have hsimp : (((b + 1) - 1 : ℕ) : ℝ) = (b : ℝ) := by simp
    rw [hsimp] at hlt1
    linarith
  have hrewrite :
      (∑ n ∈ Finset.Icc 2 b,
          (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) *
            (if n.Prime then (Real.log n : ℂ) else 0) * f (n - 1)) -
        (∑ n ∈ Finset.Icc 2 b,
          (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (lambdaW w n : ℂ) * f (n - 1)) =
      ∑ n ∈ Finset.Icc 2 b, (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * c n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [c]; ring
  rw [hrewrite, abel_summation_Icc hab (fun n => win.W (((n - 1 : ℕ) : ℝ) / x)) hwb c]
  have hterm : ∀ k ∈ Finset.Icc 2 b,
      ‖((win.W (((k - 1 : ℕ) : ℝ) / x) - win.W ((((k + 1) - 1 : ℕ) : ℝ) / x) : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc 2 k, c n)‖ ≤
      (L / x) * (CH * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)) := by
    intro k hk
    have hk2 := (Finset.mem_Icc.mp hk).1
    have hkb := (Finset.mem_Icc.mp hk).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsmall : (k : ℝ) < x / 2
    · have hw1 : win.W (((k - 1 : ℕ) : ℝ) / x) = 0 := by
        apply smoothWindow_eq_zero_of_not_Ioo win
        rintro ⟨hgt, _⟩
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have : ((k - 1 : ℕ) : ℝ) / x ≤ (k : ℝ) / x := div_le_div_of_nonneg_right hkm1 hxpos.le
        have : (k : ℝ) / x < 1 / 2 := (div_lt_iff₀ hxpos).mpr (by linarith)
        linarith
      have hw2 : win.W ((((k + 1) - 1 : ℕ) : ℝ) / x) = 0 := by
        apply smoothWindow_eq_zero_of_not_Ioo win
        rintro ⟨hgt, _⟩
        have hsimp : (((k + 1) - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        rw [hsimp] at hgt
        have : (k : ℝ) / x < 1 / 2 := (div_lt_iff₀ hxpos).mpr (by linarith)
        linarith
      rw [hw1, hw2, sub_self, abs_zero, zero_mul]
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    · push Not at hsmall
      have hk_le : (k : ℝ) ≤ x + 1 := by
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
        have hk' : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hkb
        linarith
      have hWdiff : |win.W (((k - 1 : ℕ) : ℝ) / x) - win.W ((((k + 1) - 1 : ℕ) : ℝ) / x)| ≤ L / x := by
        have h1 := hLip (((k - 1 : ℕ) : ℝ) / x) ((((k + 1) - 1 : ℕ) : ℝ) / x)
        have hsub : |((k - 1 : ℕ) : ℝ) / x - (((k + 1) - 1 : ℕ) : ℝ) / x| = 1 / x := by
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ k)
          have hkp : (((k + 1) - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
          rw [hk1, hkp, ← sub_div, show ((k : ℝ) - 1) - (k : ℝ) = -1 by ring,
            abs_div, abs_neg, abs_one, abs_of_pos hxpos]
        rw [hsub] at h1
        simpa [div_eq_mul_inv] using h1
      have hlog_pos_half : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
      have hlog_le_k : Real.log (x / 2) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by linarith) hsmall
      have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) hk_le
      have hw_lo_k : (Real.log (k : ℝ)) ^ B₀ ≤ w :=
        (Real.rpow_le_rpow (by linarith) hlog_k_le hB₀.le).trans hw_lo
      have hw_hi_k : w ≤ Real.exp (Real.sqrt (Real.log (k : ℝ))) :=
        hw_hi.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlog_le_k))
      have hsum_eq : ∑ n ∈ Finset.Icc 2 k, c n =
          (∑ p ∈ (Finset.range (⌊(k : ℝ)⌋₊ + 1)).filter Nat.Prime,
            (Real.log p : ℂ) * f (p - 1)) -
          (∑ n ∈ Finset.Icc 2 ⌊(k : ℝ)⌋₊, (lambdaW w n : ℂ) * f (n - 1)) := by
        rw [Nat.floor_natCast]
        dsimp only [c]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 2 k).filter Nat.Prime = (Finset.range (k + 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨⟨h.2.two_le, by omega⟩, h.2⟩⟩
        rw [hfilt]
      have hS_bd : ‖∑ n ∈ Finset.Icc 2 k, c n‖ ≤ CH * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) := by
        rw [hsum_eq]
        exact hHbd x (k : ℝ) w hxH' hsmall hk_le hw_lo_k hw_hi_k f hf
      exact mul_le_mul hWdiff hS_bd (norm_nonneg _) (by positivity)
  have hcard_le : ((Finset.Icc 2 b).card : ℝ) ≤ 2 * x := by
    have h1 : (Finset.Icc 2 b).card = ⌊x⌋₊ := by
      dsimp only [b]; rw [Nat.card_Icc]; omega
    rw [h1]
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  calc ‖∑ k ∈ Finset.Icc 2 b,
          ((win.W (((k - 1 : ℕ) : ℝ) / x) - win.W ((((k + 1) - 1 : ℕ) : ℝ) / x) : ℝ) : ℂ) *
            (∑ n ∈ Finset.Icc 2 k, c n)‖
      ≤ ∑ k ∈ Finset.Icc 2 b,
          ‖((win.W (((k - 1 : ℕ) : ℝ) / x) - win.W ((((k + 1) - 1 : ℕ) : ℝ) / x) : ℝ) : ℂ) *
            (∑ n ∈ Finset.Icc 2 k, c n)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 2 b, (L / x) * (CH * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 b).card : ℝ) * ((L / x) * (CH * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η))) := by
        simp
    _ ≤ (2 * x) * ((L / x) * (CH * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (2 * L * CH) * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) := by
        field_simp [hxpos.ne']

/-- The smoothness indicator `1_{P^+(n) ≤ y}` is bounded multiplicative. -/
theorem isSmooth_isBoundedMult (y : ℝ) :
    IsBoundedMult (fun n : ℕ => if isSmooth y n then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [isSmooth]
  · intro a b _
    by_cases ha : a = 0
    · subst ha; simp [isSmooth]
    by_cases hb : b = 0
    · subst hb; simp [isSmooth]
    have hab : 0 < a * b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
    have hiff : isSmooth y (a * b) ↔ isSmooth y a ∧ isSmooth y b := by
      simp only [isSmooth, hab, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, true_and, hpf,
        Finset.mem_union]
      exact ⟨fun h => ⟨fun ℓ hℓ => h ℓ (Or.inl hℓ), fun ℓ hℓ => h ℓ (Or.inr hℓ)⟩,
        fun ⟨h1, h2⟩ ℓ hℓ => hℓ.elim (h1 ℓ) (h2 ℓ)⟩
    by_cases h1 : isSmooth y a <;> by_cases h2 : isSmooth y b <;> simp [hiff, h1, h2]
  · intro n; dsimp only; split_ifs <;> simp

/-- Pointwise product of two bounded multiplicative functions is bounded multiplicative. -/
theorem isBoundedMult_mul {f₁ f₂ : ℕ → ℂ} (h1 : IsBoundedMult f₁) (h2 : IsBoundedMult f₂) :
    IsBoundedMult (fun n => f₁ n * f₂ n) := by
  refine ⟨by simp [h1.1, h2.1], fun a b hcop => by dsimp only; rw [h1.2.1 a b hcop, h2.2.1 a b hcop]; ring,
    fun n => ?_⟩
  rw [norm_mul]
  calc ‖f₁ n‖ * ‖f₂ n‖ ≤ 1 * 1 := mul_le_mul (h1.2.2 n) (h2.2.2 n) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Lemma 3.3 (eq. (3.9) union-of-lifts Hughes transfer)**:
for any `g, D` (`0 < g`, `1 < D`, `g.primeFactors ⊆ D.primeFactors`) and Cartesian-product
allowed residue set `A` modulo `D` (at each `ℓ ∣ D`, a class mod `dLoc ℓ` minus `≤ 2`
residues mod `ℓ^(v_ℓ(D))`), if every prime `ℓ ∣ g` is at most `x^α`, then transferring the
prime sum to the pre-sieved `Λ_w` sum over the union of lifts costs at most
`C * 6^ω(D) * x * (log x)^(-1/2 + η)`! -/
theorem union_of_lifts_hughes_transfer (win : SmoothWindow) (hHughes : HasHughesComparison) :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 10 ≤ x₀ ∧
          ∀ (x w α : ℝ), x₀ ≤ x →
            (Real.log (x + 1)) ^ B₀ ≤ w → w ≤ Real.exp (Real.sqrt (Real.log (x / 2))) →
            ∀ (g D : ℕ) (dLoc rLoc : ℕ → ℕ) (exclLoc : ℕ → Finset ℕ),
              0 < g → 1 < D → g.primeFactors ⊆ D.primeFactors →
              (∀ ℓ ∈ g.primeFactors, (ℓ : ℝ) ≤ x ^ α) →
              (∀ ℓ ∈ D.primeFactors,
                let q := ℓ ^ (D.factorization ℓ)
                dLoc ℓ ∣ q ∧ 0 < dLoc ℓ ∧ Nat.Coprime (rLoc ℓ) (dLoc ℓ) ∧ (exclLoc ℓ).card ≤ 2 ∧
                ∀ e ∈ exclLoc ℓ, e < q ∧ Nat.Coprime e q ∧ e ≡ rLoc ℓ [MOD dLoc ℓ]) →
              let inA (u : ℕ) : Prop :=
                ∀ ℓ ∈ D.primeFactors,
                  let q := ℓ ^ (D.factorization ℓ)
                  Nat.Coprime u q ∧ u ≡ rLoc ℓ [MOD dLoc ℓ] ∧ u % q ∉ exclLoc ℓ
              let inLift (v : ℕ) : Prop :=
                v ≠ 0 ∧ (∀ ℓ ∈ D.primeFactors, v.factorization ℓ = g.factorization ℓ) ∧ inA (v / g)
              |(∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
                  if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) ∧ n.Prime
                  then win.W (((n - 1 : ℕ) : ℝ) / x) * Real.log n else 0) -
                (∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
                  if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1)
                  then win.W (((n - 1 : ℕ) : ℝ) / x) * lambdaW w n else 0)| ≤
                C * (6 : ℝ) ^ D.primeFactors.card * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) := by
  obtain ⟨B₀, hB₀, hW⟩ := weighted_hughes_transfer win hHughes
  refine ⟨B₀, hB₀, fun η hη0 hη1 => ?_⟩
  obtain ⟨C, hCpos, x₀, hx₀, hWbd⟩ := hW η hη0 hη1
  refine ⟨C, hCpos, x₀, hx₀, ?_⟩
  intro x w α hx hw_lo hw_hi g D dLoc rLoc exclLoc hg hD hgD _ hlocal inA inLift
  obtain ⟨ι, hfin, c, f, hf_mult, hc_norm, heval⟩ :=
    global_allowed_mult_expansion hg hD hgD dLoc rLoc exclLoc hlocal
  let sm : ℕ → ℂ := fun n => if isSmooth (x ^ α) n then 1 else 0
  have hsm_mult : IsBoundedMult sm := isSmooth_isBoundedMult (x ^ α)
  let b := ⌊x⌋₊ + 1
  -- Rewrite real difference as norm of complex linear combination of bounded-mult differences
  have hcast :
      (((∑ n ∈ Finset.Icc 2 b,
          if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) ∧ n.Prime
          then win.W (((n - 1 : ℕ) : ℝ) / x) * Real.log n else 0) -
        (∑ n ∈ Finset.Icc 2 b,
          if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1)
          then win.W (((n - 1 : ℕ) : ℝ) / x) * lambdaW w n else 0) : ℝ) : ℂ) =
      ∑ i : ι, c i *
        ((∑ n ∈ Finset.Icc 2 b,
            (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) *
              (if n.Prime then (Real.log n : ℂ) else 0) * (f i (n - 1) * sm (n - 1))) -
          (∑ n ∈ Finset.Icc 2 b,
            (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (lambdaW w n : ℂ) * (f i (n - 1) * sm (n - 1)))) := by
    have hpt : ∀ n : ℕ,
        (if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then (1 : ℂ) else 0) =
          ∑ i : ι, c i * (f i (n - 1) * sm (n - 1)) := by
      intro n
      have h1 : (if inLift (n - 1) then (1 : ℂ) else 0) = ∑ i : ι, c i * f i (n - 1) := by
        rw [← heval (n - 1)]
        by_cases h : inLift (n - 1) <;> simp [inLift, inA, h]
      calc (if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then (1 : ℂ) else 0)
          = (if inLift (n - 1) then (1 : ℂ) else 0) * sm (n - 1) := by
              by_cases hA : inLift (n - 1) <;> by_cases hB : isSmooth (x ^ α) (n - 1) <;>
                simp [sm, hA, hB]
        _ = (∑ i : ι, c i * f i (n - 1)) * sm (n - 1) := by rw [h1]
        _ = ∑ i : ι, c i * (f i (n - 1) * sm (n - 1)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      have h2 := hpt n
      have hlhs : ((if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) ∧ n.Prime then
            win.W (((n - 1 : ℕ) : ℝ) / x) * Real.log n else 0 : ℝ) : ℂ) =
          (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (if n.Prime then (Real.log n : ℂ) else 0) *
            (if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then (1 : ℂ) else 0) := by
        by_cases hA : inLift (n - 1) <;> by_cases hB : isSmooth (x ^ α) (n - 1) <;>
          by_cases hP : n.Prime <;> simp [hA, hB, hP]
      rw [hlhs, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun n _ => ?_
      have h2 := hpt n
      have hlhs : ((if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then
            win.W (((n - 1 : ℕ) : ℝ) / x) * lambdaW w n else 0 : ℝ) : ℂ) =
          (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (lambdaW w n : ℂ) *
            (if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then (1 : ℂ) else 0) := by
        by_cases hA : inLift (n - 1) <;> by_cases hB : isSmooth (x ^ α) (n - 1) <;> simp [hA, hB]
      rw [hlhs, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  have hxpos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  calc ‖∑ i : ι, c i *
          ((∑ n ∈ Finset.Icc 2 b,
              (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) *
                (if n.Prime then (Real.log n : ℂ) else 0) * (f i (n - 1) * sm (n - 1))) -
            (∑ n ∈ Finset.Icc 2 b,
              (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (lambdaW w n : ℂ) * (f i (n - 1) * sm (n - 1))))‖
      ≤ ∑ i : ι, ‖c i‖ *
          ‖(∑ n ∈ Finset.Icc 2 b,
              (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) *
                (if n.Prime then (Real.log n : ℂ) else 0) * (f i (n - 1) * sm (n - 1))) -
            (∑ n ∈ Finset.Icc 2 b,
              (win.W (((n - 1 : ℕ) : ℝ) / x) : ℂ) * (lambdaW w n : ℂ) * (f i (n - 1) * sm (n - 1)))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
    _ ≤ ∑ i : ι, ‖c i‖ * (C * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact hWbd x w hx hw_lo hw_hi (fun n => f i n * sm n) (isBoundedMult_mul (hf_mult i) hsm_mult)
    _ = (∑ i : ι, ‖c i‖) * (C * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (6 : ℝ) ^ D.primeFactors.card * (C * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)) :=
        mul_le_mul_of_nonneg_right hc_norm (by positivity)
    _ = C * (6 : ℝ) ^ D.primeFactors.card * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) := by ring

/-- Averaging step of Lemma 3.3: if a nonempty finite set `A` satisfies
`∑ a ∈ A, F a ≥ |A| * L`, then some `a ∈ A` satisfies `F a ≥ L`. -/
theorem exists_ge_of_sum_ge {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (F : α → ℝ) (L : ℝ) (hsum : (A.card : ℝ) * L ≤ ∑ a ∈ A, F a) :
    ∃ a ∈ A, L ≤ F a := by
  by_contra h
  push Not at h
  have hlt : ∑ a ∈ A, F a < ∑ _a ∈ A, L := Finset.sum_lt_sum_of_nonempty hA h
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

/-! ### Part 3: Divisor cost expansion and eq. (3.13) -/

/-- Divisor cost weight `C_D(u) = ∏_{ℓ ∈ u.primeFactors, ℓ ∤ D} (1 - 1 / (ℓ - 1))⁻¹` (Section 3.4). -/
def divisorCost (D u : ℕ) : ℝ :=
  ∏ ℓ ∈ u.primeFactors.filter (fun ℓ => ¬ ℓ ∣ D), (1 - (1 : ℝ) / ((ℓ : ℝ) - 1))⁻¹

/-- Squarefree multiplicative divisor coefficient `c(e) = ∏_{ℓ ∈ e.primeFactors} 1 / (ℓ - 2)`. -/
def costCoeff (e : ℕ) : ℝ :=
  ∏ ℓ ∈ e.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 2)

/-- Exact squarefree expansion of `C_D(u)`: for any `u > 0` and `D` with `6 ∣ D` (so every
prime `ℓ ∤ D` satisfies `ℓ ≥ 5`),
`C_D(u) = ∑_{e ∈ u.divisors, Squarefree e ∧ Coprime e D} c(e)`. -/
theorem divisor_cost_expansion {D u : ℕ} (h6D : 6 ∣ D) (hu : 0 < u) :
    divisorCost D u =
      ∑ e ∈ (u.divisors).filter (fun e => Squarefree e ∧ Nat.Coprime e D), costCoeff e := by
  set S := u.primeFactors.filter (fun ℓ => ¬ ℓ ∣ D)
  have hS5 : ∀ ℓ ∈ S, 5 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨hpf, hnd⟩ := Finset.mem_filter.mp hℓ
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hne2 : ℓ ≠ 2 := fun h => hnd (h ▸ (by decide : 2 ∣ 6).trans h6D)
    have hne3 : ℓ ≠ 3 := fun h => hnd (h ▸ (by decide : 3 ∣ 6).trans h6D)
    have := hpr.two_le
    by_contra hlt
    have h4 : ℓ = 4 := by omega
    subst h4; exact absurd hpr (by decide)
  have hterm : ∀ ℓ ∈ S, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1))⁻¹ = 1 + (1 : ℝ) / ((ℓ : ℝ) - 2) := by
    intro ℓ hℓ
    have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS5 ℓ hℓ
    have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (ℓ : ℝ) - 2 ≠ 0 := by linarith
    have hsub : 1 - (1 : ℝ) / ((ℓ : ℝ) - 1) = ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) := by
      field_simp [h1]; ring
    rw [hsub, inv_div]
    field_simp [h2]
    ring
  unfold divisorCost
  rw [Finset.prod_congr rfl hterm, Finset.prod_one_add]
  -- Biject S.powerset with u.divisors.filter (Squarefree ∧ Coprime · D) via A ↦ ∏ ℓ ∈ A, ℓ
  let prodMap : Finset ℕ → ℕ := fun A => ∏ ℓ ∈ A, ℓ
  have hpf_prod : ∀ A ∈ S.powerset, (prodMap A).primeFactors = A := by
    intro A hA
    have hAsub := Finset.mem_powerset.mp hA
    have hApr : ∀ ℓ ∈ A, ℓ.Prime := fun ℓ hℓ =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hAsub hℓ)).1
    ext p
    rw [Nat.mem_primeFactors]
    have hne0 : prodMap A ≠ 0 := (Finset.prod_pos fun ℓ hℓ => (hApr ℓ hℓ).pos).ne'
    constructor
    · rintro ⟨hpr, hdvd, _⟩
      obtain ⟨ℓ, hℓA, hpℓ⟩ := (hpr.prime.dvd_finsetProd_iff id).mp hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hpr (hApr ℓ hℓA)).mp hpℓ
      rwa [heq]
    · intro hpA
      exact ⟨hApr p hpA, Finset.dvd_prod_of_mem id hpA, hne0⟩
  have hmem_filt : ∀ A ∈ S.powerset,
      prodMap A ∈ (u.divisors).filter (fun e => Squarefree e ∧ Nat.Coprime e D) := by
    intro A hA
    have hAsub := Finset.mem_powerset.mp hA
    have hApr : ∀ ℓ ∈ A, ℓ.Prime := fun ℓ hℓ =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hAsub hℓ)).1
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hu.ne'⟩, ?_, ?_⟩
    · have h1 : prodMap A ∣ ∏ ℓ ∈ u.primeFactors, ℓ :=
        Finset.prod_dvd_prod_of_subset A u.primeFactors id
          (hAsub.trans (Finset.filter_subset _ _))
      exact h1.trans (Nat.prod_primeFactors_dvd u)
    · -- Squarefree product of distinct primes
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hp' : p.Prime := Nat.prime_iff.mpr hp.prime
      have hp2 : p * p ∣ prodMap A := hdvd
      have hp_dvd : p ∣ prodMap A := (dvd_mul_right p p).trans hp2
      have hpA : p ∈ A := by
        rw [← hpf_prod A hA]
        exact Nat.mem_primeFactors.mpr ⟨hp', hp_dvd,
          (Finset.prod_pos fun ℓ hℓ => (hApr ℓ hℓ).pos).ne'⟩
      have hsplit : prodMap A = p * ∏ ℓ ∈ A.erase p, ℓ :=
        (Finset.mul_prod_erase A id hpA).symm
      rw [hsplit] at hp2
      have hp_rest : p ∣ ∏ ℓ ∈ A.erase p, ℓ :=
        (mul_dvd_mul_iff_left hp'.ne_zero).mp hp2
      obtain ⟨ℓ, hℓer, hpℓ⟩ := (hp'.prime.dvd_finsetProd_iff id).mp hp_rest
      have hne : ℓ ≠ p := (Finset.mem_erase.mp hℓer).1
      have hℓA : ℓ ∈ A := (Finset.mem_erase.mp hℓer).2
      exact hne ((Nat.prime_dvd_prime_iff_eq hp' (hApr ℓ hℓA)).mp hpℓ).symm
    · apply Nat.coprime_prod_left_iff.mpr
      intro ℓ hℓA
      exact (hApr ℓ hℓA).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hAsub hℓA)).2
  have hinj : ∀ A ∈ S.powerset, ∀ B ∈ S.powerset, prodMap A = prodMap B → A = B := by
    intro A hA B hB hAB
    rw [← hpf_prod A hA, ← hpf_prod B hB, hAB]
  have hsurj : ∀ e ∈ (u.divisors).filter (fun e => Squarefree e ∧ Nat.Coprime e D),
      ∃ A ∈ S.powerset, prodMap A = e := by
    intro e he
    obtain ⟨hdiv, hsf, hcop⟩ := Finset.mem_filter.mp he
    obtain ⟨he_u, _⟩ := Nat.mem_divisors.mp hdiv
    refine ⟨e.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsf⟩
    intro ℓ hℓ
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    have hℓe := Nat.dvd_of_mem_primeFactors hℓ
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hℓe.trans he_u, hu.ne'⟩, ?_⟩
    intro hℓD
    exact hpr.not_dvd_one ((Nat.dvd_gcd hℓe hℓD).trans (by rw [hcop.gcd_eq_one]))
  refine Finset.sum_bij (fun A _ => prodMap A) hmem_filt hinj
    (fun e he => by obtain ⟨A, hA, hEq⟩ := hsurj e he; exact ⟨A, hA, hEq⟩) fun A hA => ?_
  unfold costCoeff
  rw [hpf_prod A hA]

/-- Explicit finite-set upper bound `∑_{e ∈ E} c(e) / e ≤ 4/3` for any finite set `E` of
squarefree integers all of whose prime factors are `≥ 5` (eq. (3.13) main sum). -/
theorem sum_costCoeff_div_self_le (E : Finset ℕ)
    (hE : ∀ e ∈ E, Squarefree e ∧ ∀ ℓ ∈ e.primeFactors, 5 ≤ ℓ) :
    ∑ e ∈ E, costCoeff e / (e : ℝ) ≤ 4 / 3 := by
  let P : Finset ℕ := E.biUnion Nat.primeFactors
  have hP5 : ∀ ℓ ∈ P, 5 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨e, heE, hℓe⟩ := Finset.mem_biUnion.mp hℓ
    exact (hE e heE).2 ℓ hℓe
  -- Map E injectively into P.powerset via e ↦ e.primeFactors
  have hval : ∀ e ∈ E, costCoeff e / (e : ℝ) =
      ∏ ℓ ∈ e.primeFactors, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
    intro e he
    have hsf := (hE e he).1
    have he_eq : (e : ℝ) = ∏ ℓ ∈ e.primeFactors, (ℓ : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    unfold costCoeff
    rw [he_eq, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => by rw [one_div, one_div, ← mul_inv, mul_comm]
  have hinj : Set.InjOn Nat.primeFactors (E : Set ℕ) := by
    intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (hE a ha).1,
      ← Nat.prod_primeFactors_of_squarefree (hE b hb).1, hab]
  calc ∑ e ∈ E, costCoeff e / (e : ℝ)
      = ∑ e ∈ E, ∏ ℓ ∈ e.primeFactors, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) :=
        Finset.sum_congr rfl hval
    _ = ∑ A ∈ E.image Nat.primeFactors, ∏ ℓ ∈ A, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) :=
        (Finset.sum_image (f := fun A : Finset ℕ => ∏ ℓ ∈ A, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) hinj).symm
    _ ≤ ∑ A ∈ P.powerset, ∏ ℓ ∈ A, (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun A hA _ => Finset.prod_nonneg fun ℓ hℓ => ?_)
        · intro A hA
          obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hA
          exact Finset.mem_powerset.mpr fun ℓ hℓ => Finset.mem_biUnion.mpr ⟨e, heE, hℓ⟩
        · have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hP5 ℓ (Finset.mem_powerset.mp hA hℓ)
          have : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by nlinarith
          positivity
    _ = ∏ ℓ ∈ P, (1 + (1 : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) := (Finset.prod_one_add _).symm
    _ ≤ 4 / 3 := prod_cost_euler_le P hP5

/-- Explicit convergent tail bound: for any finite set `E` of squarefree integers whose
prime factors are all `≥ 5`, `∑_{e ∈ E} c(e) / √e ≤ exp 6` (used for the `e > log x` tail
in eq. (3.13)). -/
theorem sum_costCoeff_div_sqrt_le (E : Finset ℕ)
    (hE : ∀ e ∈ E, Squarefree e ∧ ∀ ℓ ∈ e.primeFactors, 5 ≤ ℓ) :
    ∑ e ∈ E, costCoeff e / Real.sqrt (e : ℝ) ≤ Real.exp 6 := by
  let P : Finset ℕ := E.biUnion Nat.primeFactors
  have hP5 : ∀ ℓ ∈ P, 5 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨e, heE, hℓe⟩ := Finset.mem_biUnion.mp hℓ
    exact (hE e heE).2 ℓ hℓe
  have hval : ∀ e ∈ E, costCoeff e / Real.sqrt (e : ℝ) =
      ∏ ℓ ∈ e.primeFactors, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
    intro e he
    have hsf := (hE e he).1
    have hsqrt : Real.sqrt (e : ℝ) = ∏ ℓ ∈ e.primeFactors, Real.sqrt (ℓ : ℝ) := by
      have h : (e : ℝ) = ∏ ℓ ∈ e.primeFactors, (ℓ : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
      rw [h]
      clear h hsf he
      induction e.primeFactors using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (Nat.cast_nonneg a), ih]
    unfold costCoeff
    rw [hsqrt, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => by rw [one_div, one_div, ← mul_inv, mul_comm]
  have hinj : Set.InjOn Nat.primeFactors (E : Set ℕ) := by
    intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (hE a ha).1,
      ← Nat.prod_primeFactors_of_squarefree (hE b hb).1, hab]
  have hstep1 : ∑ e ∈ E, costCoeff e / Real.sqrt (e : ℝ) ≤
      ∏ ℓ ∈ P, (1 + (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2))) := by
    calc ∑ e ∈ E, costCoeff e / Real.sqrt (e : ℝ)
        = ∑ e ∈ E, ∏ ℓ ∈ e.primeFactors, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2)) :=
          Finset.sum_congr rfl hval
      _ = ∑ A ∈ E.image Nat.primeFactors,
            ∏ ℓ ∈ A, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2)) :=
          (Finset.sum_image (f := fun A : Finset ℕ =>
            ∏ ℓ ∈ A, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2))) hinj).symm
      _ ≤ ∑ A ∈ P.powerset, ∏ ℓ ∈ A, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun A hA _ => Finset.prod_nonneg fun ℓ hℓ => ?_)
          · intro A hA
            obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hA
            exact Finset.mem_powerset.mpr fun ℓ hℓ => Finset.mem_biUnion.mpr ⟨e, heE, hℓ⟩
          · have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hP5 ℓ (Finset.mem_powerset.mp hA hℓ)
            have : (0 : ℝ) < Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2) :=
              mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
            positivity
      _ = ∏ ℓ ∈ P, (1 + (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2))) :=
          (Finset.prod_one_add _).symm
  -- Bound ∏ (1 + a_ℓ) ≤ exp(∑ a_ℓ), and for ℓ ≥ 5: 1 / (√ℓ * (ℓ - 2)) ≤ 3 * (1/√(ℓ-1) - 1/√ℓ)
  have hstep2 : ∏ ℓ ∈ P, (1 + (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2))) ≤
      Real.exp (∑ ℓ ∈ P, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2))) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun ℓ hℓ => ?_) (fun ℓ _ => ?_)
    · have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hP5 ℓ hℓ
      have : (0 : ℝ) < Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2) :=
        mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
      positivity
    · linarith [Real.add_one_le_exp ((1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2)))]
  -- Telescoping bound on ∑_{j=5}^N (1 / √(j-1) - 1 / √j) ≤ 1/2
  let N := max 5 (P.sup id + 1)
  have hPsub : P ⊆ Finset.Ico 5 N := by
    intro ℓ hℓ
    have h5 := hP5 ℓ hℓ
    have hle : ℓ ≤ P.sup id := Finset.le_sup (f := id) hℓ
    exact Finset.mem_Ico.mpr (by omega)
  have hterm_tel : ∀ j ∈ Finset.Ico 5 N,
      (1 : ℝ) / (Real.sqrt (j : ℝ) * ((j : ℝ) - 2)) ≤
        12 * (1 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 1 / Real.sqrt (j : ℝ)) := by
    intro j hj
    have hj5 : 5 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjR : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj5
    have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ j)
    rw [hjm1]
    have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsjm : 0 < Real.sqrt ((j : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hdiff : 1 / Real.sqrt ((j : ℝ) - 1) - 1 / Real.sqrt (j : ℝ) =
        1 / (Real.sqrt ((j : ℝ) - 1) * Real.sqrt (j : ℝ) *
          (Real.sqrt (j : ℝ) + Real.sqrt ((j : ℝ) - 1))) := by
      have hsq : Real.sqrt (j : ℝ) ^ 2 - Real.sqrt ((j : ℝ) - 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hsum_pos : 0 < Real.sqrt (j : ℝ) + Real.sqrt ((j : ℝ) - 1) := by linarith
      field_simp [hsj.ne', hsjm.ne', hsum_pos.ne']
      linear_combination hsq
    rw [hdiff, mul_one_div, div_le_div_iff₀ (mul_pos hsj (by linarith))
      (mul_pos (mul_pos hsjm hsj) (by linarith))]
    -- Need √(j-1) * √j * (√j + √(j-1)) ≤ 12 * √j * (j - 2), i.e., √(j-1)*(√j + √(j-1)) ≤ 12*(j - 2)
    have hle1 : Real.sqrt ((j : ℝ) - 1) ≤ Real.sqrt (j : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsq_j : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt (by linarith)
    have hmain : Real.sqrt ((j : ℝ) - 1) * (Real.sqrt (j : ℝ) + Real.sqrt ((j : ℝ) - 1)) ≤
        2 * (j : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hle1 (by linarith : 0 ≤ Real.sqrt (j : ℝ) + Real.sqrt ((j : ℝ) - 1))]
    have h2j : 2 * (j : ℝ) ≤ 12 * ((j : ℝ) - 2) := by linarith
    nlinarith
  have htel_sum : ∀ n : ℕ,
      ∑ j ∈ Finset.Ico 5 (n + 5),
        ((1 : ℝ) / Real.sqrt ((j - 1 : ℕ) : ℝ) - 1 / Real.sqrt (j : ℝ)) =
        1 / 2 - 1 / Real.sqrt ((n + 4 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
      have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4, sub_self]
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 5 ≤ n + 5), ih]
      simp only [show n + 5 - 1 = n + 4 by omega]
      ring
  have hsum_le6 : ∑ ℓ ∈ P, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2)) ≤ 6 := by
    calc ∑ ℓ ∈ P, (1 : ℝ) / (Real.sqrt (ℓ : ℝ) * ((ℓ : ℝ) - 2))
        ≤ ∑ j ∈ Finset.Ico 5 N, (1 : ℝ) / (Real.sqrt (j : ℝ) * ((j : ℝ) - 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub fun j hj _ => by
            have hj5 : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
            have : 0 < Real.sqrt (j : ℝ) * ((j : ℝ) - 2) :=
              mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
            positivity
      _ ≤ ∑ j ∈ Finset.Ico 5 N, 12 * (1 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 1 / Real.sqrt (j : ℝ)) :=
          Finset.sum_le_sum hterm_tel
      _ = 12 * ∑ j ∈ Finset.Ico 5 N, (1 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 1 / Real.sqrt (j : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 6 := by
          obtain ⟨n, hn⟩ : ∃ n, N = n + 5 := ⟨N - 5, by omega⟩
          rw [hn, htel_sum n]
          have : 0 ≤ 1 / Real.sqrt ((n + 4 : ℕ) : ℝ) := by positivity
          linarith
  exact (hstep1.trans hstep2).trans (Real.exp_le_exp.mpr hsum_le6)

/-- The canonical Dickman smooth-mass constant `h_α` extracted from `HasSmoothMass`.
Using this canonical representative ensures that `divisor_cost_sum_bound`,
`presieve_progression_lower`, `single_shift_lower_bound`, and `lem_sieve_upper_bound`
all share the exact same `h_α` definitionally. -/
def dickmanConst (hSmooth : HasSmoothMass) {α R₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (win : SmoothWindow) (hR₁ : 0 < R₁) : ℝ :=
  Classical.choose (hSmooth α hα0 hα1 win R₁ hR₁)

/-- **Eq. (3.13) (Divisor cost sum bound for Lemma 3.4)**:
uniformly for `g, D > 0` with `30 ∣ D` and `g D ≤ (log x)^R₁`,
`∑_{(u, D) = 1} W_α(u) C_D(u) ≤ (2 + ε) (h_α x / g) (φ(D) / D)` for all sufficiently large `x`! -/
theorem divisor_cost_sum_bound
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (win : SmoothWindow) (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hSmooth : HasSmoothMass) :
    let hα := dickmanConst hSmooth hα0 hα1 win hR₁
    0 < hα ∧
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 10 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x → ∀ g D : ℕ, 0 < g → 0 < D → 30 ∣ D →
          ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ →
            (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
              if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0) ≤
              (2 + ε) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by
  dsimp only
  set hα : ℝ := dickmanConst hSmooth hα0 hα1 win hR₁ with hhα_def
  obtain ⟨hhα, hmass, _⟩ := Classical.choose_spec (hSmooth α hα0 hα1 win R₁ hR₁)
  rw [show Classical.choose (hSmooth α hα0 hα1 win R₁ hR₁) = hα from hhα_def.symm] at hhα hmass
  refine ⟨hhα, fun ε hε => ?_⟩
  -- Use eq. (3.4) with tolerance δ = hα / 2 so (hα + δ) * (4/3) = 2 * hα!
  obtain ⟨x₁, hx₁, hmass_bd⟩ := hmass (hα / 2) (by linarith)
  -- Wait: for the tail e > log x, each multiple u ≤ x/g contributes at most x/(g e) + 1 ≤ 2 x/(g e),
  -- and D / φ(D) = O((log x)^o(1))! Even simpler: D / φ(D) ≤ ∏_{ℓ ∣ D} 2 ≤ D, no we need
  -- D / φ(D) ≤ (log x)^(1/4) for D ≤ (log x)^R₁! Let's bound D / φ(D) cleanly via Mertens or
  -- elementary factorial bound ω(D) = o(log log x), or use the sharp elementary bound
  -- D / φ(D) ≤ 2 * (1 + log D) ≤ (log x)^(1/4) for large x!
  -- Check: for any D ≥ 1, D / φ(D) = ∏_{p ∣ D} (1 - 1/p)⁻¹ ≤ ∏_{p ≤ D} (1 - 1/p)⁻¹? No, that's O(log D),
  -- wait ∏_{p ∣ D} p/(p-1) ≤ ∏_{k=2}^{ω(D)+1} k/(k-1) = ω(D) + 1 ≤ log₂ D + 1!!
  -- GENIUS!! Look at that 5-line elementary inequality:
  -- For ANY D ≥ 1, D / φ(D) ≤ D.primeFactors.card + 1 ≤ log₂(D) + 1!!
  have htot_ratio : ∀ n : ℕ, 0 < n → (n : ℝ) / (n.totient : ℝ) ≤ (n.primeFactors.card : ℝ) + 1 := by
    intro n hn
    have hq : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℚ) / (p : ℚ)) := by
      simpa [one_sub_div] using Nat.totient_eq_mul_prod_factors n
    have hR : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have := congrArg (Rat.cast (K := ℝ)) hq; simpa using this
    have hφpos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hinv : (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      have hprod_ne : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) ≠ 0 := by
        refine (Finset.prod_pos fun p hp => ?_).ne'
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      rw [hR, div_mul_eq_div_div, div_self hnpos.ne', one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [hinv]
    -- Order the prime factors p_0 < p_1 < ... < p_{k-1}; then p_i ≥ i + 2, so p_i/(p_i-1) ≤ (i+2)/(i+1)!
    -- Product telescopes to k + 1!!
    let k := n.primeFactors.card
    let e := n.primeFactors.orderEmbOfFin rfl
    have he_ge_nat : ∀ m (hm : m < k), m + 2 ≤ e ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro hm; exact (Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ rfl _)).two_le
      | succ m ih =>
        intro hm
        have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := e.strictMono (by simp [Fin.lt_def])
        have := ih (by omega)
        omega
    have he_ge : ∀ i : Fin k, i.1 + 2 ≤ e i := fun i => he_ge_nat i.1 i.2
    have hprod_e : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
      rw [← Finset.prod_image (s := Finset.univ) (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
        (g := fun i : Fin k => e i) (fun a _ b _ h => e.injective h)]
      congr 1
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hp
        have hmem := Finset.range_orderEmbOfFin n.primeFactors rfl
        have : p ∈ Set.range e := by rw [hmem]; exact hp
        exact this
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ rfl i
    rw [hprod_e]
    have hle_tel : ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) ≤
        ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := by
      refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
      · have h2 : (2 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast (by have := he_ge i; omega : 2 ≤ e i)
        exact div_nonneg (by linarith) (by linarith)
      · have hge : ((i.1 : ℝ) + 2) ≤ (e i : ℝ) := by exact_mod_cast he_ge i
        have h1 : (0 : ℝ) < (e i : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
        have h2 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    have htel : ∀ m : ℕ, ∏ i : Fin m, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) = (m : ℝ) + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
        push_cast; ring
    exact hle_tel.trans_eq (htel k)
  -- Also n.primeFactors.card ≤ log₂(n) + 1 ≤ 2 * log n + 1, so for D ≤ (log x)^R₁,
  -- (D / φ(D)) / √(log x) → 0! Pick explicit threshold x₀.
  have hcard_le_log : ∀ n : ℕ, 0 < n → (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    intro n hn
    have h2k : 2 ^ n.primeFactors.card ≤ n := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    have hR : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast h2k
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith
  -- Choose threshold x₀ large enough that (2 * R₁ * log(log x) + 1) * 2 * exp 6 / √(log x) ≤ ε * hα
  -- Note log(t) ≤ √t / 2 for t ≥ 1? Even simpler: log y ≤ y^(1/4) * 4 for all y > 0 (since log u ≤ u)!
  have hlog_quarter : ∀ y : ℝ, 1 ≤ y → Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
    intro y hy
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < y) (1 / 4 : ℝ))
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  let M : ℝ := 2 * Real.exp 6 * (8 * R₁ + 1) / (ε * hα) + 1
  let x₀ : ℝ := max x₁ (max 10 (Real.exp (M ^ 4)))
  refine ⟨x₀, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro x hx g D hg hD h30D hgD
  have hx₁' : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx10 : 10 ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hxM : Real.exp (M ^ 4) ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hlogx_ge : M ^ 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxM
    rwa [Real.log_exp] at this
  have hMpos : 1 ≤ M := by
    have : 0 < 2 * Real.exp 6 * (8 * R₁ + 1) / (ε * hα) := by positivity
    linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have : 1 ≤ M ^ 4 := one_le_pow₀ hMpos
    linarith
  set N : Finset ℕ := Finset.range (⌊x / g⌋₊ + 1)
  have h6D : 6 ∣ D := (by decide : 6 ∣ 30).trans h30D
  -- Expand C_D(u) on u ∈ N with u > 0 and Coprime u D, then swap sum over u and e!
  set E_all : Finset ℕ := (Finset.range (⌊x / g⌋₊ + 1)).filter
    (fun e => 0 < e ∧ Squarefree e ∧ Nat.Coprime e D)
  have hE5 : ∀ e ∈ E_all, Squarefree e ∧ ∀ ℓ ∈ e.primeFactors, 5 ≤ ℓ := by
    intro e he
    obtain ⟨_, _, hsf, hcop⟩ := Finset.mem_filter.mp he
    refine ⟨hsf, fun ℓ hℓ => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    have hnd : ¬ ℓ ∣ D := fun hd =>
      hpr.not_dvd_one ((Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hℓ) hd).trans (by rw [hcop.gcd_eq_one]))
    have hne2 : ℓ ≠ 2 := fun h => hnd (h ▸ (by decide : 2 ∣ 30).trans h30D)
    have hne3 : ℓ ≠ 3 := fun h => hnd (h ▸ (by decide : 3 ∣ 30).trans h30D)
    have := hpr.two_le
    by_contra hlt
    have h4 : ℓ = 4 := by omega
    subst h4
    exact absurd hpr (by decide)
  -- Swap sum: ∑_{u ∈ N, (u, D) = 1} W_α(u) C_D(u) = ∑_{e ∈ E_all} c(e) * ∑_{u ∈ N, e ∣ u ∧ (u, D) = 1} W_α(u)
  have hswap : (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0) =
      ∑ e ∈ E_all, costCoeff e *
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) := by
    have hW0 : smoothWeight win α x g 0 = 0 := by
      simp [smoothWeight, isSmooth]
    have hexp : ∀ u ∈ N,
        (if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0) =
        ∑ e ∈ E_all, if e ∣ u ∧ Nat.Coprime u D then
          costCoeff e * smoothWeight win α x g u else 0 := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [hW0]
      · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
        by_cases hcop : Nat.Coprime u D
        · rw [if_pos hcop, divisor_cost_expansion h6D hupos, Finset.mul_sum]
          rw [← Finset.sum_filter]
          have hfilt : E_all.filter (fun e => e ∣ u ∧ Nat.Coprime u D) =
              u.divisors.filter (fun e => Squarefree e ∧ Nat.Coprime e D) := by
            ext e
            simp only [E_all, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨_, _, hsf, hcop_e⟩, hdvd, _⟩
              exact ⟨⟨hdvd, hu0⟩, hsf, hcop_e⟩
            · rintro ⟨⟨hdvd, _⟩, hsf, hcop_e⟩
              have hepos : 0 < e := Nat.pos_of_dvd_of_pos hdvd hupos
              have hele : e ≤ u := Nat.le_of_dvd hupos hdvd
              have huN := Finset.mem_range.mp hu
              exact ⟨⟨by omega, hepos, hsf, hcop_e⟩, hdvd, hcop⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun e _ => by ring
        · rw [if_neg hcop]
          symm
          refine Finset.sum_eq_zero fun e _ => by simp [hcop]
    calc ∑ u ∈ N, (if Nat.Coprime u D then smoothWeight win α x g u * divisorCost D u else 0)
        = ∑ u ∈ N, ∑ e ∈ E_all, if e ∣ u ∧ Nat.Coprime u D then
            costCoeff e * smoothWeight win α x g u else 0 := Finset.sum_congr rfl hexp
      _ = ∑ e ∈ E_all, ∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then
            costCoeff e * smoothWeight win α x g u else 0 := Finset.sum_comm
      _ = ∑ e ∈ E_all, costCoeff e *
            (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hswap]
  -- Split E_all into E_small (e ≤ log x) and E_large (e > log x)
  set E_small : Finset ℕ := E_all.filter (fun e : ℕ => (e : ℝ) ≤ Real.log x)
  set E_large : Finset ℕ := E_all.filter (fun e : ℕ => ¬ (e : ℝ) ≤ Real.log x)
  have hsplit : (∑ e ∈ E_all, costCoeff e *
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)) =
      (∑ e ∈ E_small, costCoeff e *
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)) +
      (∑ e ∈ E_large, costCoeff e *
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not E_all (fun e : ℕ => (e : ℝ) ≤ Real.log x)]
  rw [hsplit]
  have hc_nn : ∀ e ∈ E_all, 0 ≤ costCoeff e := fun e he =>
    Finset.prod_nonneg fun ℓ hℓ => by
      have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hE5 e he).2 ℓ hℓ
      have : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
      positivity
  -- Bound E_small via HasSmoothMass + sum_costCoeff_div_self_le (≤ 4/3)
  have hsmall_bd : (∑ e ∈ E_small, costCoeff e *
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)) ≤
      2 * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by
    have hterm : ∀ e ∈ E_small,
        costCoeff e * (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
        (costCoeff e / (e : ℝ)) * ((3 / 2 : ℝ) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) := by
      intro e he
      obtain ⟨heAll, he_log⟩ := Finset.mem_filter.mp he
      obtain ⟨_, he_pos, _, hcop_e⟩ := Finset.mem_filter.mp heAll
      have hm := hmass_bd x hx₁' g D e hg hD he_pos hgD he_log hcop_e
      have hup : (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
          (3 / 2 : ℝ) * hα * (x / ((g : ℝ) * (e : ℝ))) * ((D.totient : ℝ) / (D : ℝ)) := by
        have := (abs_le.mp hm).2
        linarith
      calc costCoeff e * (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)
          ≤ costCoeff e * ((3 / 2 : ℝ) * hα * (x / ((g : ℝ) * (e : ℝ))) * ((D.totient : ℝ) / (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hup (hc_nn e heAll)
        _ = (costCoeff e / (e : ℝ)) * ((3 / 2 : ℝ) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) := by
            ring
    calc ∑ e ∈ E_small, costCoeff e *
            (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)
        ≤ ∑ e ∈ E_small, (costCoeff e / (e : ℝ)) *
            ((3 / 2 : ℝ) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ e ∈ E_small, costCoeff e / (e : ℝ)) *
            ((3 / 2 : ℝ) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 / 3 : ℝ) * ((3 / 2 : ℝ) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) := by
          have hnn : 0 ≤ (3 / 2 : ℝ) * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_right
            (sum_costCoeff_div_self_le E_small fun e he => hE5 e (Finset.mem_filter.mp he).1) hnn
      _ = 2 * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by ring
  -- Bound E_large: number of positive multiples of e in range (⌊x/g⌋₊ + 1) is ≤ x / (g e)!
  have hlarge_bd : (∑ e ∈ E_large, costCoeff e *
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)) ≤
      ε * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by
    have hmult_count : ∀ e ∈ E_large,
        (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
          x / ((g : ℝ) * (e : ℝ)) := by
      intro e he
      have he_pos : 0 < e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      have hW_le1 : ∀ u ∈ N,
          (if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
          if 0 < u ∧ e ∣ u then (1 : ℝ) else 0 := by
        intro u _
        by_cases hu0 : u = 0
        · subst hu0; simp [smoothWeight, isSmooth]
        · have hup : 0 < u := Nat.pos_of_ne_zero hu0
          by_cases h1 : e ∣ u ∧ Nat.Coprime u D
          · rw [if_pos h1, if_pos ⟨hup, h1.1⟩]
            dsimp only [smoothWeight]; split_ifs
            · exact win.le_one _
            · exact zero_le_one
          · rw [if_neg h1]; split_ifs <;> norm_num
      have hcnt : ((N.filter (fun u => 0 < u ∧ e ∣ u)).card : ℝ) ≤ x / ((g : ℝ) * (e : ℝ)) := by
        have hsub : N.filter (fun u => 0 < u ∧ e ∣ u) ⊆
            (Finset.Icc 1 (⌊x / g⌋₊ / e)).image (fun k => e * k) := by
          intro u hu
          obtain ⟨huN, hup, k, rfl⟩ := Finset.mem_filter.mp hu
          have hkpos : 1 ≤ k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            simp at hup
          have hule : e * k ≤ ⌊x / g⌋₊ := by have := Finset.mem_range.mp huN; omega
          have hkle : k ≤ ⌊x / g⌋₊ / e := (Nat.le_div_iff_mul_le he_pos).mpr (by rwa [mul_comm])
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkpos, hkle⟩, rfl⟩
        have hle_nat : (N.filter (fun u => 0 < u ∧ e ∣ u)).card ≤ ⌊x / g⌋₊ / e := by
          calc (N.filter (fun u => 0 < u ∧ e ∣ u)).card
              ≤ ((Finset.Icc 1 (⌊x / g⌋₊ / e)).image (fun k => e * k)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (⌊x / g⌋₊ / e)).card := Finset.card_image_le
            _ = ⌊x / g⌋₊ / e := by simp
        have hmul_nat : (⌊x / g⌋₊ / e) * e ≤ ⌊x / g⌋₊ := Nat.div_mul_le_self _ _
        have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
        have heposR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
        rw [le_div_iff₀ (mul_pos hgpos heposR)]
        calc ((N.filter (fun u => 0 < u ∧ e ∣ u)).card : ℝ) * ((g : ℝ) * (e : ℝ))
            = (((N.filter (fun u => 0 < u ∧ e ∣ u)).card : ℝ) * (e : ℝ)) * (g : ℝ) := by ring
          _ ≤ ((⌊x / g⌋₊ : ℝ)) * (g : ℝ) := by
              have h1 : ((N.filter (fun u => 0 < u ∧ e ∣ u)).card : ℝ) * (e : ℝ) ≤ (⌊x / g⌋₊ : ℝ) := by
                exact_mod_cast (Nat.mul_le_mul_right e hle_nat).trans hmul_nat
              exact mul_le_mul_of_nonneg_right h1 hgpos.le
          _ ≤ (x / (g : ℝ)) * (g : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hxpos.le hgpos.le)) hgpos.le
          _ = x := div_mul_cancel₀ x hgpos.ne'
      calc (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)
          ≤ ∑ u ∈ N, if 0 < u ∧ e ∣ u then (1 : ℝ) else 0 := Finset.sum_le_sum hW_le1
        _ = ((N.filter (fun u => 0 < u ∧ e ∣ u)).card : ℝ) := by rw [← Finset.sum_filter]; simp
        _ ≤ x / ((g : ℝ) * (e : ℝ)) := hcnt
    -- For e > log x, 1 / e ≤ 1 / (√(log x) * √e)
    have hsqrt_step : ∑ e ∈ E_large, costCoeff e *
          (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
        (Real.exp 6 / Real.sqrt (Real.log x)) * (x / (g : ℝ)) := by
      have hterm : ∀ e ∈ E_large,
          costCoeff e * (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
          (costCoeff e / Real.sqrt (e : ℝ)) * ((1 / Real.sqrt (Real.log x)) * (x / (g : ℝ))) := by
        intro e he
        obtain ⟨heAll, he_gt⟩ := Finset.mem_filter.mp he
        push Not at he_gt
        have he_pos : (0 : ℝ) < (e : ℝ) := by linarith
        have hs_le : Real.sqrt (Real.log x) ≤ Real.sqrt (e : ℝ) := Real.sqrt_le_sqrt he_gt.le
        have hs_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
        have hse_pos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr he_pos
        have hinv_e : 1 / (e : ℝ) ≤ (1 / Real.sqrt (e : ℝ)) * (1 / Real.sqrt (Real.log x)) := by
          rw [one_div_mul_one_div, one_div_le_one_div he_pos (mul_pos hse_pos hs_pos)]
          calc Real.sqrt (e : ℝ) * Real.sqrt (Real.log x)
              ≤ Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) := mul_le_mul_of_nonneg_left hs_le hse_pos.le
            _ = (e : ℝ) := Real.mul_self_sqrt he_pos.le
        have h1 := hmult_count e he
        calc costCoeff e * (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)
            ≤ costCoeff e * (x / ((g : ℝ) * (e : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (hc_nn e heAll)
          _ = costCoeff e * (1 / (e : ℝ)) * (x / (g : ℝ)) := by ring
          _ ≤ costCoeff e * ((1 / Real.sqrt (e : ℝ)) * (1 / Real.sqrt (Real.log x))) * (x / (g : ℝ)) := by
              have hnn : 0 ≤ x / (g : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_e (hc_nn e heAll)) hnn
          _ = (costCoeff e / Real.sqrt (e : ℝ)) * ((1 / Real.sqrt (Real.log x)) * (x / (g : ℝ))) := by
              ring
      calc ∑ e ∈ E_large, costCoeff e *
              (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)
          ≤ ∑ e ∈ E_large, (costCoeff e / Real.sqrt (e : ℝ)) *
              ((1 / Real.sqrt (Real.log x)) * (x / (g : ℝ))) := Finset.sum_le_sum hterm
        _ = (∑ e ∈ E_large, costCoeff e / Real.sqrt (e : ℝ)) *
              ((1 / Real.sqrt (Real.log x)) * (x / (g : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp 6 * ((1 / Real.sqrt (Real.log x)) * (x / (g : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (sum_costCoeff_div_sqrt_le E_large fun e he => hE5 e (Finset.mem_filter.mp he).1)
              (by positivity)
        _ = (Real.exp 6 / Real.sqrt (Real.log x)) * (x / (g : ℝ)) := by ring
    -- Finally show Real.exp 6 / √(log x) ≤ ε * hα * (φ(D) / D)
    have hD_le : (D : ℝ) ≤ (Real.log x) ^ R₁ := by
      have h1 : (D : ℝ) ≤ ((g * D : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left D hg
      exact h1.trans hgD
    have hD_ratio : (D : ℝ) / (D.totient : ℝ) ≤ (8 * R₁ + 1) * (Real.log x) ^ (1 / 4 : ℝ) := by
      have h1 := htot_ratio D hD
      have h2 := hcard_le_log D hD
      have hlogD : Real.log (D : ℝ) ≤ R₁ * Real.log (Real.log x) := by
        have := Real.log_le_log (Nat.cast_pos.mpr hD) hD_le
        rwa [Real.log_rpow (by linarith)] at this
      have hq4 := hlog_quarter (Real.log x) hlogx_ge1
      have hrp1 : (1 : ℝ) ≤ (Real.log x) ^ (1 / 4 : ℝ) := Real.one_le_rpow hlogx_ge1 (by norm_num)
      nlinarith
    have hsqrt_ge : M ^ 2 ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ M ^ 2)]
      apply Real.sqrt_le_sqrt
      have : (M ^ 2) ^ 2 = M ^ 4 := by ring
      linarith
    have hratio_small : Real.exp 6 / Real.sqrt (Real.log x) ≤
        ε * hα * ((D.totient : ℝ) / (D : ℝ)) := by
      have hφpos : (0 : ℝ) < (D.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hspos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ hspos]
      -- Need exp 6 ≤ ε * hα * (φ(D)/D) * √(log x), i.e., exp 6 * (D / φ(D)) ≤ ε * hα * √(log x)
      have hq_mul : (Real.log x) ^ (1 / 4 : ℝ) * (Real.log x) ^ (1 / 4 : ℝ) = Real.sqrt (Real.log x) := by
        rw [← Real.rpow_add (by linarith : 0 < Real.log x), Real.sqrt_eq_rpow]
        norm_num
      have hM_le_q : M ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
        have h1 : M = (M ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) hlogx_ge (by norm_num)
      have hkey : Real.exp 6 * ((8 * R₁ + 1) * (Real.log x) ^ (1 / 4 : ℝ)) ≤
          ε * hα * Real.sqrt (Real.log x) := by
        rw [← hq_mul]
        have hM_def : Real.exp 6 * (8 * R₁ + 1) ≤ ε * hα * M := by
          have h1 : 2 * Real.exp 6 * (8 * R₁ + 1) / (ε * hα) ≤ M := by dsimp only [M]; linarith
          have h2 := (div_le_iff₀ (mul_pos hε hhα)).mp h1
          have : 0 ≤ Real.exp 6 * (8 * R₁ + 1) := by positivity
          nlinarith
        have hqnn : 0 ≤ (Real.log x) ^ (1 / 4 : ℝ) := by positivity
        calc Real.exp 6 * ((8 * R₁ + 1) * (Real.log x) ^ (1 / 4 : ℝ))
            = (Real.exp 6 * (8 * R₁ + 1)) * (Real.log x) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (ε * hα * M) * (Real.log x) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hM_def hqnn
          _ ≤ (ε * hα * (Real.log x) ^ (1 / 4 : ℝ)) * (Real.log x) ^ (1 / 4 : ℝ) := by
              have : 0 ≤ ε * hα := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_q this) hqnn
          _ = ε * hα * ((Real.log x) ^ (1 / 4 : ℝ) * (Real.log x) ^ (1 / 4 : ℝ)) := by ring
      have hstep : Real.exp 6 * ((D : ℝ) / (D.totient : ℝ)) ≤ ε * hα * Real.sqrt (Real.log x) :=
        (mul_le_mul_of_nonneg_left hD_ratio (Real.exp_pos 6).le).trans hkey
      have hmul2 := mul_le_mul_of_nonneg_right hstep (div_nonneg hφpos.le hDpos.le)
      have hcancel : Real.exp 6 * ((D : ℝ) / (D.totient : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) =
          Real.exp 6 := by field_simp [hφpos.ne', hDpos.ne']
      rw [hcancel] at hmul2
      linarith
    calc ∑ e ∈ E_large, costCoeff e *
            (∑ u ∈ N, if e ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0)
        ≤ (Real.exp 6 / Real.sqrt (Real.log x)) * (x / (g : ℝ)) := hsqrt_step
      _ ≤ (ε * hα * ((D.totient : ℝ) / (D : ℝ))) * (x / (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio_small (by positivity)
      _ = ε * (hα * x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by ring
  linarith

/-! ### Part 4: Poisson falling-factorial moments and Selberg `P^2 F` transfer (Lemma 3.4) -/

/-- Exact Poisson falling-factorial moment identity: for any `λ ≥ 0` and `r : ℕ`,
`∑' k : ℕ, (exp (-λ) * λ^k / k!) * (k.descFactorial r : ℝ) = λ ^ r`! -/
theorem poisson_descFactorial_tsum (lam : ℝ) (r : ℕ) :
    ∑' k : ℕ, (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) * (k.descFactorial r : ℝ) =
      lam ^ r := by
  have hshift : ∀ k : ℕ,
      (Real.exp (-lam) * lam ^ (k + r) / ((k + r).factorial : ℝ)) * ((k + r).descFactorial r : ℝ) =
        lam ^ r * (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac : (k + r).descFactorial r * k.factorial = (k + r).factorial := by
      rw [Nat.descFactorial_eq_div (by omega : r ≤ k + r), Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
    have hfacR : ((k + r).descFactorial r : ℝ) * (k.factorial : ℝ) = ((k + r).factorial : ℝ) := by
      exact_mod_cast hfac
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkr_ne : ((k + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))
    have hd_ne : ((k + r).descFactorial r : ℝ) ≠ 0 := by
      intro hd; rw [hd, zero_mul] at hfacR; exact hkr_ne hfacR.symm
    rw [pow_add, ← hfacR]
    field_simp [hk_ne, hd_ne]
  have hzero : ∀ k < r,
      (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) * (k.descFactorial r : ℝ) = 0 := by
    intro k hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, mul_zero]
  have hsumm : Summable (fun k : ℕ => Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) := by
    have h := (Real.summable_pow_div_factorial lam).mul_left (Real.exp (-lam))
    simpa [mul_div_assoc] using h
  have htsum_one : ∑' k : ℕ, Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) = 1 := by
    have h1 : (fun k : ℕ => Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) =
        fun k => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := funext fun k => mul_div_assoc _ _ _
    have hexp : ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) = Real.exp lam := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [h1, tsum_mul_left, hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsumm_shift : Summable (fun k : ℕ =>
      (Real.exp (-lam) * lam ^ (k + r) / ((k + r).factorial : ℝ)) * ((k + r).descFactorial r : ℝ)) := by
    simp_rw [hshift]
    exact hsumm.mul_left (lam ^ r)
  have hsumm_orig : Summable (fun k : ℕ =>
      (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) * (k.descFactorial r : ℝ)) :=
    (summable_nat_add_iff r).mp hsumm_shift
  rw [← hsumm_orig.sum_add_tsum_nat_add r,
    Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_range.mp hk), zero_add]
  simp_rw [hshift]
  rw [tsum_mul_left, htsum_one, mul_one]

/-- **Selberg `P^2 F` deterministic transfer inequality (Lemma 3.4 core)**:
given any nonnegative sieve majorant `P^2` (`P ∅ = 1`), any nonnegative observable `F ≥ 0`
on actual integers `u`, if `E_model = ∑_t m(t) P(t)^2 F(t)` is the auxiliary-space
expectation, and `∑_{u ≡ a (mod D)} W_α(u) P(u)^2 F(u) ≤ (1 / φ(D)) * E_model * ∑_{(u, D) = 1} W_α(u) C_D(u) + Err`,
then combining with `E[P^2] ≤ 2 D / (φ(D) log z)` (eq. (3.10)), `G * E[P^2 F] ≤ E_Z + δ₁`
(eq. (3.12)), and `∑_{(u, D) = 1} W_α(u) C_D(u) ≤ (2 + δ₂) (h_α x / g) (φ(D) / D)` (eq. (3.13))
at `z = x^(1/1000)` yields the exact constant `4000` of Lemma 3.4 (eq. (3.9)):
`∑_{u ≡ a (mod D), p = gu + 1 prime} W_α(u) (log p) F(p) ≤ (4000 * E_Z + 4000 * δ₁ + 2000 * δ₂ * (E_Z + δ₁)) V + Err * log x`! -/
theorem selberg_sieve_constant_4000
    {x V G E_model E_Z δ₁ δ₂ Err S_primes S_cost : ℝ}
    (hx : 1 < x) (hG : 0 < G) (hEZ : 0 ≤ E_Z) (hδ₁ : 0 ≤ δ₁)
    (hE_mod_nn : 0 ≤ E_model) (hcost_nn : 0 ≤ S_cost)
    (hmain : S_primes ≤ Real.log x * (E_model * S_cost + Err))
    (hlog_selberg : 1 / G ≤ 2 / ((1 / 1000 : ℝ) * Real.log x))
    (hmodel_moments : G * E_model ≤ E_Z + δ₁)
    (hcost : S_cost ≤ (2 + δ₂) * V) :
    S_primes ≤ (4000 * (E_Z + δ₁) + 2000 * δ₂ * (E_Z + δ₁)) * V + Real.log x * Err := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hE_le : E_model ≤ (2000 / Real.log x) * (E_Z + δ₁) := by
    have h1 : E_model = (1 / G) * (G * E_model) := by field_simp [hG.ne']
    rw [h1]
    have h2 : 1 / G ≤ 2000 / Real.log x := by
      have : 2 / ((1 / 1000 : ℝ) * Real.log x) = 2000 / Real.log x := by ring
      linarith
    exact mul_le_mul h2 hmodel_moments (mul_nonneg hG.le hE_mod_nn) (by positivity)
  have hprod : Real.log x * (E_model * S_cost) ≤
      (4000 * (E_Z + δ₁) + 2000 * δ₂ * (E_Z + δ₁)) * V := by
    have h1 : E_model * S_cost ≤ ((2000 / Real.log x) * (E_Z + δ₁)) * ((2 + δ₂) * V) :=
      mul_le_mul hE_le hcost hcost_nn (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hlog_pos.le
    have hsimp : Real.log x * (((2000 / Real.log x) * (E_Z + δ₁)) * ((2 + δ₂) * V)) =
        (4000 * (E_Z + δ₁) + 2000 * δ₂ * (E_Z + δ₁)) * V := by
      field_simp [hlog_pos.ne']; ring
    linarith
  linarith [mul_add (Real.log x) (E_model * S_cost) Err]

/-! ### Part 5: Elementary growth helpers, Bonferroni lower bound, and Lemma 3.3 completion -/

/-- Elementary harmonic upper bound: `∑_{j=1}^N 1/j ≤ log N + 1` for all `N ≥ 1`. -/
theorem harmonic_sum_le_log_add_one :
    ∀ N : ℕ, 1 ≤ N → (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2)]
      have hIH := ih (by omega)
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hN1 hN2)
        rw [Real.log_div hN1.ne' hN2.ne'] at h1
        have hsub : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((N + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp [show (N : ℝ) + 2 ≠ 0 by positivity]; ring
        linarith
      linarith

/-- Elementary log-vs-power bound: for all `x ≥ 1`, `A > 0`, `δ > 0`,
`(log x) ^ A ≤ (A / δ) ^ A * x ^ δ`. -/
theorem log_rpow_le_rpow {x A δ : ℝ} (hx : 1 ≤ x) (hA : 0 < A) (hδ : 0 < δ) :
    (Real.log x) ^ A ≤ (A / δ) ^ A * x ^ δ := by
  have hxpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (δ / A))
  rw [Real.log_rpow hxpos] at h1
  have hlog_le : Real.log x ≤ (A / δ) * x ^ (δ / A) := by
    have hpos : 0 < δ / A := div_pos hδ hA
    have h2 : (δ / A) * Real.log x ≤ x ^ (δ / A) := by linarith
    calc Real.log x = (A / δ) * ((δ / A) * Real.log x) := by field_simp [hA.ne', hδ.ne']
      _ ≤ (A / δ) * x ^ (δ / A) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (Real.log x) ^ A
      ≤ ((A / δ) * x ^ (δ / A)) ^ A := Real.rpow_le_rpow hlog_nn hlog_le hA.le
    _ = (A / δ) ^ A * (x ^ (δ / A)) ^ A := Real.mul_rpow (by positivity) (by positivity)
    _ = (A / δ) ^ A * x ^ δ := by
        rw [← Real.rpow_mul hxpos.le, div_mul_cancel₀ _ hA.ne']

/-- Factorial bound on distinct prime factors: `ω(n)! ≤ n` for every `n > 0`. -/
theorem omega_factorial_le {n : ℕ} (hn : 0 < n) : n.primeFactors.card.factorial ≤ n := by
  let k := n.primeFactors.card
  let e := n.primeFactors.orderEmbOfFin rfl
  have he_ge_nat : ∀ m (hm : m < k), m + 1 ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h2 := (Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors rfl ⟨0, hm⟩)).two_le
      change 0 + 1 ≤ n.primeFactors.orderEmbOfFin rfl ⟨0, hm⟩
      omega
    | succ m ih =>
      intro hm
      have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := e.strictMono (by simp [Fin.lt_def])
      have := ih (by omega)
      omega
  have hfac_prod : ∀ m : ℕ, m.factorial = ∏ i : Fin m, (i.1 + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih, Nat.factorial_succ, mul_comm]
  have hprod_e : ∏ i : Fin k, e i = ∏ p ∈ n.primeFactors, p := by
    symm
    rw [← Finset.prod_image (s := Finset.univ) (f := fun x : ℕ => x) (g := fun i : Fin k => e i)
      (fun a _ b _ h => e.injective h)]
    congr 1
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hmem := Finset.range_orderEmbOfFin n.primeFactors rfl
      have : p ∈ Set.range e := by rw [hmem]; exact hp
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ rfl i
  calc k.factorial
      = ∏ i : Fin k, (i.1 + 1) := hfac_prod k
    _ ≤ ∏ i : Fin k, e i := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => he_ge_nat i.1 i.2)
    _ = ∏ p ∈ n.primeFactors, p := hprod_e
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- Elementary factorial domination: `M ^ k ≤ M ^ M * k!` for all `M, k : ℕ`. -/
theorem pow_le_pow_self_mul_factorial (M k : ℕ) : M ^ k ≤ M ^ M * k.factorial := by
  by_cases hk : k ≤ M
  · cases M with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; simp
    | succ M =>
      have h1 : (M + 1) ^ k ≤ (M + 1) ^ (M + 1) := Nat.pow_le_pow_right (by omega) hk
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k))
  · obtain ⟨d, rfl⟩ : ∃ d, k = M + d := ⟨k - M, by omega⟩
    clear hk
    induction d with
    | zero => exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos M)
    | succ d ih =>
      rw [show M + (d + 1) = (M + d) + 1 by omega, pow_succ, Nat.factorial_succ]
      calc M ^ (M + d) * M
          ≤ (M ^ M * (M + d).factorial) * M := Nat.mul_le_mul_right M ih
        _ ≤ (M ^ M * (M + d).factorial) * (M + d + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = M ^ M * ((M + d + 1) * (M + d).factorial) := by ring

/-- Subpolynomial bound on `B^ω(n)`: for any fixed base `B ≥ 1` and exponent `δ > 0`,
there exists a constant `K > 0` such that `B ^ ω(n) ≤ K * n ^ δ` for every `n > 0`. -/
theorem base_pow_omega_le_rpow {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → B ^ n.primeFactors.card ≤ K * (n : ℝ) ^ δ := by
  let M : ℕ := ⌈B ^ (1 / δ)⌉₊ + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hB_le : B ≤ (M : ℝ) ^ δ := by
    have h1 : B ^ (1 / δ) ≤ (M : ℝ) := by
      have := Nat.le_ceil (B ^ (1 / δ))
      dsimp only [M]; push_cast; linarith
    calc B = (B ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
  refine ⟨((M : ℝ) ^ M) ^ δ, by positivity, fun n hn => ?_⟩
  have hfac : (M ^ n.primeFactors.card : ℕ) ≤ M ^ M * n :=
    (pow_le_pow_self_mul_factorial M n.primeFactors.card).trans
      (Nat.mul_le_mul_left _ (omega_factorial_le hn))
  have hfacR : (M : ℝ) ^ n.primeFactors.card ≤ (M : ℝ) ^ M * (n : ℝ) := by
    exact_mod_cast hfac
  calc B ^ n.primeFactors.card
      ≤ ((M : ℝ) ^ δ) ^ n.primeFactors.card := pow_le_pow_left₀ (by linarith) hB_le _
    _ = ((M : ℝ) ^ n.primeFactors.card) ^ δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le,
          ← Real.rpow_mul hMpos.le, mul_comm]
    _ ≤ ((M : ℝ) ^ M * (n : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) hfacR hδ.le
    _ = ((M : ℝ) ^ M) ^ δ * (n : ℝ) ^ δ := Real.mul_rpow (by positivity) (Nat.cast_nonneg n)

/-- **Exact even-order Bonferroni lower bound**: for any finite set `H` and `k ≥ 1`,
`∑_{E ⊆ H, |E| < 2k} (-1)^|E| ≤ 1_{H = ∅}`. -/
theorem bonferroni_even_lower {α : Type*} [DecidableEq α] (H : Finset α) {k : ℕ} (hk : 1 ≤ k) :
    (∑ E ∈ H.powerset.filter (fun E => E.card < 2 * k), (-1 : ℝ) ^ E.card) ≤
      if H = ∅ then (1 : ℝ) else 0 := by
  have hfib : (∑ E ∈ H.powerset.filter (fun E => E.card < 2 * k), (-1 : ℝ) ^ E.card) =
      ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * ((H.card.choose j : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * k)) (g := Finset.card)
      (fun E hE => Finset.mem_range.mpr (Finset.mem_filter.mp hE).2)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hfilt : (H.powerset.filter (fun E => E.card < 2 * k)).filter (fun E => E.card = j) =
        H.powersetCard j := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      have hjlt := Finset.mem_range.mp hj
      exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨hsub, by omega⟩, hc⟩⟩
    rw [hfilt]
    calc ∑ E ∈ H.powersetCard j, (-1 : ℝ) ^ E.card
        = ∑ _E ∈ H.powersetCard j, (-1 : ℝ) ^ j :=
          Finset.sum_congr rfl fun E hE => by rw [(Finset.mem_powersetCard.mp hE).2]
      _ = (-1 : ℝ) ^ j * ((H.card.choose j : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
  rw [hfib]
  by_cases hH : H = ∅
  · subst hH
    rw [if_pos rfl, Finset.card_empty]
    have hsplit : ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ) =
        (-1 : ℝ) ^ 0 * ((Nat.choose 0 0 : ℕ) : ℝ) +
          ∑ j ∈ (Finset.range (2 * k)).erase 0, (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega))).symm
    rw [hsplit]
    have hrest : ∑ j ∈ (Finset.range (2 * k)).erase 0, (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hj).1
      simp [Nat.choose_zero_succ]
    rw [hrest]; simp
  · rw [if_neg hH]
    obtain ⟨n, hn⟩ : ∃ n, H.card = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hH))
    rw [hn]
    have halt : ∀ m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (((n + 1).choose j : ℕ) : ℝ) =
          (-1 : ℝ) ^ (m - 1) * ((n.choose (m - 1) : ℕ) : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ, ih (by omega)]
          simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
    rw [halt (2 * k) (by omega)]
    have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hodd]
    have hnn : (0 : ℝ) ≤ ((n.choose (2 * k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Elementary symmetric sum inequality:
`j! * ∑_{E ⊆ L, |E| = j} ∏_{x ∈ E} a x ≤ (∑_{x ∈ L} a x)^j` for nonnegative `a`. -/
theorem powersetCard_prod_sum_le {α : Type*} [DecidableEq α] (L : Finset α)
    (a : α → ℝ) (ha : ∀ x ∈ L, 0 ≤ a x) (j : ℕ) :
    (j.factorial : ℝ) * (∑ E ∈ L.powersetCard j, ∏ x ∈ E, a x) ≤ (∑ x ∈ L, a x) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hdouble : ((j + 1 : ℕ) : ℝ) * (∑ F ∈ L.powersetCard (j + 1), ∏ y ∈ F, a y) =
        ∑ E ∈ L.powersetCard j, ∑ x ∈ L \ E, ∏ y ∈ insert x E, a y := by
      have h1 : ((j + 1 : ℕ) : ℝ) * (∑ F ∈ L.powersetCard (j + 1), ∏ y ∈ F, a y) =
          ∑ F ∈ L.powersetCard (j + 1), ∑ _x ∈ F, ∏ y ∈ F, a y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hF).2]
      rw [h1, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hF, hxF⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hFL, hFcard⟩ := Finset.mem_powersetCard.mp hF
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hFL, ?_⟩,
          Finset.mem_sdiff.mpr ⟨hFL hxF, Finset.notMem_erase _ _⟩⟩
        rw [Finset.card_erase_of_mem hxF, hFcard]; omega
      · intro p hp q hq hpq
        have hx : p.2 = q.2 := congrArg Sigma.snd hpq
        have hE : p.1.erase p.2 = q.1.erase q.2 := congrArg Sigma.fst hpq
        have hpF := (Finset.mem_sigma.mp hp).2
        have hqF := (Finset.mem_sigma.mp hq).2
        have hF : p.1 = q.1 := by
          rw [← Finset.insert_erase hpF, ← Finset.insert_erase hqF, hE, hx]
        exact Sigma.ext hF (heq_of_eq hx)
      · intro q hq
        obtain ⟨hE, hx⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hEL, hEcard⟩ := Finset.mem_powersetCard.mp hE
        obtain ⟨hxL, hxE⟩ := Finset.mem_sdiff.mp hx
        refine ⟨⟨insert q.2 q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hxL, hEL⟩, ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hxE, hEcard]
        · exact Sigma.ext (Finset.erase_insert hxE) (heq_of_eq rfl)
      · intro p hp
        have hxF := (Finset.mem_sigma.mp hp).2
        rw [Finset.insert_erase hxF]
    have hle_full : ∑ E ∈ L.powersetCard j, ∑ x ∈ L \ E, ∏ y ∈ insert x E, a y ≤
        (∑ E ∈ L.powersetCard j, ∏ y ∈ E, a y) * (∑ x ∈ L, a x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun E hE => ?_
      rw [Finset.mul_sum]
      have hterm : ∑ x ∈ L \ E, ∏ y ∈ insert x E, a y =
          ∑ x ∈ L \ E, (∏ y ∈ E, a y) * a x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.prod_insert (Finset.mem_sdiff.mp hx).2, mul_comm]
      rw [hterm]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hxL _ => ?_
      have hEL := (Finset.mem_powersetCard.mp hE).1
      exact mul_nonneg (Finset.prod_nonneg fun y hy => ha y (hEL hy)) (ha x hxL)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((j + 1 : ℕ) : ℝ), mul_assoc, hdouble, pow_succ]
    have hfac_nn : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    have hsum_nn : 0 ≤ ∑ x ∈ L, a x := Finset.sum_nonneg ha
    calc (j.factorial : ℝ) * (∑ E ∈ L.powersetCard j, ∑ x ∈ L \ E, ∏ y ∈ insert x E, a y)
        ≤ (j.factorial : ℝ) * ((∑ E ∈ L.powersetCard j, ∏ y ∈ E, a y) * (∑ x ∈ L, a x)) :=
          mul_le_mul_of_nonneg_left hle_full hfac_nn
      _ = ((j.factorial : ℝ) * (∑ E ∈ L.powersetCard j, ∏ y ∈ E, a y)) * (∑ x ∈ L, a x) := by ring
      _ ≤ (∑ x ∈ L, a x) ^ j * (∑ x ∈ L, a x) := mul_le_mul_of_nonneg_right ih hsum_nn

/-- Exponential Bonferroni tail bound for `∏_{x ∈ L} (1 - a x)`:
for any nonnegative `a` on `L`, `S = ∑_{x ∈ L} a x`, and `m ≥ 1`,
`|(∏_{x ∈ L} (1 - a x)) - ∑_{E ⊆ L, |E| < m} (-1)^|E| ∏_{x ∈ E} a x| ≤ (e S / m)^m * e^S`. -/
theorem prod_one_sub_bonferroni_tail {α : Type*} [DecidableEq α] (L : Finset α)
    (a : α → ℝ) (ha : ∀ x ∈ L, 0 ≤ a x) {m : ℕ} (hm : 1 ≤ m) :
    |(∏ x ∈ L, (1 - a x)) -
        ∑ E ∈ L.powerset.filter (fun E => E.card < m), (-1 : ℝ) ^ E.card * ∏ x ∈ E, a x| ≤
      (Real.exp 1 * (∑ x ∈ L, a x) / (m : ℝ)) ^ m * Real.exp (∑ x ∈ L, a x) := by
  set S : ℝ := ∑ x ∈ L, a x
  have hS_nn : 0 ≤ S := Finset.sum_nonneg ha
  have hprod_exp : (∏ x ∈ L, (1 - a x)) =
      ∑ E ∈ L.powerset, (-1 : ℝ) ^ E.card * ∏ x ∈ E, a x := by
    have h1 : ∀ x ∈ L, 1 - a x = 1 + (-a x) := fun x _ => sub_eq_add_neg 1 (a x)
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.prod_neg]
  rw [hprod_exp, ← Finset.sum_filter_add_sum_filter_not L.powerset (fun E => E.card < m),
    add_sub_cancel_left]
  -- Bound absolute value of tail ∑_{|E| ≥ m} (-1)^|E| ∏ a x by ∑_{j ∈ Icc m L.card} S^j / j!
  have htail_le : |∑ E ∈ L.powerset.filter (fun E => ¬ E.card < m),
        (-1 : ℝ) ^ E.card * ∏ x ∈ E, a x| ≤
      ∑ j ∈ Finset.Icc m L.card, S ^ j / (j.factorial : ℝ) := by
    have h1 : |∑ E ∈ L.powerset.filter (fun E => ¬ E.card < m),
          (-1 : ℝ) ^ E.card * ∏ x ∈ E, a x| ≤
        ∑ E ∈ L.powerset.filter (fun E => ¬ E.card < m), ∏ x ∈ E, a x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
      have hEL := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Finset.prod_nonneg fun x hx => ha x (hEL hx))]
    have hfib : (∑ E ∈ L.powerset.filter (fun E => ¬ E.card < m), ∏ x ∈ E, a x) =
        ∑ j ∈ Finset.Icc m L.card, ∑ E ∈ L.powersetCard j, ∏ x ∈ E, a x := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc m L.card) (g := Finset.card)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hfilt : (L.powerset.filter (fun E => ¬ E.card < m)).filter (fun E => E.card = j) =
            L.powersetCard j := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          have hjm := (Finset.mem_Icc.mp hj).1
          exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨hsub, by omega⟩, hc⟩⟩
        rw [hfilt]
      · intro E hE
        obtain ⟨hEL, hge⟩ := Finset.mem_filter.mp hE
        exact Finset.mem_Icc.mpr ⟨by omega, Finset.card_le_card (Finset.mem_powerset.mp hEL)⟩
    refine h1.trans (hfib.le.trans (Finset.sum_le_sum fun j _ => ?_))
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    rw [le_div_iff₀ hfac_pos, mul_comm]
    exact powersetCard_prod_sum_le L a ha j
  -- Bound ∑_{j ∈ Icc m L.card} S^j / j! ≤ (S^m / m!) * exp S
  have hsum_exp : ∑ j ∈ Finset.Icc m L.card, S ^ j / (j.factorial : ℝ) ≤
      (S ^ m / (m.factorial : ℝ)) * Real.exp S := by
    have hterm : ∀ j ∈ Finset.Icc m L.card,
        S ^ j / (j.factorial : ℝ) ≤ (S ^ m / (m.factorial : ℝ)) * (S ^ (j - m) / ((j - m).factorial : ℝ)) := by
      intro j hj
      have hjm : m ≤ j := (Finset.mem_Icc.mp hj).1
      have hfac_le : m.factorial * (j - m).factorial ≤ j.factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial hjm
        have hpos : 1 ≤ j.choose m := Nat.choose_pos hjm
        calc m.factorial * (j - m).factorial
            = 1 * (m.factorial * (j - m).factorial) := (one_mul _).symm
          _ ≤ j.choose m * (m.factorial * (j - m).factorial) := Nat.mul_le_mul_right _ hpos
          _ = j.choose m * m.factorial * (j - m).factorial := by ring
          _ = j.factorial := hch
      have hfacR : (m.factorial : ℝ) * ((j - m).factorial : ℝ) ≤ (j.factorial : ℝ) := by
        exact_mod_cast hfac_le
      have hpow : S ^ j = S ^ m * S ^ (j - m) := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      rw [hpow, div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfacR
    have h1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ j ∈ Finset.Icc m L.card, S ^ (j - m) / ((j - m).factorial : ℝ) ≤ Real.exp S := by
      have hinj : Set.InjOn (fun j => j - m) (Finset.Icc m L.card : Set ℕ) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_Icc.mp ha).1
        have hb' := (Finset.mem_Icc.mp hb).1
        dsimp only at hab
        omega
      rw [← Finset.sum_image (f := fun r : ℕ => S ^ r / (r.factorial : ℝ)) hinj]
      have hexp : ∑' r : ℕ, S ^ r / (r.factorial : ℝ) = Real.exp S := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [← hexp]
      exact (Real.summable_pow_div_factorial S).sum_le_tsum _ (fun r _ => by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Finally bound 1 / m! ≤ (e / m)^m
  have hstirl : S ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * S / (m : ℝ)) ^ m := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hterm_exp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
      have hexp : ∑' k : ℕ, (m : ℝ) ^ k / (k.factorial : ℝ) = Real.exp (m : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [← hexp]
      exact (Real.summable_pow_div_factorial (m : ℝ)).le_tsum m (fun k _ => by positivity)
    have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_pow] at hterm_exp
    have hinv : 1 / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
      rw [div_pow, div_le_div_iff₀ hfac_pos (by positivity)]
      have := (div_le_iff₀ hfac_pos).mp hterm_exp
      linarith
    calc S ^ m / (m.factorial : ℝ)
        = S ^ m * (1 / (m.factorial : ℝ)) := by ring
      _ ≤ S ^ m * (Real.exp 1 / (m : ℝ)) ^ m := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (Real.exp 1 * S / (m : ℝ)) ^ m := by rw [← mul_pow]; congr 1; ring
  exact (htail_le.trans hsum_exp).trans (mul_le_mul_of_nonneg_right hstirl (Real.exp_pos S).le)

/-- Helper: `D / φ(D) = ∏_{ℓ ∈ D.primeFactors} ℓ / (ℓ - 1)` for `0 < D`. -/
theorem nat_div_totient_eq_prod {D : ℕ} (hD : 0 < D) :
    (D : ℝ) / (D.totient : ℝ) = ∏ ℓ ∈ D.primeFactors, ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) := by
  have hq : (D.totient : ℚ) = (D : ℚ) * ∏ p ∈ D.primeFactors, (1 - (1 : ℚ) / (p : ℚ)) := by
    simpa [one_sub_div] using Nat.totient_eq_mul_prod_factors D
  have hR : (D.totient : ℝ) = (D : ℝ) * ∏ p ∈ D.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have := congrArg (Rat.cast (K := ℝ)) hq; simpa using this
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [hR, div_mul_eq_div_div, div_self hDpos.ne', one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

/-- Helper: for any finite set `S` of primes, `∏_{ℓ ∈ S} ℓ / (ℓ - 1) ≤ |S| + 1`. -/
theorem prod_prime_div_pred_le (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ≤ (S.card : ℝ) + 1 := by
  let k := S.card
  let e := S.orderEmbOfFin rfl
  have he_ge_nat : ∀ m (hm : m < k), m + 2 ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact (hS _ (Finset.orderEmbOfFin_mem _ rfl ⟨0, hm⟩)).two_le
    | succ m ih =>
      intro hm
      have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := e.strictMono (by simp [Fin.lt_def])
      have := ih (by omega)
      omega
  have hprod_e : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
    rw [← Finset.prod_image (s := Finset.univ) (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
      (g := fun i : Fin k => e i) (fun a _ b _ h => e.injective h)]
    congr 1
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hmem := Finset.range_orderEmbOfFin S rfl
      have : p ∈ Set.range e := by rw [hmem]; exact hp
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ rfl i
  rw [hprod_e]
  have hle_tel : ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) ≤
      ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := by
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · have h2 : (2 : ℝ) ≤ (e i : ℝ) := by
        have h := he_ge_nat i.1 i.2
        rw [Fin.eta] at h
        exact_mod_cast (by omega : 2 ≤ e i)
      exact div_nonneg (by linarith) (by linarith)
    · have hge : ((i.1 : ℝ) + 2) ≤ (e i : ℝ) := by
        have h := he_ge_nat i.1 i.2
        rw [Fin.eta] at h
        exact_mod_cast h
      have h1 : (0 : ℝ) < (e i : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
      have h2 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  have htel : ∀ m : ℕ, ∏ i : Fin m, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) = (m : ℝ) + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      push_cast; ring
  exact hle_tel.trans_eq (htel k)

private lemma prod_primes_dvd_of_forall {E : Finset ℕ} (hE : ∀ ℓ ∈ E, ℓ.Prime)
    {n : ℕ} (h : ∀ ℓ ∈ E, ℓ ∣ n) : (∏ ℓ ∈ E, ℓ) ∣ n := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hE p (Finset.mem_insert_self p s)
    have hs : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hE ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.coprime_prod_right_iff.mpr fun ℓ hℓ =>
        (Nat.coprime_primes hp (hs ℓ hℓ)).mpr (fun heq => hps (heq ▸ hℓ))
    rw [Finset.prod_insert hps]
    exact hcop.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self p s))
      (ih hs (fun ℓ hℓ => h ℓ (Finset.mem_insert_of_mem hℓ)))

private lemma totient_prod_primes {E : Finset ℕ} (hE : ∀ ℓ ∈ E, ℓ.Prime) :
    (∏ ℓ ∈ E, ℓ).totient = ∏ ℓ ∈ E, (ℓ - 1) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hE p (Finset.mem_insert_self p s)
    have hs : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hE ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.coprime_prod_right_iff.mpr fun ℓ hℓ =>
        (Nat.coprime_primes hp (hs ℓ hℓ)).mpr (fun heq => hps (heq ▸ hℓ))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

private lemma choose_le_pow_self (n j : ℕ) : n.choose j ≤ n ^ j := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n j)

/-- Inner factor lower bound for `presieve_progression_lower`:
for `w ≥ max 4 (16/ε)`, `D ≤ w`, `30 ∣ D`, `k = ⌈10 (log w + 1)⌉₊`, every `u` satisfies
`P_w * ∑_{E ⊆ L_w(u), |E| < 2k} (-1)^|E| ∏_{ℓ ∈ E} 1/(ℓ - 1) ≥ (3/4 - ε/4) (D / φ(D))`. -/
private lemma presieve_inner_factor_lower
    {D : ℕ} (hD : 0 < D) (h30D : 30 ∣ D) {w ε : ℝ} (hε : 0 < ε) (hw4 : 4 ≤ w)
    (hw16 : 16 / ε ≤ w) (hD_le_w : (D : ℝ) ≤ w) (u : ℕ) :
    let S_w : Finset ℕ := (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime
    let L_w : Finset ℕ := S_w.filter (fun ℓ => ¬ ℓ ∣ D)
    let P_w : ℝ := ∏ ℓ ∈ S_w, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))
    let k : ℕ := ⌈10 * (Real.log w + 1)⌉₊
    (3 / 4 - ε / 4) * ((D : ℝ) / (D.totient : ℝ)) ≤
      P_w * ∑ E ∈ (L_w.filter (fun ℓ => ¬ ℓ ∣ u)).powerset.filter (fun E => E.card < 2 * k),
        (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
  intro S_w L_w P_w k
  have hPw_pos : 0 < P_w := Finset.prod_pos fun ℓ hℓ => by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2.two_le
    exact div_pos (by linarith) (by linarith)
  have hPw_le : P_w ≤ w + 1 := by
    have h1 := prod_prime_div_pred_le S_w (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    have hcard' : S_w.card ≤ ⌊w⌋₊ := by
      have hsub : S_w ⊆ Finset.Icc 1 ⌊w⌋₊ := fun ℓ hℓ =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hℓ).2.pos,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1)⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
    linarith [show (S_w.card : ℝ) ≤ (⌊w⌋₊ : ℝ) by exact_mod_cast hcard']
  have hLw_ge5 : ∀ ℓ ∈ L_w, 5 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨hSw, hnd⟩ := Finset.mem_filter.mp hℓ
    have hpr := (Finset.mem_filter.mp hSw).2
    have hne2 : ℓ ≠ 2 := fun h => hnd (h ▸ (by decide : 2 ∣ 30).trans h30D)
    have hne3 : ℓ ≠ 3 := fun h => hnd (h ▸ (by decide : 3 ∣ 30).trans h30D)
    have := hpr.two_le
    by_contra hlt
    have h4 : ℓ = 4 := by omega
    subst h4
    exact absurd hpr (by decide)
  have hk1 : 1 ≤ k := by
    have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
    have : (1 : ℝ) ≤ 10 * (Real.log w + 1) := by linarith
    have hkR : (1 : ℝ) ≤ (k : ℝ) := this.trans (Nat.le_ceil _)
    exact_mod_cast hkR
  set Lu : Finset ℕ := L_w.filter (fun ℓ => ¬ ℓ ∣ u)
  have ha_nn : ∀ ℓ ∈ Lu, 0 ≤ (1 : ℝ) / ((ℓ : ℝ) - 1) := fun ℓ hℓ => by
    have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hLw_ge5 ℓ (Finset.mem_filter.mp hℓ).1
    exact div_nonneg zero_le_one (by linarith)
  have htail := prod_one_sub_bonferroni_tail Lu (fun ℓ => (1 : ℝ) / ((ℓ : ℝ) - 1)) ha_nn (by omega : 1 ≤ 2 * k)
  set Su : ℝ := ∑ ℓ ∈ Lu, (1 : ℝ) / ((ℓ : ℝ) - 1)
  have hSu_le : Su ≤ Real.log w + 1 := by
    have hinj : Set.InjOn (fun ℓ => ℓ - 1) (Lu : Set ℕ) := by
      intro a ha b hb hab
      have ha5 := hLw_ge5 a (Finset.mem_filter.mp ha).1
      have hb5 := hLw_ge5 b (Finset.mem_filter.mp hb).1
      dsimp only at hab; omega
    let Im : Finset ℕ := Lu.image (fun ℓ => ℓ - 1)
    have himg_sub : Im ⊆ Finset.Icc 1 ⌊w⌋₊ := by
      intro m hm
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hm
      have hℓ5 := hLw_ge5 ℓ (Finset.mem_filter.mp hℓ).1
      have hℓr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 : Su = ∑ m ∈ Im, (1 : ℝ) / (m : ℝ) := by
      dsimp only [Im]
      rw [Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have h5 := hLw_ge5 ℓ (Finset.mem_filter.mp hℓ).1
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    have hfl_pos : 1 ≤ ⌊w⌋₊ := Nat.le_floor (by norm_num; linarith)
    calc Su = ∑ m ∈ Im, (1 : ℝ) / (m : ℝ) := h1
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊w⌋₊, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
      _ ≤ Real.log (⌊w⌋₊ : ℝ) + 1 := harmonic_sum_le_log_add_one ⌊w⌋₊ hfl_pos
      _ ≤ Real.log w + 1 := by
          have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
          linarith [Real.log_le_log (Nat.cast_pos.mpr hfl_pos) hfl]
  have htail_small : P_w * ((Real.exp 1 * Su / ((2 * k : ℕ) : ℝ)) ^ (2 * k) * Real.exp Su) ≤
      ε / 4 := by
    have h2k_ge : 20 * (Real.log w + 1) ≤ ((2 * k : ℕ) : ℝ) := by
      have hk_ge : 10 * (Real.log w + 1) ≤ (k : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have hbase_le : Real.exp 1 * Su / ((2 * k : ℕ) : ℝ) ≤ Real.exp (-1) := by
      have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
      have he2 : Real.exp 1 * Real.exp 1 ≤ 20 := by
        have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hepos : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      rw [div_le_iff₀ h2k_pos, Real.exp_neg]
      have h1 : Real.exp 1 * Su ≤ Real.exp 1 * (Real.log w + 1) :=
        mul_le_mul_of_nonneg_left hSu_le (Real.exp_pos 1).le
      have h2 : Real.exp 1 * (Real.log w + 1) ≤ (Real.exp 1)⁻¹ * (20 * (Real.log w + 1)) := by
        have hlw_nn : 0 ≤ Real.log w + 1 := by linarith [Real.log_pos (by linarith : 1 < w)]
        rw [← mul_assoc, ← div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.exp_pos 1)).mpr he2) hlw_nn
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h2k_ge (by positivity))
    have hpow_le : (Real.exp 1 * Su / ((2 * k : ℕ) : ℝ)) ^ (2 * k) * Real.exp Su ≤ w ^ (-19 : ℝ) := by
      have h1 : (Real.exp 1 * Su / ((2 * k : ℕ) : ℝ)) ^ (2 * k) ≤ (Real.exp (-1)) ^ (2 * k) :=
        pow_le_pow_left₀ (by have : 0 ≤ Su := Finset.sum_nonneg ha_nn; positivity) hbase_le _
      have h2 : (Real.exp (-1)) ^ (2 * k) * Real.exp Su = Real.exp (Su - ((2 * k : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have h3 : Su - ((2 * k : ℕ) : ℝ) ≤ -19 * Real.log w := by linarith
      have h4 : Real.exp (-19 * Real.log w) = w ^ (-19 : ℝ) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < w)]; congr 1; ring
      calc (Real.exp 1 * Su / ((2 * k : ℕ) : ℝ)) ^ (2 * k) * Real.exp Su
          ≤ (Real.exp (-1)) ^ (2 * k) * Real.exp Su :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos Su).le
        _ = Real.exp (Su - ((2 * k : ℕ) : ℝ)) := h2
        _ ≤ Real.exp (-19 * Real.log w) := Real.exp_le_exp.mpr h3
        _ = w ^ (-19 : ℝ) := h4
    have hPw_w : P_w * w ^ (-19 : ℝ) ≤ (2 : ℝ) / w := by
      have h1 : P_w ≤ 2 * w := by linarith
      have h2 : (2 * w) * w ^ (-19 : ℝ) = 2 * w ^ (-18 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_one_add' (by linarith : 0 ≤ w) (by norm_num)]
        norm_num
      have h3 : w ^ (-18 : ℝ) ≤ w ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_neg_one] at h3
      calc P_w * w ^ (-19 : ℝ) ≤ (2 * w) * w ^ (-19 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * w ^ (-18 : ℝ) := h2
        _ ≤ 2 * w⁻¹ := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 2 / w := (div_eq_mul_inv 2 w).symm
    have h2w : 2 / w ≤ ε / 4 := by
      rw [div_le_iff₀ hε] at hw16
      rw [div_le_div_iff₀ (by linarith : 0 < w) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left hpow_le hPw_pos.le).trans (hPw_w.trans h2w)
  have hprod_ge : (3 / 4 : ℝ) * ((D : ℝ) / (D.totient : ℝ)) ≤
      P_w * ∏ ℓ ∈ Lu, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) := by
    have hD_sub : D.primeFactors ⊆ S_w := fun ℓ hℓ => by
      have hpr := Nat.prime_of_mem_primeFactors hℓ
      have hle : ℓ ≤ D := Nat.le_of_dvd hD (Nat.dvd_of_mem_primeFactors hℓ)
      have hle_fl : ℓ ≤ ⌊w⌋₊ := Nat.le_floor ((Nat.cast_le.mpr hle).trans hD_le_w)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    have hSw_split : S_w = D.primeFactors ∪ L_w := by
      ext ℓ; simp only [L_w, Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · intro hℓ
        by_cases hd : ℓ ∣ D
        · exact Or.inl ⟨(Finset.mem_filter.mp hℓ).2, hd, hD.ne'⟩
        · exact Or.inr ⟨hℓ, hd⟩
      · rintro (h | h)
        · exact hD_sub (Nat.mem_primeFactors.mpr h)
        · exact h.1
    have hdisj1 : Disjoint D.primeFactors L_w := Finset.disjoint_left.mpr fun ℓ h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Nat.dvd_of_mem_primeFactors h1)
    have hLw_split : L_w = L_w.filter (fun ℓ => ℓ ∣ u) ∪ Lu := by
      ext ℓ; simp only [Lu, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj2 : Disjoint (L_w.filter (fun ℓ => ℓ ∣ u)) Lu :=
      Finset.disjoint_left.mpr fun ℓ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hPw_fac : P_w = ((D : ℝ) / (D.totient : ℝ)) *
        (∏ ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ u), ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) *
        (∏ ℓ ∈ Lu, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) := by
      dsimp only [P_w]
      conv_lhs => rw [hSw_split, Finset.prod_union hdisj1, ← nat_div_totient_eq_prod hD,
        hLw_split, Finset.prod_union hdisj2]
      ring
    have hmid_ge1 : (1 : ℝ) ≤ ∏ ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ u), ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) := by
      calc (1 : ℝ) = ∏ _ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ u), (1 : ℝ) := by simp
        _ ≤ ∏ ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ u), ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) fun ℓ hℓ => by
              have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hLw_ge5 ℓ (Finset.mem_filter.mp hℓ).1
              exact (one_le_div (by linarith)).mpr (by linarith)
    have hLu_ge : (3 / 4 : ℝ) ≤
        (∏ ℓ ∈ Lu, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) * (∏ ℓ ∈ Lu, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1))) := by
      rw [← Finset.prod_mul_distrib]
      exact prod_prime_presieve_ge Lu fun ℓ hℓ => hLw_ge5 ℓ (Finset.mem_filter.mp hℓ).1
    rw [hPw_fac, mul_assoc]
    have hDrat_nn : (0 : ℝ) ≤ (D : ℝ) / (D.totient : ℝ) := by positivity
    calc (3 / 4 : ℝ) * ((D : ℝ) / (D.totient : ℝ))
        = ((D : ℝ) / (D.totient : ℝ)) * (1 * (3 / 4 : ℝ)) := by ring
      _ ≤ ((D : ℝ) / (D.totient : ℝ)) *
            ((∏ ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ u), ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) *
              ((∏ ℓ ∈ Lu, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) *
                (∏ ℓ ∈ Lu, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hmid_ge1 hLu_ge (by norm_num) (by linarith)) hDrat_nn
      _ = ((D : ℝ) / (D.totient : ℝ) *
            ∏ ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ u), ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) *
            ((∏ ℓ ∈ Lu, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) *
              (∏ ℓ ∈ Lu, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)))) := by ring
  have hD_ge_tot : (1 : ℝ) ≤ (D : ℝ) / (D.totient : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD))).mpr (Nat.cast_le.mpr (Nat.totient_le D))
  have hsub_le : (∏ ℓ ∈ Lu, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1))) -
      (Real.exp 1 * Su / ((2 * k : ℕ) : ℝ)) ^ (2 * k) * Real.exp Su ≤
      ∑ E ∈ Lu.powerset.filter (fun E => E.card < 2 * k),
        (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
    linarith [(abs_le.mp htail).2]
  have hmul := mul_le_mul_of_nonneg_left hsub_le hPw_pos.le
  rw [mul_sub] at hmul
  nlinarith

/-- Single-subset eq. (3.5) step for `presieve_progression_lower`:
maps `u ≡ a [MOD D] ∧ ∀ ℓ ∈ E, ℓ ∣ g u + 1` to one reduced progression `c_E mod D * e`. -/
private lemma presieve_subset_ap_step
    (win : SmoothWindow) {α Cap x w : ℝ} {g D a k : ℕ}
    (hg : 0 < g) (hD : 0 < D) (h30D : 30 ∣ D) (hgD : g.primeFactors ⊆ D.primeFactors)
    (hcop_a : Nat.Coprime a D) (hw4 : 4 ≤ w) (hCap : 0 < Cap) (hxpos : 0 < x)
    (h_w_pow_le : (D : ℝ) * (w + 2) ^ (4 * k + 3) ≤ x ^ (1 / 10 : ℝ))
    (hap_all : ∀ m c : ℕ, 2 ≤ m → ((m : ℝ) ≤ x ^ (1 / 10 : ℝ)) → Nat.Coprime c m →
      |(∑ u ∈ Finset.range (⌊x / g⌋₊ + 1), if u ≡ c [MOD m] then smoothWeight win α x g u else 0) -
        (1 / (m.totient : ℝ)) *
          (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1), if Nat.Coprime u m then smoothWeight win α x g u else 0)| ≤
        Cap * x ^ (2 / 3 : ℝ) * (m : ℝ))
    {E : Finset ℕ}
    (hE_Lw : E ⊆ ((Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => ¬ ℓ ∣ D))
    (hEcard : E.card < 2 * k) :
    let N : Finset ℕ := Finset.range (⌊x / g⌋₊ + 1)
    |(∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) -
      (1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
        (∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then smoothWeight win α x g u else 0)| ≤
      Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k)) := by
  intro N
  set e : ℕ := ∏ ℓ ∈ E, ℓ
  have hE_pr : ∀ ℓ ∈ E, ℓ.Prime := fun ℓ hℓ => (Finset.mem_filter.mp (Finset.mem_filter.mp (hE_Lw hℓ)).1).2
  have hE_ndD : ∀ ℓ ∈ E, ¬ ℓ ∣ D := fun ℓ hℓ => (Finset.mem_filter.mp (hE_Lw hℓ)).2
  have he_pos : 0 < e := Finset.prod_pos fun ℓ hℓ => (hE_pr ℓ hℓ).pos
  have hcop_eD : Nat.Coprime e D := Nat.coprime_prod_left_iff.mpr fun ℓ hℓ =>
    (hE_pr ℓ hℓ).coprime_iff_not_dvd.mpr (hE_ndD ℓ hℓ)
  have hcop_eg : Nat.Coprime e g := Nat.coprime_prod_left_iff.mpr fun ℓ hℓ =>
    (hE_pr ℓ hℓ).coprime_iff_not_dvd.mpr fun hd =>
      hE_ndD ℓ hℓ (Nat.dvd_of_mem_primeFactors (hgD (Nat.mem_primeFactors.mpr ⟨hE_pr ℓ hℓ, hd, hg.ne'⟩)))
  haveI : NeZero e := ⟨he_pos.ne'⟩
  have hg_unit : IsUnit (g : ZMod e) := (ZMod.isUnit_iff_coprime g e).mpr hcop_eg.symm
  let b_e : ℕ := (-(g : ZMod e)⁻¹).val
  have hgb_e : e ∣ g * b_e + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_neg, ZMod.mul_inv_of_unit _ hg_unit, neg_add_cancel]
  let c_E : ℕ := (Nat.chineseRemainder hcop_eD.symm a b_e).val
  have hc_D : c_E ≡ a [MOD D] := (Nat.chineseRemainder hcop_eD.symm a b_e).property.1
  have hc_e : c_E ≡ b_e [MOD e] := (Nat.chineseRemainder hcop_eD.symm a b_e).property.2
  have hcop_cD : Nat.Coprime c_E D := by
    rw [Nat.Coprime, hc_D.gcd_eq]; exact hcop_a
  have hcop_ce : Nat.Coprime c_E e := by
    have hdvd : e ∣ g * c_E + 1 :=
      (((hc_e.mul_left g).add_right 1).dvd_iff (dvd_refl e)).mpr hgb_e
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
    have h1 : p ∣ g * c_E + 1 := hp2.trans hdvd
    have h2 : p ∣ g * c_E := hp1.trans (dvd_mul_left c_E g)
    exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hcop_cDe : Nat.Coprime c_E (D * e) := Nat.coprime_mul_iff_right.mpr ⟨hcop_cD, hcop_ce⟩
  have hiff_prog : ∀ u : ℕ, (u ≡ a [MOD D] ∧ ∀ ℓ ∈ E, ℓ ∣ g * u + 1) ↔ u ≡ c_E [MOD D * e] := by
    intro u
    have hprod_dvd : (∀ ℓ ∈ E, ℓ ∣ g * u + 1) ↔ e ∣ g * u + 1 :=
      ⟨prod_primes_dvd_of_forall hE_pr, fun hd ℓ hℓ => (Finset.dvd_prod_of_mem id hℓ).trans hd⟩
    have he_iff : e ∣ g * u + 1 ↔ u ≡ b_e [MOD e] := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      constructor
      · intro h
        have h1 : (g : ZMod e) * (u : ZMod e) = -1 := eq_neg_of_add_eq_zero_left h
        calc (u : ZMod e) = (g : ZMod e)⁻¹ * ((g : ZMod e) * (u : ZMod e)) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hg_unit, one_mul]
          _ = -(g : ZMod e)⁻¹ := by rw [h1, mul_neg, mul_one]
      · intro h
        rw [h, mul_neg, ZMod.mul_inv_of_unit _ hg_unit, neg_add_cancel]
    rw [hprod_dvd, he_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_eD.symm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans hc_D.symm, h2.trans hc_e.symm⟩,
      fun ⟨h1, h2⟩ => ⟨h1.trans hc_D, h2.trans hc_e⟩⟩
  have htot_De : ((D * e).totient : ℝ) = (D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1) := by
    rw [Nat.totient_mul hcop_eD.symm, totient_prod_primes hE_pr, Nat.cast_mul, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have := (hE_pr ℓ hℓ).two_le
    simpa using Nat.cast_sub (by omega : 1 ≤ ℓ)
  have hiff_cop : ∀ u : ℕ, Nat.Coprime u (D * e) ↔ Nat.Coprime u D ∧ ∀ ℓ ∈ E, ¬ ℓ ∣ u := by
    intro u
    rw [Nat.coprime_mul_iff_right]
    refine and_congr_right fun _ => ?_
    rw [Nat.coprime_prod_right_iff]
    refine forall₂_congr fun ℓ hℓ => ?_
    rw [Nat.coprime_comm, (hE_pr ℓ hℓ).coprime_iff_not_dvd]
  have he_le : (e : ℝ) ≤ w ^ (2 * k) := by
    have h1 : (e : ℝ) ≤ w ^ E.card := by
      dsimp only [e]; rw [Nat.cast_prod]
      calc ∏ ℓ ∈ E, (ℓ : ℝ) ≤ ∏ _ℓ ∈ E, w := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
            fun ℓ hℓ => by
              have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hE_Lw hℓ)).1).1
              have hle : ℓ ≤ ⌊w⌋₊ := by omega
              exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
        _ = w ^ E.card := by simp
    exact h1.trans (pow_le_pow_right₀ (by linarith) hEcard.le)
  have hDe_le : ((D * e : ℕ) : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
    rw [Nat.cast_mul]
    calc (D : ℝ) * (e : ℝ) ≤ (D : ℝ) * w ^ (2 * k) := mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg D)
      _ ≤ (D : ℝ) * (w + 2) ^ (4 * k + 3) := by
          have h1 : w ^ (2 * k) ≤ (w + 2) ^ (2 * k) := pow_le_pow_left₀ (by linarith) (by linarith) _
          have h2 : (w + 2) ^ (2 * k) ≤ (w + 2) ^ (4 * k + 3) := pow_le_pow_right₀ (by linarith) (by omega)
          exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg D)
      _ ≤ x ^ (1 / 10 : ℝ) := h_w_pow_le
  have hDe2 : 2 ≤ D * e := by
    have hD30 : 30 ≤ D := Nat.le_of_dvd hD h30D
    have := Nat.mul_le_mul hD30 he_pos
    omega
  have hap := hap_all (D * e) c_E hDe2 hDe_le hcop_cDe
  have hsum1 : (∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) =
      ∑ u ∈ N, if u ≡ c_E [MOD D * e] then smoothWeight win α x g u else 0 :=
    Finset.sum_congr rfl fun u _ => by simp only [hiff_prog u]
  have hsum2 : (∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then smoothWeight win α x g u else 0) =
      ∑ u ∈ N, if Nat.Coprime u (D * e) then smoothWeight win α x g u else 0 :=
    Finset.sum_congr rfl fun u _ => by simp only [hiff_cop u]
  rw [hsum1, hsum2, ← htot_De]
  refine hap.trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg D)) (by positivity)

private lemma presieve_swap_main (N L_w : Finset ℕ) (D k : ℕ) (P_w : ℝ) (W : ℕ → ℝ) :
    let E_tr : Finset (Finset ℕ) := L_w.powerset.filter (fun E => E.card < 2 * k)
    P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
      ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
        ∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then W u else 0)) =
    (1 / (D.totient : ℝ)) * ∑ u ∈ N, if Nat.Coprime u D then
      W u * (P_w * ∑ E ∈ (L_w.filter (fun ℓ => ¬ ℓ ∣ u)).powerset.filter (fun E => E.card < 2 * k),
        (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1)) else 0 := by
  intro E_tr
  have hlhs : P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
        ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
          ∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then W u else 0)) =
      ∑ u ∈ N, ∑ E ∈ E_tr, P_w * ((-1 : ℝ) ^ E.card *
        ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
          if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then W u else 0)) := by
    rw [Finset.mul_sum]
    calc _ = ∑ E ∈ E_tr, ∑ u ∈ N, P_w * ((-1 : ℝ) ^ E.card *
            ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
              if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then W u else 0)) :=
          Finset.sum_congr rfl fun E _ => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hcop : Nat.Coprime u D
  · rw [if_pos hcop]
    have h1 : (∑ E ∈ E_tr, P_w * ((-1 : ℝ) ^ E.card *
          ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
            if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then W u else 0))) =
        (1 / (D.totient : ℝ)) * (W u * (P_w *
          ∑ E ∈ E_tr.filter (fun E => ∀ ℓ ∈ E, ¬ ℓ ∣ u),
            (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := E_tr)]
      refine Finset.sum_congr rfl fun E _ => ?_
      by_cases hnd : ∀ ℓ ∈ E, ¬ ℓ ∣ u
      · rw [if_pos ⟨hcop, hnd⟩, if_pos hnd, Finset.prod_div_distrib, Finset.prod_const_one]
        ring
      · rw [if_neg (fun h => hnd h.2), if_neg hnd]; ring
    rw [h1]
    congr 3
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [E_tr, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨⟨hsub, hlt⟩, hall⟩ => ⟨fun ℓ hℓ => Finset.mem_filter.mpr ⟨hsub hℓ, hall ℓ hℓ⟩, hlt⟩,
      fun ⟨hsub, hlt⟩ => ⟨⟨fun ℓ hℓ => (Finset.mem_filter.mp (hsub hℓ)).1, hlt⟩,
        fun ℓ hℓ => (Finset.mem_filter.mp (hsub hℓ)).2⟩⟩
  · rw [if_neg hcop, mul_zero]
    refine Finset.sum_eq_zero fun E _ => by simp [hcop]

private lemma presieve_w_pow_bound {R₁ B₁ x : ℝ} {D : ℕ}
    (hR₁ : 0 < R₁) (hB₁_pos : 0 < B₁) (hD : 0 < D) (hxpos : 0 < x)
    (hlogx_10 : 10 ≤ Real.log x) (hlogx_e : Real.exp 1 ≤ Real.log x)
    (hD_bd : (D : ℝ) ≤ (Real.log x) ^ R₁)
    (hw4 : 4 ≤ (Real.log x) ^ B₁)
    (hlogx_big : (1000 * (R₁ + (40 * B₁ + 10) * (2 * B₁ + 1))) ^ 2 ≤ Real.log x) :
    let w : ℝ := (Real.log x) ^ B₁
    let k : ℕ := ⌈10 * (Real.log w + 1)⌉₊
    (D : ℝ) * (w + 2) ^ (4 * k + 3) ≤ x ^ (1 / 10 : ℝ) := by
  intro w k
  set C₁ : ℝ := R₁ + (40 * B₁ + 10) * (2 * B₁ + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogw_eq : Real.log w = B₁ * Real.log (Real.log x) := Real.log_rpow hlogx_pos B₁
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have h2k_le : ((2 * k : ℕ) : ℝ) ≤ 20 * B₁ * Real.log (Real.log x) + 22 := by
    have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    have hk_lt : (k : ℝ) < 10 * (Real.log w + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [hlogw_eq] at hk_lt
    push_cast; linarith
  have hlog_w2 : Real.log (w + 2) ≤ (2 * B₁ + 1) * Real.log (Real.log x) := by
    have hw2_le : w + 2 ≤ w ^ (2 : ℕ) := by nlinarith
    have h1 := Real.log_le_log (by linarith) hw2_le
    rw [Real.log_pow, hlogw_eq] at h1
    push_cast at h1; linarith
  have hlog_lhs : Real.log ((D : ℝ) * (w + 2) ^ (4 * k + 3)) ≤ (1 / 10 : ℝ) * Real.log x := by
    have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    rw [Real.log_mul hDposR.ne' (by positivity), Real.log_pow]
    have hlogD : Real.log (D : ℝ) ≤ R₁ * Real.log (Real.log x) := by
      have h2 := Real.log_le_log hDposR hD_bd
      rwa [Real.log_rpow hlogx_pos] at h2
    have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hlogx_e
      rwa [Real.log_exp] at h1
    have h4k3_sim : ((4 * k + 3 : ℕ) : ℝ) ≤ 6 * (40 * B₁ + 10) * Real.log (Real.log x) := by
      have h2k' := h2k_le
      push_cast at h2k' ⊢
      have h1 : (4 * (k : ℝ) + 3) ≤ 40 * B₁ * Real.log (Real.log x) + 47 := by linarith
      have h2 : (47 : ℝ) ≤ 60 * Real.log (Real.log x) := by linarith
      have h3 : 40 * B₁ * Real.log (Real.log x) ≤ 240 * B₁ * Real.log (Real.log x) := by
        have : 0 ≤ B₁ * Real.log (Real.log x) := by positivity
        linarith
      linarith
    have hll_q : Real.log (Real.log x) ≤ 4 * (Real.log x) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogx_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hlogx_pos] at h1
      linarith
    have hprod_ll : ((4 * k + 3 : ℕ) : ℝ) * Real.log (w + 2) ≤
        6 * (40 * B₁ + 10) * (2 * B₁ + 1) * (Real.log (Real.log x)) ^ 2 := by
      have hnn2 : 0 ≤ Real.log (w + 2) := Real.log_nonneg (by linarith)
      have h1 := mul_le_mul h4k3_sim hlog_w2 hnn2 (by positivity)
      calc ((4 * k + 3 : ℕ) : ℝ) * Real.log (w + 2)
          ≤ (6 * (40 * B₁ + 10) * Real.log (Real.log x)) * ((2 * B₁ + 1) * Real.log (Real.log x)) := h1
        _ = 6 * (40 * B₁ + 10) * (2 * B₁ + 1) * (Real.log (Real.log x)) ^ 2 := by ring
    have hll_sq : (Real.log (Real.log x)) ^ 2 ≤ 16 * Real.sqrt (Real.log x) := by
      have h1 : (Real.log (Real.log x)) ^ 2 ≤ (4 * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hloglogx_pos.le hll_q 2
      have h2 : (4 * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2 = 16 * Real.sqrt (Real.log x) := by
        rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul hlogx_pos.le, Real.sqrt_eq_rpow]
        norm_num
      linarith
    have hR1_ll : R₁ * Real.log (Real.log x) ≤ R₁ * (Real.log (Real.log x)) ^ 2 := by
      have h1 : Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right hloglogx_pos.le hll_ge1
      exact mul_le_mul_of_nonneg_left h1 hR₁.le
    have htot : Real.log (D : ℝ) + ((4 * k + 3 : ℕ) : ℝ) * Real.log (w + 2) ≤
        96 * C₁ * Real.sqrt (Real.log x) := by
      have hA : Real.log (D : ℝ) + ((4 * k + 3 : ℕ) : ℝ) * Real.log (w + 2) ≤
          (R₁ + 6 * (40 * B₁ + 10) * (2 * B₁ + 1)) * (Real.log (Real.log x)) ^ 2 := by linarith
      have hB : R₁ + 6 * (40 * B₁ + 10) * (2 * B₁ + 1) ≤ 6 * C₁ := by dsimp only [C₁]; linarith
      have hC := mul_le_mul_of_nonneg_right hB (sq_nonneg (Real.log (Real.log x)))
      have hD' := mul_le_mul_of_nonneg_left hll_sq (show 0 ≤ 6 * C₁ by positivity)
      linarith
    have hsqrt_big : 1000 * C₁ ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1000 * C₁)]
      exact Real.sqrt_le_sqrt hlogx_big
    have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
      Real.mul_self_sqrt hlogx_pos.le
    have hfin : 96 * C₁ * Real.sqrt (Real.log x) ≤ (1 / 10 : ℝ) * Real.log x := by
      have h1 : 96 * C₁ ≤ (1 / 10 : ℝ) * (1000 * C₁) := by linarith
      have h2 : 96 * C₁ ≤ (1 / 10 : ℝ) * Real.sqrt (Real.log x) :=
        h1.trans (mul_le_mul_of_nonneg_left hsqrt_big (by norm_num))
      calc 96 * C₁ * Real.sqrt (Real.log x)
          ≤ ((1 / 10 : ℝ) * Real.sqrt (Real.log x)) * Real.sqrt (Real.log x) :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Real.log x))
        _ = (1 / 10 : ℝ) * Real.log x := by rw [mul_assoc, hsq]
    exact htot.trans hfin
  have h1 := Real.exp_le_exp.mpr hlog_lhs
  rw [Real.exp_log (by positivity), show (1 / 10 : ℝ) * Real.log x = Real.log x * (1 / 10 : ℝ) by ring,
    ← Real.rpow_def_of_pos hxpos] at h1
  exact h1

/-- **Pre-sieved progression lower bound (Lemma 3.3 eq. (3.10))**:
uniformly for `g, D > 0` with `30 ∣ D`, `g.primeFactors ⊆ D.primeFactors`, `g * D ≤ (log x)^R₁`,
and any reduced class `a mod D` with `Coprime (a * (g * a + 1)) D`, setting `w = (log x)^B₁`
(`B₁ > R₁`),
`∑_{u ≡ a [MOD D]} W_α(u) Λ_w(gu + 1) ≥ (3/4 - ε) * (h_α * x / (g * φ(D)))`
for all sufficiently large `x`! -/
theorem presieve_progression_lower
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (win : SmoothWindow)
    (R₁ B₁ : ℝ) (hR₁ : 0 < R₁) (hB₁ : R₁ < B₁)
    (hSmooth : HasSmoothMass) :
    let hα := dickmanConst hSmooth hα0 hα1 win hR₁
    0 < hα ∧
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 10 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x → ∀ g D a : ℕ, 0 < g → 0 < D → 30 ∣ D →
          g.primeFactors ⊆ D.primeFactors →
          ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ →
          Nat.Coprime (a * (g * a + 1)) D →
            (3 / 4 - ε) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) ≤
              ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
                if u ≡ a [MOD D]
                then smoothWeight win α x g u * lambdaW ((Real.log x) ^ B₁) (g * u + 1) else 0 := by
  dsimp only
  set hα : ℝ := dickmanConst hSmooth hα0 hα1 win hR₁ with hhα_def
  obtain ⟨hhα, hmass, _⟩ := Classical.choose_spec (hSmooth α hα0 hα1 win R₁ hR₁)
  rw [show Classical.choose (hSmooth α hα0 hα1 win R₁ hR₁) = hα from hhα_def.symm] at hhα hmass
  obtain ⟨Cap, hCap_pos, x_ap, hx_ap, hap_bd⟩ :=
    smooth_ap_equidistribution α hα0 hα1 win R₁ hR₁ hSmooth
  refine ⟨hhα, fun ε_in hε_in => ?_⟩
  -- Clamp ε = min ε_in 1 so 3/4 - ε/4 > 0 unconditionally!
  set ε : ℝ := min ε_in 1
  have hε : 0 < ε := lt_min hε_in one_pos
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_le_in : ε ≤ ε_in := min_le_left _ _
  -- Pick eq. (3.4) tolerance δ = min (hα / 2) (ε * hα / 4)
  set δ : ℝ := min (hα / 2) (ε * hα / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨x_m, hx_m, hmass_bd⟩ := hmass δ hδ_pos
  -- Choose explicit threshold x₀ large enough for:
  -- (a) w = (log x)^B₁ ≥ max 4 (4 / ε),
  -- (b) (log x)^R₁ * (w + 2)^(4k + 3) ≤ x^(1/10) (since log(LHS) = O((log log x)^2) ≤ (1/10) log x),
  -- (c) Cap * x^(23/30) * (log x)^R₁ ≤ (ε / 4) * hα * x.
  have hB₁_pos : 0 < B₁ := by linarith
  -- Bound the exponent: 2k ≤ 20 * (B₁ * log(log x) + 1) + 2, so
  -- log((log x)^R₁ * ((log x)^B₁ + 2)^(4k + 3)) ≤ C_exp * (log(log x) + 1)^2 ≤ C_exp' * √(log x).
  set C₁ : ℝ := R₁ + (40 * B₁ + 10) * (2 * B₁ + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  set L_exp : ℝ := max (max 10 (Real.exp 1)) ((1000 * C₁) ^ 2)
  set w_min : ℝ := max 4 (16 / ε)
  set L_wmin : ℝ := w_min ^ (1 / B₁)
  set K_err : ℝ := (4 * Cap / (ε * hα)) * (R₁ / (1 / 10 : ℝ)) ^ R₁ + 1
  set x_err : ℝ := K_err ^ (15 : ℝ)
  set x₀ : ℝ := max (max x_ap x_m) (max (max 10 x_err) (Real.exp (max L_exp L_wmin)))
  have hx₀_10 : 10 ≤ x₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  refine ⟨x₀, hx₀_10, ?_⟩
  intro x hx g D a hg hD h30D hgD hgD_bd hcop_all
  have hx_ap' : x_ap ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
  have hx_m' : x_m ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
  have hx10 : 10 ≤ x := hx₀_10.trans hx
  have hx_err' : x_err ≤ x := (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans hx
  have hx_exp : Real.exp (max L_exp L_wmin) ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hlogx_ge : max L_exp L_wmin ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp; rwa [Real.log_exp] at this
  have hlogx_10 : 10 ≤ Real.log x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans ((le_max_left _ _).trans hlogx_ge)
  have hlogx_pos : 0 < Real.log x := by linarith
  set w : ℝ := (Real.log x) ^ B₁
  have hw_ge_min : w_min ≤ w := by
    have h1 : L_wmin ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
    have hwmin_pos : 0 < w_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    calc w_min = (w_min ^ (1 / B₁)) ^ B₁ := by
          rw [← Real.rpow_mul hwmin_pos.le, one_div_mul_cancel hB₁_pos.ne', Real.rpow_one]
      _ ≤ (Real.log x) ^ B₁ := Real.rpow_le_rpow (by positivity) h1 hB₁_pos.le
  have hw4 : 4 ≤ w := (le_max_left _ _).trans hw_ge_min
  have hcop_a : Nat.Coprime a D := (Nat.coprime_mul_iff_left.mp hcop_all).1
  have hcop_ga1 : Nat.Coprime (g * a + 1) D := (Nat.coprime_mul_iff_left.mp hcop_all).2
  have hD_le_w : (D : ℝ) ≤ w := by
    have h1 : (D : ℝ) ≤ ((g * D : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left D hg
    have h2 : (Real.log x) ^ R₁ ≤ (Real.log x) ^ B₁ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hB₁.le
    exact h1.trans (hgD_bd.trans h2)
  set N : Finset ℕ := Finset.range (⌊x / g⌋₊ + 1)
  set S_w : Finset ℕ := (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime
  set L_w : Finset ℕ := S_w.filter (fun ℓ => ¬ ℓ ∣ D)
  set P_w : ℝ := ∏ ℓ ∈ S_w, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))
  have hPw_pos : 0 < P_w := Finset.prod_pos fun ℓ hℓ => by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2.two_le
    exact div_pos (by linarith) (by linarith)
  have hLw_ge5 : ∀ ℓ ∈ L_w, 5 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨hSw, hnd⟩ := Finset.mem_filter.mp hℓ
    have hpr := (Finset.mem_filter.mp hSw).2
    have hne2 : ℓ ≠ 2 := fun h => hnd (h ▸ (by decide : 2 ∣ 30).trans h30D)
    have hne3 : ℓ ≠ 3 := fun h => hnd (h ▸ (by decide : 3 ∣ 30).trans h30D)
    have := hpr.two_le
    by_contra hlt
    have h4 : ℓ = 4 := by omega
    subst h4
    exact absurd hpr (by decide)
  -- For u ≡ a [MOD D], lambdaW w (g * u + 1) = P_w * 1_{L_w.filter (· ∣ gu + 1) = ∅}
  have hlam_eq : ∀ u : ℕ, u ≡ a [MOD D] →
      lambdaW w (g * u + 1) =
        P_w * (if L_w.filter (fun ℓ => ℓ ∣ g * u + 1) = ∅ then (1 : ℝ) else 0) := by
    intro u hu
    unfold lambdaW
    have hD_nd : ∀ ℓ ∈ S_w, ℓ ∣ D → ¬ ℓ ∣ g * u + 1 := by
      intro ℓ hℓ hℓD hℓgu
      have hpr := (Finset.mem_filter.mp hℓ).2
      have hmod : g * u + 1 ≡ g * a + 1 [MOD D] := (hu.mul_left g).add_right 1
      have hℓga1 : ℓ ∣ g * a + 1 := (hmod.of_dvd hℓD).dvd_iff (dvd_refl ℓ) |>.mp hℓgu
      exact hpr.not_dvd_one ((Nat.dvd_gcd hℓga1 hℓD).trans (by rw [hcop_ga1.gcd_eq_one]))
    by_cases hH : L_w.filter (fun ℓ => ℓ ∣ g * u + 1) = ∅
    · rw [if_pos hH, mul_one]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hnd : ¬ ℓ ∣ g * u + 1 := by
        by_cases hℓD : ℓ ∣ D
        · exact hD_nd ℓ hℓ hℓD
        · intro hd
          have : ℓ ∈ L_w.filter (fun ℓ => ℓ ∣ g * u + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓ, hℓD⟩, hd⟩
          rw [hH] at this; exact Finset.notMem_empty _ this
      rw [if_neg hnd]
    · rw [if_neg hH, mul_zero]
      obtain ⟨ℓ, hℓ⟩ := Finset.nonempty_iff_ne_empty.mpr hH
      obtain ⟨hℓLw, hℓgu⟩ := Finset.mem_filter.mp hℓ
      have hℓSw := (Finset.mem_filter.mp hℓLw).1
      exact Finset.prod_eq_zero hℓSw (if_pos hℓgu)
  -- Choose truncation order 2k with k = ⌈10 * (log w + 1)⌉₊
  set k : ℕ := ⌈10 * (Real.log w + 1)⌉₊
  have hk1 : 1 ≤ k := by
    have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
    have : (1 : ℝ) ≤ 10 * (Real.log w + 1) := by linarith
    exact Nat.le_ceil _ |> fun h => by
      have : (1 : ℝ) ≤ (k : ℝ) := this.trans h
      exact_mod_cast this
  set E_tr : Finset (Finset ℕ) := L_w.powerset.filter (fun E => E.card < 2 * k)
  -- Step 1: exact Bonferroni lower bound on actual integers
  have hbonf : P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
        ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) ≤
      ∑ u ∈ N, if u ≡ a [MOD D] then smoothWeight win α x g u * lambdaW w (g * u + 1) else 0 := by
    have hswap : P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
          ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) =
        ∑ u ∈ N, if u ≡ a [MOD D] then
          smoothWeight win α x g u * (P_w *
            ∑ E ∈ (L_w.filter (fun ℓ => ℓ ∣ g * u + 1)).powerset.filter (fun E => E.card < 2 * k),
              (-1 : ℝ) ^ E.card) else 0 := by
      have hlhs : P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
            ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) =
          ∑ u ∈ N, ∑ E ∈ E_tr, P_w * ((-1 : ℝ) ^ E.card *
            if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) := by
        rw [Finset.mul_sum]
        calc ∑ E ∈ E_tr, P_w * ((-1 : ℝ) ^ E.card *
                ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0)
            = ∑ E ∈ E_tr, ∑ u ∈ N, P_w * ((-1 : ℝ) ^ E.card *
                if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) :=
              Finset.sum_congr rfl fun E _ => by rw [Finset.mul_sum, Finset.mul_sum]
          _ = _ := Finset.sum_comm
      rw [hlhs]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ≡ a [MOD D]
      · rw [if_pos hu]
        have h1 : (∑ E ∈ E_tr, P_w * ((-1 : ℝ) ^ E.card *
              if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0)) =
            smoothWeight win α x g u * (P_w * ∑ E ∈ E_tr.filter (fun E => ∀ ℓ ∈ E, ℓ ∣ g * u + 1),
              (-1 : ℝ) ^ E.card) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := E_tr)]
          refine Finset.sum_congr rfl fun E _ => ?_
          by_cases hE : ∀ ℓ ∈ E, ℓ ∣ g * u + 1
          · rw [if_pos ⟨hu, hE⟩, if_pos hE]; ring
          · rw [if_neg (fun h => hE h.2), if_neg hE]; ring
        rw [h1]
        congr 2
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext E
        simp only [E_tr, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ⟨⟨hsub, hlt⟩, hall⟩ => ⟨fun ℓ hℓ => Finset.mem_filter.mpr ⟨hsub hℓ, hall ℓ hℓ⟩, hlt⟩,
          fun ⟨hsub, hlt⟩ => ⟨⟨fun ℓ hℓ => (Finset.mem_filter.mp (hsub hℓ)).1, hlt⟩,
            fun ℓ hℓ => (Finset.mem_filter.mp (hsub hℓ)).2⟩⟩
      · rw [if_neg hu]
        refine Finset.sum_eq_zero fun E _ => by simp [hu]
    rw [hswap]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : u ≡ a [MOD D]
    · rw [if_pos hu, if_pos hu, hlam_eq u hu]
      have hW_nn : 0 ≤ smoothWeight win α x g u := by
        dsimp only [smoothWeight]; split_ifs
        · exact win.nonneg _
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (bonferroni_even_lower _ hk1) hPw_pos.le) hW_nn
    · rw [if_neg hu, if_neg hu]
  -- Step 2: bound size of De and total count of E ∈ E_tr
  have hD_bd_R1 : (D : ℝ) ≤ (Real.log x) ^ R₁ :=
    (by exact_mod_cast Nat.le_mul_of_pos_left D hg : (D : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd
  have h_w_pow_le : (D : ℝ) * (w + 2) ^ (4 * k + 3) ≤ x ^ (1 / 10 : ℝ) :=
    presieve_w_pow_bound hR₁ hB₁_pos hD hxpos hlogx_10
      ((le_trans (le_max_right _ _) (le_max_left _ _)).trans ((le_max_left _ _).trans hlogx_ge))
      hD_bd_R1 hw4 ((le_max_right _ _).trans ((le_max_left _ _).trans hlogx_ge))
  -- Step 3: apply eq. (3.5) to each E ∈ E_tr!
  have hg_le : (g : ℝ) ≤ (Real.log x) ^ R₁ :=
    (by exact_mod_cast Nat.le_mul_of_pos_right g hD : (g : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd
  have hE_ap : ∀ E ∈ E_tr,
      |(∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) -
        (1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
          (∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then smoothWeight win α x g u else 0)| ≤
      Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k)) := fun E hE =>
    presieve_subset_ap_step win hg hD h30D hgD hcop_a hw4 hCap_pos hxpos h_w_pow_le
      (fun m c hm2 hmbd hcm => hap_bd x hx_ap' g m c hg hm2 hg_le hmbd hcm)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) (Finset.mem_filter.mp hE).2
  -- Step 4: bound total eq. (3.5) error times P_w by (ε / 4) * V
  have hPw_le : P_w ≤ w + 1 := by
    have h1 := prod_prime_div_pred_le S_w (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    have hcard' : S_w.card ≤ ⌊w⌋₊ := by
      have hsub : S_w ⊆ Finset.Icc 1 ⌊w⌋₊ := fun ℓ hℓ =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hℓ).2.pos,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1)⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
    linarith [show (S_w.card : ℝ) ≤ (⌊w⌋₊ : ℝ) by exact_mod_cast hcard']
  have hEtr_card : (E_tr.card : ℝ) ≤ (w + 2) ^ (2 * k + 1) := by
    have hfib : E_tr.card = ∑ j ∈ Finset.range (2 * k), L_w.card.choose j := by
      have hdisj : E_tr = (Finset.range (2 * k)).biUnion (fun j => L_w.powersetCard j) := by
        ext E
        simp only [E_tr, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨E.card, h2, h1, rfl⟩, fun ⟨j, hj, h1, h2⟩ => ⟨h1, h2 ▸ hj⟩⟩
      rw [hdisj, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j L_w
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun E hi hj => hij ?_
        rw [← (Finset.mem_powersetCard.mp hi).2, (Finset.mem_powersetCard.mp hj).2]
    have hgeom : ∀ (X : ℕ) (m : ℕ), 2 ≤ X → (∑ j ∈ Finset.range m, X ^ j) ≤ X ^ m := by
      intro X m hX
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have : X ^ m + X ^ m ≤ X ^ m * X := by
          calc X ^ m + X ^ m = X ^ m * 2 := by ring
            _ ≤ X ^ m * X := Nat.mul_le_mul_left _ hX
        omega
    have hE_nat : E_tr.card ≤ (L_w.card + 2) ^ (2 * k) := by
      rw [hfib]
      calc ∑ j ∈ Finset.range (2 * k), L_w.card.choose j
          ≤ ∑ j ∈ Finset.range (2 * k), (L_w.card + 2) ^ j :=
            Finset.sum_le_sum fun j _ =>
              (choose_le_pow_self L_w.card j).trans (Nat.pow_le_pow_left (by omega) j)
        _ ≤ (L_w.card + 2) ^ (2 * k) := hgeom (L_w.card + 2) (2 * k) (by omega)
    have hLw_le_exact : (L_w.card : ℝ) + 2 ≤ w + 2 := by
      have hcard' : L_w.card ≤ ⌊w⌋₊ := by
        have hsub : L_w ⊆ Finset.Icc 1 ⌊w⌋₊ := fun ℓ hℓ =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2.pos,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1)⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
      have hR : (L_w.card : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hcard'
      linarith
    calc (E_tr.card : ℝ) ≤ ((L_w.card + 2 : ℕ) : ℝ) ^ (2 * k) := by exact_mod_cast hE_nat
      _ ≤ (w + 2) ^ (2 * k) := by push_cast; exact pow_le_pow_left₀ (by positivity) hLw_le_exact _
      _ ≤ (w + 2) ^ (2 * k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have herr_total : P_w * (E_tr.card : ℝ) * (Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k))) ≤
      (ε / 4) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by
    have hprod_le : P_w * (E_tr.card : ℝ) * ((D : ℝ) * w ^ (2 * k)) ≤ x ^ (1 / 10 : ℝ) := by
      have hw2_nn : 0 ≤ w + 2 := by linarith
      have hw_nn : 0 ≤ w := by linarith
      have h1 : P_w ≤ (w + 2) ^ 1 := by rw [pow_one]; linarith
      have h2 : w ^ (2 * k) ≤ (w + 2) ^ (2 * k) := pow_le_pow_left₀ hw_nn (by linarith) _
      have h12 : P_w * (E_tr.card : ℝ) ≤ (w + 2) ^ 1 * (w + 2) ^ (2 * k + 1) :=
        mul_le_mul h1 hEtr_card (Nat.cast_nonneg _) (pow_nonneg hw2_nn 1)
      have h3 : (D : ℝ) * w ^ (2 * k) ≤ (D : ℝ) * (w + 2) ^ (2 * k) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)
      have h123 : P_w * (E_tr.card : ℝ) * ((D : ℝ) * w ^ (2 * k)) ≤
          ((w + 2) ^ 1 * (w + 2) ^ (2 * k + 1)) * ((D : ℝ) * (w + 2) ^ (2 * k)) :=
        mul_le_mul h12 h3 (mul_nonneg (Nat.cast_nonneg D) (pow_nonneg hw_nn _))
          (mul_nonneg (pow_nonneg hw2_nn 1) (pow_nonneg hw2_nn _))
      have hring : ((w + 2) ^ 1 * (w + 2) ^ (2 * k + 1)) * ((D : ℝ) * (w + 2) ^ (2 * k)) =
          (D : ℝ) * (w + 2) ^ (4 * k + 2) := by
        rw [show 4 * k + 2 = 1 + (2 * k + 1) + 2 * k by omega, pow_add, pow_add]; ring
      have hinc : (D : ℝ) * (w + 2) ^ (4 * k + 2) ≤ (D : ℝ) * (w + 2) ^ (4 * k + 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg D)
      exact h123.trans (hring.le.trans (hinc.trans h_w_pow_le))
    have hleft : P_w * (E_tr.card : ℝ) * (Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k))) ≤
        Cap * x ^ (23 / 30 : ℝ) := by
      have hr : x ^ (2 / 3 : ℝ) * x ^ (1 / 10 : ℝ) = x ^ (23 / 30 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      calc P_w * (E_tr.card : ℝ) * (Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k)))
          = Cap * x ^ (2 / 3 : ℝ) * (P_w * (E_tr.card : ℝ) * ((D : ℝ) * w ^ (2 * k))) := by ring
        _ ≤ Cap * x ^ (2 / 3 : ℝ) * x ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = Cap * x ^ (23 / 30 : ℝ) := by rw [mul_assoc, hr]
    have hgφ_le : (g : ℝ) * (D.totient : ℝ) ≤ (Real.log x) ^ R₁ := by
      have h1 : g * D.totient ≤ g * D := Nat.mul_le_mul_left g (Nat.totient_le D)
      have h2 : (g : ℝ) * (D.totient : ℝ) ≤ ((g * D : ℕ) : ℝ) := by exact_mod_cast h1
      exact h2.trans hgD_bd
    have hlogR : (Real.log x) ^ R₁ ≤ (R₁ / (1 / 10 : ℝ)) ^ R₁ * x ^ (1 / 10 : ℝ) :=
      log_rpow_le_rpow (by linarith) hR₁ (by norm_num)
    have hx_15 : K_err ≤ x ^ (1 / 15 : ℝ) := by
      have hKpos : 0 < K_err := by dsimp only [K_err]; positivity
      calc K_err = (K_err ^ (15 : ℝ)) ^ (1 / 15 : ℝ) := by
            rw [← Real.rpow_mul hKpos.le]; norm_num
        _ ≤ x ^ (1 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) hx_err' (by norm_num)
    have hmain : Cap * x ^ (23 / 30 : ℝ) * ((g : ℝ) * (D.totient : ℝ)) ≤ (ε / 4) * (hα * x) := by
      have hK1 : (4 * Cap / (ε * hα)) * (R₁ / (1 / 10 : ℝ)) ^ R₁ ≤ K_err := by
        dsimp only [K_err]; exact le_add_of_nonneg_right zero_le_one
      have hr2 : x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (1 / 15 : ℝ) ≤ x ^ (1 : ℝ) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at hr2
      have hstep1 : Cap * x ^ (23 / 30 : ℝ) * ((g : ℝ) * (D.totient : ℝ)) ≤
          Cap * (R₁ / (1 / 10 : ℝ)) ^ R₁ * (x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left (hgφ_le.trans hlogR)
          (mul_nonneg hCap_pos.le (Real.rpow_nonneg hxpos.le (23 / 30 : ℝ)))
        exact h.trans_eq (by ring)
      have hεh : 0 ≤ (ε / 4) * hα := mul_nonneg (div_nonneg hε.le (by norm_num)) hhα.le
      have hstep2 : Cap * (R₁ / (1 / 10 : ℝ)) ^ R₁ ≤ (ε / 4) * hα * K_err := by
        have h1 := mul_le_mul_of_nonneg_left hK1 hεh
        have hne : ε * hα ≠ 0 := mul_ne_zero hε.ne' hhα.ne'
        have hsimp : (ε / 4) * hα * ((4 * Cap / (ε * hα)) * (R₁ / (1 / 10 : ℝ)) ^ R₁) =
            Cap * (R₁ / (1 / 10 : ℝ)) ^ R₁ := by
          have hcore : (ε / 4) * hα * (4 * Cap / (ε * hα)) = Cap := by
            rw [show (ε / 4) * hα = (ε * hα) / 4 by ring, div_mul_div_comm,
              show (ε * hα) * (4 * Cap) = (4 * (ε * hα)) * Cap by ring,
              mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hne)]
          rw [← mul_assoc, hcore]
        rwa [hsimp] at h1
      have hstep3 : (ε / 4) * hα * K_err * (x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ)) ≤
          (ε / 4) * hα * x := by
        have hxr : 0 ≤ x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hxpos.le (23 / 30 : ℝ)) (Real.rpow_nonneg hxpos.le (1 / 10 : ℝ))
        calc (ε / 4) * hα * K_err * (x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ))
            ≤ (ε / 4) * hα * x ^ (1 / 15 : ℝ) * (x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_15 hεh) hxr
          _ = (ε / 4) * hα * (x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (1 / 15 : ℝ)) := by ring
          _ ≤ (ε / 4) * hα * x := mul_le_mul_of_nonneg_left hr2 hεh
      have hxr : 0 ≤ x ^ (23 / 30 : ℝ) * x ^ (1 / 10 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hxpos.le (23 / 30 : ℝ)) (Real.rpow_nonneg hxpos.le (1 / 10 : ℝ))
      exact hstep1.trans (((mul_le_mul_of_nonneg_right hstep2 hxr).trans hstep3).trans_eq (mul_assoc _ _ _))
    have hgφ_pos : 0 < (g : ℝ) * (D.totient : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD))
    refine hleft.trans ?_
    rw [mul_div_assoc', le_div_iff₀ hgφ_pos]
    exact hmain
  -- Step 5: main term after swapping E and u, bounded below by (3/4 - ε/2) * V!
  have hmain_lower : (3 / 4 - 3 * ε / 4) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) ≤
      P_w * ∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
        ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
          ∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then smoothWeight win α x g u else 0) := by
    -- Swap sums over E ∈ E_tr and u ∈ N
    rw [presieve_swap_main N L_w D k P_w (smoothWeight win α x g)]
    -- For every u ∈ N with Coprime u D, lower-bound the inner factor by (3/4 - ε/4) * (D / φ(D))!
    have hu_lower : ∀ u : ℕ, (3 / 4 - ε / 4) * ((D : ℝ) / (D.totient : ℝ)) ≤
        P_w * ∑ E ∈ (L_w.filter (fun ℓ => ¬ ℓ ∣ u)).powerset.filter (fun E => E.card < 2 * k),
          (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1) :=
      fun u => presieve_inner_factor_lower hD h30D hε hw4 ((le_max_right _ _).trans hw_ge_min) hD_le_w u
    -- Now combine hu_lower with HasSmoothMass (e = 1)!
    have hmass1 := hmass_bd x hx_m' g D 1 hg hD one_pos hgD_bd (by norm_num; linarith) (Nat.coprime_one_left D)
    have hmass_lo : (hα - δ) * (x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) ≤
        ∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u else 0 := by
      have h1 := (abs_le.mp hmass1).1
      have hsimp : (∑ u ∈ N, if 1 ∣ u ∧ Nat.Coprime u D then smoothWeight win α x g u else 0) =
          ∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u else 0 :=
        Finset.sum_congr rfl fun u _ => by simp only [one_dvd, true_and]
      rw [hsimp, Nat.cast_one, mul_one] at h1
      linarith
    have hsum_ge : ((3 / 4 - ε / 4) * ((D : ℝ) / (D.totient : ℝ))) *
          (∑ u ∈ N, if Nat.Coprime u D then smoothWeight win α x g u else 0) ≤
        ∑ u ∈ N, if Nat.Coprime u D then
          smoothWeight win α x g u *
            (P_w * ∑ E ∈ (L_w.filter (fun ℓ => ¬ ℓ ∣ u)).powerset.filter (fun E => E.card < 2 * k),
              (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1)) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hcop : Nat.Coprime u D
      · rw [if_pos hcop, if_pos hcop, mul_comm]
        have hW_nn : 0 ≤ smoothWeight win α x g u := by
          dsimp only [smoothWeight]; split_ifs
          · exact win.nonneg _
          · exact le_rfl
        exact mul_le_mul_of_nonneg_left (hu_lower u) hW_nn
      · rw [if_neg hcop, if_neg hcop, mul_zero]
    have hε3 : 0 < 3 / 4 - ε / 4 := by linarith
    have hstep : (1 / (D.totient : ℝ)) * (((3 / 4 - ε / 4) * ((D : ℝ) / (D.totient : ℝ))) *
          ((hα - δ) * (x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)))) ≤
        (1 / (D.totient : ℝ)) * ∑ u ∈ N, if Nat.Coprime u D then
          smoothWeight win α x g u *
            (P_w * ∑ E ∈ (L_w.filter (fun ℓ => ¬ ℓ ∣ u)).powerset.filter (fun E => E.card < 2 * k),
              (-1 : ℝ) ^ E.card * ∏ ℓ ∈ E, (1 : ℝ) / ((ℓ : ℝ) - 1)) else 0 :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hmass_lo
          (mul_nonneg hε3.le (div_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg D.totient)))).trans hsum_ge)
        (div_nonneg zero_le_one (Nat.cast_nonneg D.totient))
    have hφ_ne : (D.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hD).ne'
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hcancel : (1 / (D.totient : ℝ)) * (((3 / 4 - ε / 4) * ((D : ℝ) / (D.totient : ℝ))) *
          ((hα - δ) * (x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ)))) =
        ((3 / 4 - ε / 4) * (1 - δ / hα)) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by
      have hDD : ((D : ℝ) / (D.totient : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) = 1 := by
        rw [div_mul_div_comm, mul_comm (D : ℝ), div_self (mul_ne_zero hφ_ne hD_ne)]
      have hhh : (1 - δ / hα) * hα = hα - δ := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hhα.ne']
      calc (1 / (D.totient : ℝ)) * (((3 / 4 - ε / 4) * ((D : ℝ) / (D.totient : ℝ))) *
            ((hα - δ) * (x / (g : ℝ)) * ((D.totient : ℝ) / (D : ℝ))))
          = (3 / 4 - ε / 4) * (((D : ℝ) / (D.totient : ℝ)) * ((D.totient : ℝ) / (D : ℝ))) *
              ((hα - δ) * (x / (g : ℝ)) * (1 / (D.totient : ℝ))) := by ring
        _ = (3 / 4 - ε / 4) * 1 * (((1 - δ / hα) * hα) * (x / (g : ℝ)) * (1 / (D.totient : ℝ))) := by
              rw [hDD, hhh]
        _ = ((3 / 4 - ε / 4) * (1 - δ / hα)) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by
              rw [div_mul_eq_div_div, mul_one, ← mul_div_assoc]; ring
    rw [hcancel] at hstep
    have hcoef : 3 / 4 - 3 * ε / 4 ≤ (3 / 4 - ε / 4) * (1 - δ / hα) := by
      have hδ_le : δ ≤ ε * hα / 4 := min_le_right _ _
      have hδ_rat : δ / hα ≤ ε / 4 := by
        rw [div_le_iff₀ hhα]; linarith only [hδ_le]
      nlinarith only [hδ_rat, hε, hε_le1]
    have hV_nn : 0 ≤ hα * x / ((g : ℝ) * (D.totient : ℝ)) :=
      div_nonneg (mul_nonneg hhα.le hxpos.le) (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg D.totient))
    exact (mul_le_mul_of_nonneg_right hcoef hV_nn).trans hstep
  -- Step 6: combine Steps 1, 3, 4, 5!
  have hdiff_le : P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
        ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
          ∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then smoothWeight win α x g u else 0)) -
      P_w * (∑ E ∈ E_tr, (-1 : ℝ) ^ E.card *
        ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) ≤
      (ε / 4) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h1 : P_w * ∑ E ∈ E_tr,
          ((-1 : ℝ) ^ E.card *
              ((1 / ((D.totient : ℝ) * ∏ ℓ ∈ E, ((ℓ : ℝ) - 1))) *
                ∑ u ∈ N, if Nat.Coprime u D ∧ (∀ ℓ ∈ E, ¬ ℓ ∣ u) then smoothWeight win α x g u else 0) -
            (-1 : ℝ) ^ E.card *
              ∑ u ∈ N, if u ≡ a [MOD D] ∧ (∀ ℓ ∈ E, ℓ ∣ g * u + 1) then smoothWeight win α x g u else 0) ≤
        P_w * ∑ E ∈ E_tr, Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E hE => ?_) hPw_pos.le
      rw [← mul_sub]
      calc (-1 : ℝ) ^ E.card * _
          ≤ |(-1 : ℝ) ^ E.card * _| := le_abs_self _
        _ = |(_ : ℝ) - _| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ = |(_ : ℝ) - _| := abs_sub_comm _ _
        _ ≤ Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k)) := hE_ap E hE
    calc _ ≤ P_w * ∑ _E ∈ E_tr, Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k)) := h1
      _ = P_w * (E_tr.card : ℝ) * (Cap * x ^ (2 / 3 : ℝ) * ((D : ℝ) * w ^ (2 * k))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ (ε / 4) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := herr_total
  have hV_nn : 0 ≤ hα * x / ((g : ℝ) * (D.totient : ℝ)) :=
    div_nonneg (mul_nonneg hhα.le hxpos.le) (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg D.totient))
  have hfin_eps : (3 / 4 - ε_in) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) ≤
      (3 / 4 - ε) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hε_le_in]) hV_nn
  linarith only [hbonf, hmain_lower, hdiff_le, hfin_eps]

/-- Bijection identity between union-of-lifts sums over `n ∈ Icc 2 (⌊x⌋₊ + 1)` and
progression sums over `a ∈ A`, `u ≡ a [MOD D]`. -/
private lemma union_of_lifts_sum_eq
    (win : SmoothWindow) {x α : ℝ} (hxpos : 0 < x)
    {g D : ℕ} (hg : 0 < g) (hD : 0 < D) (hgD : g.primeFactors ⊆ D.primeFactors)
    (hg_smooth : ∀ ℓ ∈ g.primeFactors, (ℓ : ℝ) ≤ x ^ α)
    (dLoc rLoc : ℕ → ℕ) (exclLoc : ℕ → Finset ℕ)
    (hlocal : ∀ ℓ ∈ D.primeFactors,
      let q := ℓ ^ (D.factorization ℓ)
      dLoc ℓ ∣ q ∧ 0 < dLoc ℓ ∧ Nat.Coprime (rLoc ℓ) (dLoc ℓ) ∧ (exclLoc ℓ).card ≤ 2 ∧
      ∀ e ∈ exclLoc ℓ, e < q ∧ Nat.Coprime e q ∧ e ≡ rLoc ℓ [MOD dLoc ℓ])
    (F : ℕ → ℝ) :
    let inA (u : ℕ) : Prop :=
      ∀ ℓ ∈ D.primeFactors,
        let q := ℓ ^ (D.factorization ℓ)
        Nat.Coprime u q ∧ u ≡ rLoc ℓ [MOD dLoc ℓ] ∧ u % q ∉ exclLoc ℓ
    let inLift (v : ℕ) : Prop :=
      v ≠ 0 ∧ (∀ ℓ ∈ D.primeFactors, v.factorization ℓ = g.factorization ℓ) ∧ inA (v / g)
    let A : Finset ℕ := (Finset.range D).filter (fun a => inA a)
    (∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
      if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then win.W (((n - 1 : ℕ) : ℝ) / x) * F n else 0) =
    ∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
      if u ≡ a [MOD D] then smoothWeight win α x g u * F (g * u + 1) else 0 := by
  intro inA inLift A
  have hinA_mod : ∀ u : ℕ, inA u ↔ inA (u % D) := by
    intro u
    refine forall₂_congr fun ℓ hℓ => ?_
    set q := ℓ ^ D.factorization ℓ
    have hqD : q ∣ D := Nat.ordProj_dvd D ℓ
    have hmod_q : u % D ≡ u [MOD q] := (Nat.mod_modEq u D).of_dvd hqD
    have hmod_d : u % D ≡ u [MOD dLoc ℓ] := hmod_q.of_dvd (hlocal ℓ hℓ).1
    have hcop_iff : Nat.Coprime u q ↔ Nat.Coprime (u % D) q := by
      simp only [Nat.Coprime, hmod_q.gcd_eq]
    have hrem_eq : (u % D) % q = u % q := hmod_q
    dsimp only
    rw [hcop_iff, hrem_eq]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h => hmod_d.trans h, fun h => hmod_d.symm.trans h⟩
  have hrhs : (∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if u ≡ a [MOD D] then smoothWeight win α x g u * F (g * u + 1) else 0) =
      ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if inA u then smoothWeight win α x g u * F (g * u + 1) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huA : inA u
    · rw [if_pos huA]
      have humem : u % D ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hD), (hinA_mod u).mp huA⟩
      rw [Finset.sum_eq_single (u % D)]
      · rw [if_pos (Nat.mod_modEq u D).symm]
      · intro a ha hne
        rw [if_neg]
        intro hmod
        have ha_lt : a < D := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        exact hne (by have : u % D = a % D := hmod; rw [Nat.mod_eq_of_lt ha_lt] at this; exact this.symm)
      · intro hnot; exact absurd humem hnot
    · rw [if_neg huA]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [if_neg]
      intro hmod
      have ha_lt : a < D := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha_inA : inA a := (Finset.mem_filter.mp ha).2
      have hrem : u % D = a := by have : u % D = a % D := hmod; rwa [Nat.mod_eq_of_lt ha_lt] at this
      exact huA ((hinA_mod u).mpr (hrem ▸ ha_inA))
  rw [hrhs]
  let S_L := (Finset.Icc 2 (⌊x⌋₊ + 1)).filter
    (fun n => inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) ∧ 1 / 2 < ((n - 1 : ℕ) : ℝ) / x ∧ ((n - 1 : ℕ) : ℝ) / x < 1)
  let S_R := (Finset.range (⌊x / g⌋₊ + 1)).filter
    (fun u => inA u ∧ isSmooth (x ^ α) u ∧ 1 / 2 < (g : ℝ) * (u : ℝ) / x ∧ (g : ℝ) * (u : ℝ) / x < 1)
  have hL : (∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
        if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then win.W (((n - 1 : ℕ) : ℝ) / x) * F n else 0) =
      ∑ n ∈ S_L, win.W (((n - 1 : ℕ) : ℝ) / x) * F n := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      obtain ⟨hnIcc, hin, hsm, _, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnIcc, hin, hsm⟩
    · intro n hn hnot
      obtain ⟨hnIcc, hin, hsm⟩ := Finset.mem_filter.mp hn
      have hnot_supp : ¬ (1 / 2 < ((n - 1 : ℕ) : ℝ) / x ∧ ((n - 1 : ℕ) : ℝ) / x < 1) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hnIcc, hin, hsm, h⟩)
      rw [smoothWindow_eq_zero_of_not_Ioo win hnot_supp, zero_mul]
  have hR : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if inA u then smoothWeight win α x g u * F (g * u + 1) else 0) =
      ∑ u ∈ S_R, win.W ((g : ℝ) * (u : ℝ) / x) * F (g * u + 1) := by
    have hfilt : (∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
          if inA u then smoothWeight win α x g u * F (g * u + 1) else 0) =
        ∑ u ∈ (Finset.range (⌊x / g⌋₊ + 1)).filter (fun u => inA u ∧ isSmooth (x ^ α) u),
          win.W ((g : ℝ) * (u : ℝ) / x) * F (g * u + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : inA u <;> by_cases h2 : isSmooth (x ^ α) u <;> simp [smoothWeight, h1, h2]
    rw [hfilt]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro u hu
      obtain ⟨huR, huA, hsm, _, _⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huR, huA, hsm⟩
    · intro u hu hnot
      obtain ⟨huR, huA, hsm⟩ := Finset.mem_filter.mp hu
      have hnot_supp : ¬ (1 / 2 < (g : ℝ) * (u : ℝ) / x ∧ (g : ℝ) * (u : ℝ) / x < 1) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨huR, huA, hsm, h⟩)
      rw [smoothWindow_eq_zero_of_not_Ioo win hnot_supp, zero_mul]
  rw [hL, hR]
  symm
  refine Finset.sum_bij (fun u _ => g * u + 1) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, huA, hsm, hgt, hlt⟩ := Finset.mem_filter.mp hu
    have hgu_cast : ((g * u : ℕ) : ℝ) = (g : ℝ) * (u : ℝ) := Nat.cast_mul g u
    have hgu_pos : 0 < g * u := by
      have : (0 : ℝ) < ((g * u : ℕ) : ℝ) := by
        rw [hgu_cast]; have := (lt_div_iff₀ hxpos).mp hgt; linarith
      exact_mod_cast this
    have hgu_lt : ((g * u : ℕ) : ℝ) < x := by
      rw [hgu_cast]; have := (div_lt_iff₀ hxpos).mp hlt; linarith
    have hgu_le : g * u ≤ ⌊x⌋₊ := Nat.le_floor hgu_lt.le
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by subst h; simp at hgu_pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_⟩
      · intro ℓ hℓ
        have hq := (huA ℓ hℓ).1
        have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
        have hℓ_D : 1 ≤ D.factorization ℓ := Nat.Prime.dvd_iff_one_le_factorization hℓ_pr hD.ne'
          |>.mp (Nat.dvd_of_mem_primeFactors hℓ)
        have hnd_u : ¬ ℓ ∣ u := fun hd => by
          have hℓq : ℓ ∣ ℓ ^ D.factorization ℓ := dvd_pow_self ℓ (by omega)
          exact hℓ_pr.not_dvd_one ((Nat.dvd_gcd hd hℓq).trans (by rw [hq.gcd_eq_one]))
        rw [Nat.add_sub_cancel, Nat.factorization_mul hg.ne' hu_pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnd_u, add_zero]
      · rwa [Nat.add_sub_cancel, Nat.mul_div_cancel_left u hg]
    · rw [Nat.add_sub_cancel]
      refine ⟨hgu_pos, fun ℓ hℓ => ?_⟩
      rw [Nat.primeFactors_mul hg.ne' hu_pos.ne', Finset.mem_union] at hℓ
      rcases hℓ with hℓg | hℓu
      · exact hg_smooth ℓ hℓg
      · exact hsm.2 ℓ hℓu
    · simpa [hgu_cast] using hgt
    · simpa [hgu_cast] using hlt
  · intro u₁ _ u₂ _ h
    have : g * u₁ = g * u₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hg this
  · intro n hn
    obtain ⟨hnIcc, ⟨hv0, hval, huA⟩, hsm, hgt, hlt⟩ := Finset.mem_filter.mp hn
    have hgdvd : g ∣ n - 1 := by
      rw [← Nat.factorization_le_iff_dvd hg.ne' hv0]
      intro ℓ
      by_cases hℓ : ℓ ∈ g.primeFactors
      · rw [hval ℓ (hgD hℓ)]
      · have : g.factorization ℓ = 0 := by
          by_contra hne
          exact hℓ (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [this]; exact Nat.zero_le _
    let u := (n - 1) / g
    have hgu : g * u = n - 1 := Nat.mul_div_cancel' hgdvd
    have hgu1 : g * u + 1 = n := by
      have h2 : 2 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      omega
    have hgu_cast : (g : ℝ) * (u : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [← Nat.cast_mul, hgu]
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hgu; exact hv0 hgu.symm
    have hgu_lt : ((g * u : ℕ) : ℝ) < x := by
      rw [hgu]; have := (div_lt_iff₀ hxpos).mp hlt; linarith
    have hu_le : u ≤ ⌊x / g⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (Nat.cast_pos.mpr hg)]
      have : (u : ℝ) * (g : ℝ) = ((g * u : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hsm_u : isSmooth (x ^ α) u := by
      refine ⟨hu_pos, fun ℓ hℓ => hsm.2 ℓ ?_⟩
      have hpr := Nat.prime_of_mem_primeFactors hℓ
      have hd := Nat.dvd_of_mem_primeFactors hℓ
      exact Nat.mem_primeFactors.mpr ⟨hpr, hd.trans (by rw [← hgu]; exact dvd_mul_left u g), hv0⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), huA, hsm_u,
      by rwa [hgu_cast], by rwa [hgu_cast]⟩, hgu1⟩
  · intro u _; simp [Nat.cast_mul]

/-- **Lemma 3.3 (Single-shift lower bound, eq. (3.8))**:
given `HasSmoothMass` and `HasHughesComparison`, for any `0 < α < 1`, smooth window `win`,
`R₁ > 0`, `0 < κ' < 1 / 2`, and `ε > 0`, for all sufficiently large `x` and all local data
`(g, D, dLoc, rLoc, exclLoc)` with `30 ∣ D`, `g.primeFactors ⊆ D.primeFactors`,
`g * D ≤ (log x)^R₁`, nonempty allowed residue set `A ⊆ range D` satisfying
`(g * D) / |A| ≤ (log x)^κ'` and `Coprime (a * (g * a + 1)) D` for all `a ∈ A`,
there exists at least one class `a ∈ A` satisfying
`∑_{u ≡ a [MOD D], gu + 1 prime} W_α(u) log(gu + 1) ≥ (3 / 4 - ε) V`. -/
theorem single_shift_lower_bound
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (win : SmoothWindow)
    (R₁ κ' : ℝ) (hR₁ : 0 < R₁) (hκ'0 : 0 < κ') (hκ'1 : κ' < 1 / 2)
    (hSmooth : HasSmoothMass) (hHughes : HasHughesComparison) :
    let hα := dickmanConst hSmooth hα0 hα1 win hR₁
    0 < hα ∧
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 10 ≤ x₀ ∧
        ∀ (x : ℝ), x₀ ≤ x →
          ∀ (g D : ℕ) (dLoc rLoc : ℕ → ℕ) (exclLoc : ℕ → Finset ℕ),
            0 < g → 0 < D → 30 ∣ D → g.primeFactors ⊆ D.primeFactors →
            ((g * D : ℕ) : ℝ) ≤ (Real.log x) ^ R₁ →
            (∀ ℓ ∈ D.primeFactors,
              let q := ℓ ^ (D.factorization ℓ)
              dLoc ℓ ∣ q ∧ 0 < dLoc ℓ ∧ Nat.Coprime (rLoc ℓ) (dLoc ℓ) ∧ (exclLoc ℓ).card ≤ 2 ∧
              ∀ e ∈ exclLoc ℓ, e < q ∧ Nat.Coprime e q ∧ e ≡ rLoc ℓ [MOD dLoc ℓ]) →
            let inA (u : ℕ) : Prop :=
              ∀ ℓ ∈ D.primeFactors,
                let q := ℓ ^ (D.factorization ℓ)
                Nat.Coprime u q ∧ u ≡ rLoc ℓ [MOD dLoc ℓ] ∧ u % q ∉ exclLoc ℓ
            let A : Finset ℕ := (Finset.range D).filter (fun a => inA a)
            A.Nonempty →
            (((g * D : ℕ) : ℝ) / (A.card : ℝ) ≤ (Real.log x) ^ κ') →
            (∀ a ∈ A, Nat.Coprime (a * (g * a + 1)) D) →
            ∃ a ∈ A,
              (3 / 4 - ε) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) ≤
                ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
                  if u ≡ a [MOD D] ∧ (g * u + 1).Prime
                  then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0 := by
  intro hα
  obtain ⟨B₀, hB₀, hUH⟩ := union_of_lifts_hughes_transfer win hHughes
  set B₁ : ℝ := max (R₁ + 1) (B₀ + 2)
  have hB₁_gt : R₁ < B₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB₁_B0 : B₀ + 2 ≤ B₁ := le_max_right _ _
  have hB₁_pos : 0 < B₁ := by linarith
  obtain ⟨hhα, hpres⟩ := presieve_progression_lower α hα0 hα1 win R₁ B₁ hR₁ hB₁_gt hSmooth
  set η : ℝ := (1 / 2 - κ') / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 / 2 := by dsimp only [η]; linarith
  obtain ⟨CH, hCH_pos, x_H, hx_H, hH_bd⟩ := hUH η hη0 hη1
  obtain ⟨K₆, hK₆_pos, hK₆_bd⟩ :=
    base_pow_omega_le_rpow (B := 6) (δ := η / (2 * R₁)) (by norm_num) (by positivity)
  refine ⟨hhα, fun ε hε => ?_⟩
  obtain ⟨x_P, hx_P, hP_bd⟩ := hpres (ε / 2) (by linarith)
  -- Threshold x₀ ensuring:
  -- (1) x ≥ x_H, x ≥ x_P, x ≥ 100
  -- (2) (log (x + 1))^B₀ ≤ (log x)^B₁ ≤ exp(√(log(x/2)))
  -- (3) (log x)^R₁ ≤ x^α (so every prime dividing g is ≤ x^α)
  -- (4) CH * K₆ * (log x)^(-η/2) ≤ (ε / 2) * hα
  set L_H : ℝ := (2 * CH * K₆ / (ε * hα)) ^ (2 / η) + 1
  set L_w : ℝ := max (2 ^ B₀) ((8 * B₁) ^ 4)
  set K_α : ℝ := (R₁ / (α / 2)) ^ R₁ + 1
  set x_α : ℝ := K_α ^ (2 / α)
  set x₀ : ℝ := max (max x_H x_P) (max (max 100 x_α) (Real.exp (max L_H L_w)))
  have hx₀_10 : 10 ≤ x₀ := by
    have h100 : (10 : ℝ) ≤ 100 := by norm_num
    exact h100.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨x₀, hx₀_10, ?_⟩
  intro x hx g D dLoc rLoc exclLoc hg hD h30D hgD hgD_bd hlocal inA A hAne hA_ratio hA_cop
  have hx_H' : x_H ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
  have hx_P' : x_P ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)).trans hx
  have hx_α' : x_α ≤ x := (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans hx
  have hx_exp : Real.exp (max L_H L_w) ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hlogx_ge : max L_H L_w ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp; rwa [Real.log_exp] at this
  have hlogx_1 : 1 ≤ Real.log x := by
    have h1 : (1 : ℝ) ≤ L_H := by dsimp only [L_H]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * CH * K₆ / (ε * hα)) (2 / η)]
    exact h1.trans ((le_max_left _ _).trans hlogx_ge)
  have hlogx_pos : 0 < Real.log x := by linarith
  set w : ℝ := (Real.log x) ^ B₁
  -- Check w window conditions: (log(x+1))^B₀ ≤ w ≤ exp(√(log(x/2)))
  have hw_lo : (Real.log (x + 1)) ^ B₀ ≤ w := by
    have hlog_x1 : Real.log (x + 1) ≤ 2 * Real.log x := by
      have hx1_le : x + 1 ≤ x ^ (2 : ℕ) := by nlinarith
      have := Real.log_le_log (by linarith) hx1_le
      rwa [Real.log_pow] at this
    have h2B0 : (2 : ℝ) ^ B₀ ≤ Real.log x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogx_ge)
    calc (Real.log (x + 1)) ^ B₀
        ≤ (2 * Real.log x) ^ B₀ := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_x1 hB₀.le
      _ = (2 : ℝ) ^ B₀ * (Real.log x) ^ B₀ := Real.mul_rpow (by norm_num) hlogx_pos.le
      _ ≤ (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ B₀ := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right h2B0 (by positivity)
      _ = (Real.log x) ^ (1 + B₀) := (Real.rpow_add hlogx_pos 1 B₀).symm
      _ ≤ (Real.log x) ^ B₁ := Real.rpow_le_rpow_of_exponent_le hlogx_1 (by linarith)
  have hw_hi : w ≤ Real.exp (Real.sqrt (Real.log (x / 2))) := by
    have hhalf : Real.log x / 2 ≤ Real.log (x / 2) := by
      have h2_le : Real.log 2 ≤ Real.log x / 2 := by
        have hx4 : (4 : ℝ) ≤ x := by linarith
        have h1 := Real.log_le_log (by norm_num) hx4
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
        push_cast at h1; linarith
      rw [Real.log_div hxpos.ne' (by norm_num)]
      linarith
    have hlogw : Real.log w ≤ Real.sqrt (Real.log (x / 2)) := by
      rw [Real.log_rpow hlogx_pos]
      have hq : Real.log (Real.log x) ≤ 4 * (Real.log x) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogx_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hlogx_pos] at h1
        linarith
      have h8B : 8 * B₁ ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
        have h1 : (8 * B₁) ^ (4 : ℕ) ≤ Real.log x :=
          (le_max_right _ _).trans ((le_max_right _ _).trans hlogx_ge)
        calc 8 * B₁ = ((8 * B₁) ^ ((4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
              rw [Real.rpow_natCast]
              exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hsqrt_half : (Real.log x) ^ (1 / 4 : ℝ) * (Real.log x) ^ (1 / 4 : ℝ) ≤
          2 * Real.sqrt (Real.log (x / 2)) := by
        have hm : (Real.log x) ^ (1 / 4 : ℝ) * (Real.log x) ^ (1 / 4 : ℝ) = Real.sqrt (Real.log x) := by
          rw [← Real.rpow_add hlogx_pos, Real.sqrt_eq_rpow]; norm_num
        rw [hm]
        have hs := Real.sqrt_le_sqrt hhalf
        have hdiv : Real.sqrt (Real.log x / 2) = Real.sqrt (Real.log x) / Real.sqrt 2 :=
          Real.sqrt_div hlogx_pos.le 2
        rw [hdiv] at hs
        have hs2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (x / 2)) := Real.sqrt_nonneg _
        have h1 : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log (x / 2)) * Real.sqrt 2 :=
          (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hs
        nlinarith
      have hq_nn : 0 ≤ (Real.log x) ^ (1 / 4 : ℝ) := by positivity
      have h1 : B₁ * Real.log (Real.log x) ≤ 4 * B₁ * (Real.log x) ^ (1 / 4 : ℝ) := by nlinarith
      have h2 : 8 * B₁ * (Real.log x) ^ (1 / 4 : ℝ) ≤
          (Real.log x) ^ (1 / 4 : ℝ) * (Real.log x) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h8B hq_nn
      linarith
    have h1 := Real.exp_le_exp.mpr hlogw
    rwa [Real.exp_log (by positivity)] at h1
  -- Check g primes ≤ x^α
  have hg_smooth : ∀ ℓ ∈ g.primeFactors, (ℓ : ℝ) ≤ x ^ α := by
    intro ℓ hℓ
    have hℓg : (ℓ : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg (Nat.dvd_of_mem_primeFactors hℓ)
    have hg_le : (g : ℝ) ≤ (Real.log x) ^ R₁ :=
      (by exact_mod_cast Nat.le_mul_of_pos_right g hD : (g : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd
    have hlog_x : (Real.log x) ^ R₁ ≤ (R₁ / (α / 2)) ^ R₁ * x ^ (α / 2) :=
      log_rpow_le_rpow (by linarith) hR₁ (by linarith)
    have hK_le : K_α ≤ x ^ (α / 2) := by
      have hKpos : 0 < K_α := by dsimp only [K_α]; positivity
      calc K_α = (K_α ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul hKpos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one]
        _ ≤ x ^ (α / 2) := Real.rpow_le_rpow (by positivity) hx_α' (by linarith)
    have hK1 : (R₁ / (α / 2)) ^ R₁ ≤ K_α := by dsimp only [K_α]; linarith
    calc (ℓ : ℝ) ≤ (R₁ / (α / 2)) ^ R₁ * x ^ (α / 2) := hℓg.trans (hg_le.trans hlog_x)
      _ ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul_of_nonneg_right (hK1.trans hK_le) (by positivity)
      _ = x ^ α := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hD1 : 1 < D := lt_of_lt_of_le (by norm_num : 1 < 30) (Nat.le_of_dvd hD h30D)
  -- Apply union_of_lifts_hughes_transfer!
  have hH_app := hH_bd x w α hx_H' hw_lo hw_hi g D dLoc rLoc exclLoc hg hD1 hgD hg_smooth hlocal
  set inLift : ℕ → Prop := fun v =>
    v ≠ 0 ∧ (∀ ℓ ∈ D.primeFactors, v.factorization ℓ = g.factorization ℓ) ∧ inA (v / g)
  -- Bound the Hughes error by (ε / 2) * |A| * V!
  have h6_bd : (6 : ℝ) ^ D.primeFactors.card ≤ K₆ * (Real.log x) ^ (η / 2) := by
    have hD_le : (D : ℝ) ≤ (Real.log x) ^ R₁ :=
      (by exact_mod_cast Nat.le_mul_of_pos_left D hg : (D : ℝ) ≤ ((g * D : ℕ) : ℝ)).trans hgD_bd
    calc (6 : ℝ) ^ D.primeFactors.card
        ≤ K₆ * (D : ℝ) ^ (η / (2 * R₁)) := hK₆_bd D hD
      _ ≤ K₆ * ((Real.log x) ^ R₁) ^ (η / (2 * R₁)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg D) hD_le (by positivity)) hK₆_pos.le
      _ = K₆ * (Real.log x) ^ (η / 2) := by
          rw [← Real.rpow_mul hlogx_pos.le]
          congr 2; field_simp [hR₁.ne']
  have hAV_ge : hα * x * (Real.log x) ^ (-κ') ≤
      (A.card : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    have hgDpos : (0 : ℝ) < ((g * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hg hD)
    have h1 : (Real.log x) ^ (-κ') ≤ (A.card : ℝ) / ((g * D : ℕ) : ℝ) := by
      rw [Real.rpow_neg hlogx_pos.le, ← one_div, le_div_iff₀ hgDpos, one_div_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hlogx_pos κ')]
      have := (div_le_iff₀ hApos).mp hA_ratio
      linarith
    have h2 : (A.card : ℝ) / ((g * D : ℕ) : ℝ) ≤ (A.card : ℝ) / ((g : ℝ) * (D.totient : ℝ)) := by
      have hgφ_pos : (0 : ℝ) < (g : ℝ) * (D.totient : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hD))
      have hle : (g : ℝ) * (D.totient : ℝ) ≤ ((g * D : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left g (Nat.totient_le D)
      exact div_le_div_of_nonneg_left hApos.le hgφ_pos hle
    calc hα * x * (Real.log x) ^ (-κ')
        ≤ hα * x * ((A.card : ℝ) / ((g : ℝ) * (D.totient : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (A.card : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by ring
  have hH_small : CH * (6 : ℝ) ^ D.primeFactors.card * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) ≤
      (ε / 2) * ((A.card : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ)))) := by
    have hLH_le : L_H ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
    have hcoef : CH * K₆ * (Real.log x) ^ (-(η / 2)) ≤ (ε / 2) * hα := by
      have h1 : (2 * CH * K₆ / (ε * hα)) ^ (2 / η) ≤ Real.log x := by
        have : (2 * CH * K₆ / (ε * hα)) ^ (2 / η) ≤ L_H := by dsimp only [L_H]; linarith
        exact this.trans hLH_le
      have h2 : 2 * CH * K₆ / (ε * hα) ≤ (Real.log x) ^ (η / 2) := by
        calc 2 * CH * K₆ / (ε * hα)
            = ((2 * CH * K₆ / (ε * hα)) ^ (2 / η)) ^ (η / 2) := by
                rw [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη0.ne'],
                  Real.rpow_one]
          _ ≤ (Real.log x) ^ (η / 2) := Real.rpow_le_rpow (by positivity) h1 (by linarith)
      rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hlogx_pos (η / 2))]
      have h3 := (div_le_iff₀ (mul_pos hε hhα)).mp h2
      linarith
    have hexp : (Real.log x) ^ (η / 2) * (Real.log x) ^ (-(1 / 2 : ℝ) + η) =
        (Real.log x) ^ (-(η / 2)) * (Real.log x) ^ (-κ') := by
      rw [← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
      congr 1; dsimp only [η]; ring
    calc CH * (6 : ℝ) ^ D.primeFactors.card * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)
        ≤ CH * (K₆ * (Real.log x) ^ (η / 2)) * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η) := by
          have h1 := mul_le_mul_of_nonneg_left h6_bd hCH_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hxpos.le) (by positivity)
      _ = (CH * K₆ * (Real.log x) ^ (-(η / 2))) * (x * (Real.log x) ^ (-κ')) := by
          calc CH * (K₆ * (Real.log x) ^ (η / 2)) * x * (Real.log x) ^ (-(1 / 2 : ℝ) + η)
              = CH * K₆ * x * ((Real.log x) ^ (η / 2) * (Real.log x) ^ (-(1 / 2 : ℝ) + η)) := by ring
            _ = CH * K₆ * x * ((Real.log x) ^ (-(η / 2)) * (Real.log x) ^ (-κ')) := by rw [hexp]
            _ = (CH * K₆ * (Real.log x) ^ (-(η / 2))) * (x * (Real.log x) ^ (-κ')) := by ring
      _ ≤ ((ε / 2) * hα) * (x * (Real.log x) ^ (-κ')) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (ε / 2) * (hα * x * (Real.log x) ^ (-κ')) := by ring
      _ ≤ (ε / 2) * ((A.card : ℝ) * (hα * x / ((g : ℝ) * (D.totient : ℝ)))) :=
          mul_le_mul_of_nonneg_left hAV_ge (by linarith)
  -- Identify union-of-lifts sums with ∑ a ∈ A, ∑ u ≡ a [MOD D] sums!
  have hsum_ident : ∀ (F : ℕ → ℝ),
      (∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
        if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) then win.W (((n - 1 : ℕ) : ℝ) / x) * F n else 0) =
      ∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if u ≡ a [MOD D] then smoothWeight win α x g u * F (g * u + 1) else 0 :=
    fun F => union_of_lifts_sum_eq win hxpos hg hD hgD hg_smooth dLoc rLoc exclLoc hlocal F
  -- Combine: prime sum over A ≥ Λ_w sum over A - Hughes error ≥ |A| * (3/4 - ε) * V
  have hprime_sum_ge : (A.card : ℝ) * ((3 / 4 - ε) * (hα * x / ((g : ℝ) * (D.totient : ℝ)))) ≤
      ∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
        if u ≡ a [MOD D] ∧ (g * u + 1).Prime
        then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0 := by
    have h1 := hsum_ident (fun n => if n.Prime then Real.log (n : ℝ) else 0)
    have h2 := hsum_ident (fun n => lambdaW w n)
    have h1_L : (∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
          if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1) ∧ n.Prime
          then win.W (((n - 1 : ℕ) : ℝ) / x) * Real.log n else 0) =
        ∑ n ∈ Finset.Icc 2 (⌊x⌋₊ + 1),
          if inLift (n - 1) ∧ isSmooth (x ^ α) (n - 1)
          then win.W (((n - 1 : ℕ) : ℝ) / x) * (if n.Prime then Real.log n else 0) else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hA : inLift (n - 1) <;> by_cases hB : isSmooth (x ^ α) (n - 1) <;>
        by_cases hP : n.Prime <;> simp [hA, hB, hP]
    have h1_R : (∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
          if u ≡ a [MOD D] ∧ (g * u + 1).Prime
          then smoothWeight win α x g u * Real.log ((g * u + 1 : ℕ) : ℝ) else 0) =
        ∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
          if u ≡ a [MOD D] then smoothWeight win α x g u *
            (if (g * u + 1).Prime then Real.log ((g * u + 1 : ℕ) : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : u ≡ a [MOD D] <;> by_cases h2 : (g * u + 1).Prime <;> simp [h1, h2]
    have hpres_sum : (A.card : ℝ) * ((3 / 4 - ε / 2) * (hα * x / ((g : ℝ) * (D.totient : ℝ)))) ≤
        ∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
          if u ≡ a [MOD D] then smoothWeight win α x g u * lambdaW w (g * u + 1) else 0 := by
      calc (A.card : ℝ) * ((3 / 4 - ε / 2) * (hα * x / ((g : ℝ) * (D.totient : ℝ))))
          = ∑ _a ∈ A, (3 / 4 - ε / 2) * (hα * x / ((g : ℝ) * (D.totient : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A, ∑ u ∈ Finset.range (⌊x / g⌋₊ + 1),
              if u ≡ a [MOD D] then smoothWeight win α x g u * lambdaW w (g * u + 1) else 0 :=
            Finset.sum_le_sum fun a ha => hP_bd x hx_P' g D a hg hD h30D hgD hgD_bd (hA_cop a ha)
    have hH_lo := (abs_le.mp hH_app).1
    rw [h1_R, ← h1, ← h1_L]
    rw [← h2] at hpres_sum
    linarith
  exact exists_ge_of_sum_ge A hAne _ _ hprime_sum_ge

end

end Williams.Smooth
