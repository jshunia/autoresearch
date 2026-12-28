/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsAnalyticInputs
import WilliamsWindows
import AstraWilliamsFourier
import AstraWilliamsCorrection
import WilliamsPrefixes

/-!
# Section 5: Products of a prescribed length

This module formalizes Section 5 of *Infinitely many Williams numbers* from the
ERH Dirichlet character sum bound `HasDirichletCharBound` (Lemma 3.1, eq. (3.3)):

* **Finite abelian character extension (`exists_addChar_extension`)** and bijection
  between `DirichletCharacter ℂ M` and `AddChar (Additive (ZMod M)ˣ) ℂ`.
* **Lemma 5.1 (`lem_means_second_moment`)**: Granville–Soundararajan second moment
  on one progression `p ≡ t [MOD L]`, showing that characters of moduli `≤ exp(L₀)`
  with `|μ_T(χ)| ≥ 1/2` occupy at most `K₀ = ⌈32 x^δ⌉₊` equivalence classes modulo `L`,
  uniformly over all `T ⊆ P` with `|T| ≥ N / 2`.
* **Lemma 5.2 (`lem_prune_ratio_group`, eqs. (5.1)–(5.3))**: deletes primes dividing
  `M` or having `(Q_p, M) > 1` (via `AstraShunia.prefix_count`), proves the index bound
  `[G_t : D_T] ≤ 4 K₀`, and iteratively passes to dominant fibers to produce `S ⊆ P`
  with `|S| ≥ (1 - x^(-τ)) N`, `[G_t : D] ≤ 4 K₀`, and uniform gap
  `1 - |μ_S(χ)| ≥ x^(-3τ)` for every character nontrivial on `D`.
* **Lemma 5.3 (`lem_sample_pair_coverage`, eqs. (5.4)–(5.5))**: Cauchy–Schwarz chord
  contraction and Fourier Markov bound showing that drawing `s ∈ [x^(2γ), 2 x^(2γ)]`
  ordered pairs from `S²` covers the coset `p₀^s D` with probability `1 - o(1)`.
* **Lemma 5.4 (`lem_delete_sublist`)**: finite deletion lemma via
  `AstraShunia.retain_identity_coset` showing fewer than `[G : H]` labels need be
  discarded to land in `H`.
-/

namespace Williams.ProductGroup

open Finset BigOperators Additive AstraShunia Williams.Analytic Williams.Windows
open Classical

noncomputable section

/-! ### Part 1: Finite abelian character extension and `DirichletCharacter` / `AddChar` bridge -/

/-- Complex unit norm of a `DirichletCharacter ℂ m` on a unit. -/
lemma dirichlet_norm_eq_one_of_isUnit {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {a : ZMod m} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  have hpow : χ a ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← map_pow, ← ha.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
      Units.val_one, map_one]
  have h1 : ‖χ a‖ ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod m)ˣ := Fintype.card_pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ a‖ ^ Fintype.card (ZMod m)ˣ < 1 ^ Fintype.card (ZMod m)ˣ :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
    rw [one_pow] at this; linarith
  · have : (1 : ℝ) ^ Fintype.card (ZMod m)ˣ < ‖χ a‖ ^ Fintype.card (ZMod m)ˣ :=
      pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
    rw [one_pow] at this; linarith

/-- Every `DirichletCharacter ℂ m` has norm at most `1`. -/
lemma dirichlet_norm_le_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · rw [dirichlet_norm_eq_one_of_isUnit χ ha]
  · rw [MulChar.map_nonunit χ ha, norm_zero]; exact zero_le_one

/-- For `χ : DirichletCharacter ℂ m`, `(χ⁻¹) a = starRingEnd ℂ (χ a)`. -/
lemma dirichlet_inv_apply {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    (χ⁻¹) a = starRingEnd ℂ (χ a) := by
  by_cases ha : IsUnit a
  · have hmul : (χ⁻¹) a * χ a = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply ha]
    have hnorm : ‖χ a‖ = 1 := dirichlet_norm_eq_one_of_isUnit χ ha
    have hne : χ a ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; norm_num at hnorm
    have hconj : starRingEnd ℂ (χ a) * χ a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    exact mul_right_cancel₀ hne (hmul.trans hconj.symm)
  · rw [MulChar.map_nonunit χ⁻¹ ha, MulChar.map_nonunit χ ha, map_zero]

lemma dirichlet_pow_apply {M : ℕ} (χ : DirichletCharacter ℂ M) (k : ℕ) {a : ZMod M} (ha : IsUnit a) :
    (χ ^ k) a = (χ a) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, MulChar.one_apply ha]
  | succ k ih => rw [pow_succ, pow_succ, MulChar.mul_apply, ih]

/-- Convert a `DirichletCharacter ℂ M` to an `AddChar (Additive (ZMod M)ˣ) ℂ`. -/
def dirichletToAddChar {M : ℕ} (χ : DirichletCharacter ℂ M) :
    AddChar (Additive (ZMod M)ˣ) ℂ where
  toFun x := χ ((Additive.toMul x : (ZMod M)ˣ) : ZMod M)
  map_zero_eq_one' := by
    change χ ((1 : (ZMod M)ˣ) : ZMod M) = 1
    simp
  map_add_eq_mul' x y := by
    change χ (((Additive.toMul x * Additive.toMul y : (ZMod M)ˣ) : ZMod M)) =
      χ ((Additive.toMul x : (ZMod M)ˣ) : ZMod M) * χ ((Additive.toMul y : (ZMod M)ˣ) : ZMod M)
    rw [Units.val_mul, map_mul]

/-- Convert an `AddChar (Additive (ZMod M)ˣ) ℂ` to a `DirichletCharacter ℂ M`. -/
def addCharToDirichlet {M : ℕ} [NeZero M] (ψ : AddChar (Additive (ZMod M)ˣ) ℂ) :
    DirichletCharacter ℂ M :=
  MulChar.ofUnitHom
    { toFun := fun u => Units.mk0 (ψ (ofMul u)) (fun h0 => by
        have h := ψ.norm_apply (ofMul u)
        rw [h0, norm_zero] at h; norm_num at h)
      map_one' := by ext; simp [ofMul_one]
      map_mul' := fun u v => by ext; simp [ofMul_mul, ψ.map_add_eq_mul] }

@[simp]
lemma dirichletToAddChar_apply {M : ℕ} (χ : DirichletCharacter ℂ M) (u : (ZMod M)ˣ) :
    dirichletToAddChar χ (ofMul u) = χ (u : ZMod M) := rfl

@[simp]
lemma addCharToDirichlet_apply_unit {M : ℕ} [NeZero M]
    (ψ : AddChar (Additive (ZMod M)ˣ) ℂ) (u : (ZMod M)ˣ) :
    addCharToDirichlet ψ (u : ZMod M) = ψ (ofMul u) := by
  simp [addCharToDirichlet, MulChar.ofUnitHom_eq]

lemma dirichletToAddChar_addCharToDirichlet {M : ℕ} [NeZero M]
    (ψ : AddChar (Additive (ZMod M)ˣ) ℂ) :
    dirichletToAddChar (addCharToDirichlet ψ) = ψ := by
  ext x
  have hx : x = ofMul (Additive.toMul x) := rfl
  rw [hx, dirichletToAddChar_apply, addCharToDirichlet_apply_unit]

lemma addCharToDirichlet_dirichletToAddChar {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) :
    addCharToDirichlet (dirichletToAddChar χ) = χ := by
  ext u
  rw [addCharToDirichlet_apply_unit, dirichletToAddChar_apply]

/-- One-step character extension: adjoining a single element `g` to a subgroup `H ≤ G`
of a finite abelian group `G`. -/
private lemma exists_addChar_extension_one {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (g : G) (ψ : AddChar (Additive H) ℂ) :
    ∃ ψ' : AddChar (Additive (H ⊔ Subgroup.zpowers g : Subgroup G)) ℂ,
      ∀ h : H, ψ' (ofMul ⟨h.1, (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g) h.2⟩) = ψ (ofMul h) := by
  -- Let m be the order of g in G ⧸ H (positive since G is finite)
  let qg : G ⧸ H := QuotientGroup.mk g
  let m : ℕ := orderOf qg
  have hm_pos : 0 < m := orderOf_pos qg
  have hgm_mem : g ^ m ∈ H := by
    have h1 : qg ^ m = 1 := pow_orderOf_eq_one qg
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  -- Take an m-th root w of z = ψ(g^m) on the unit circle
  let z : ℂ := ψ (ofMul ⟨g ^ m, hgm_mem⟩)
  have hz_norm : ‖z‖ = 1 := ψ.norm_apply _
  have hz_eq : z = Complex.exp (Complex.arg z * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz_norm, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  let w : ℂ := Complex.exp ((Complex.arg z / (m : ℝ)) * Complex.I)
  have hwm : w ^ m = z := by
    rw [hz_eq, ← Complex.exp_nat_mul]
    congr 1
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    push_cast
    field_simp [hm_ne]
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  -- Every element of H ⊔ zpowers g has the form h * g^k with h ∈ H, k ∈ ℤ
  have hmem_iff : ∀ x : G, x ∈ H ⊔ Subgroup.zpowers g ↔ ∃ (h : H) (k : ℤ), x = h.1 * g ^ k := by
    intro x
    rw [Subgroup.mem_sup]
    constructor
    · rintro ⟨h, hh, y, hy, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨⟨h, hh⟩, k, rfl⟩
    · rintro ⟨h, k, rfl⟩
      exact ⟨h.1, h.2, g ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, rfl⟩
  -- Well-definedness of h * g^k ↦ ψ(h) * w^k
  have hwd : ∀ (h₁ h₂ : H) (k₁ k₂ : ℤ),
      h₁.1 * g ^ k₁ = h₂.1 * g ^ k₂ → ψ (ofMul h₁) * w ^ k₁ = ψ (ofMul h₂) * w ^ k₂ := by
    intro h₁ h₂ k₁ k₂ hEq
    have hgk : g ^ (k₁ - k₂) ∈ H := by
      have h1 : g ^ (k₁ - k₂) = h₁.1⁻¹ * h₂.1 := by
        rw [zpow_sub, eq_inv_mul_iff_mul_eq]
        calc h₁.1 * (g ^ k₁ * (g ^ k₂)⁻¹) = (h₁.1 * g ^ k₁) * (g ^ k₂)⁻¹ := by group
          _ = (h₂.1 * g ^ k₂) * (g ^ k₂)⁻¹ := by rw [hEq]
          _ = h₂.1 := by group
      rw [h1]
      exact H.mul_mem (H.inv_mem h₁.2) h₂.2
    have hq_pow : qg ^ (k₁ - k₂) = 1 := by
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]; exact hgk
    have hm_dvd : (m : ℤ) ∣ k₁ - k₂ := orderOf_dvd_iff_zpow_eq_one.mpr hq_pow
    obtain ⟨q, hq⟩ := hm_dvd
    have hh_eq : h₂ = h₁ * ⟨g ^ m, hgm_mem⟩ ^ q := by
      ext
      simp only [Subgroup.coe_mul, Subgroup.coe_zpow]
      rw [← zpow_natCast g m, ← zpow_mul, ← hq, zpow_sub]
      calc h₂.1 = (h₂.1 * g ^ k₂) * (g ^ k₂)⁻¹ := by group
        _ = (h₁.1 * g ^ k₁) * (g ^ k₂)⁻¹ := by rw [← hEq]
        _ = h₁.1 * (g ^ k₁ * (g ^ k₂)⁻¹) := by group
    have hψ_eq : ψ (ofMul h₂) = ψ (ofMul h₁) * z ^ q := by
      rw [hh_eq, ofMul_mul, ψ.map_add_eq_mul, ofMul_zpow, AddChar.map_zsmul_eq_zpow]
    have hw_rel : w ^ k₁ = w ^ k₂ * z ^ q := by
      have hk1 : k₁ = k₂ + (m : ℤ) * q := by linarith
      rw [hk1, zpow_add₀ hw_ne, zpow_mul, zpow_natCast, hwm]
    rw [hψ_eq, hw_rel]; ring
  let f : (H ⊔ Subgroup.zpowers g : Subgroup G) → ℂ := fun x =>
    let hex := (hmem_iff x.1).mp x.2
    ψ (ofMul hex.choose) * w ^ hex.choose_spec.choose
  have hf_eq : ∀ (x : (H ⊔ Subgroup.zpowers g : Subgroup G)) (h : H) (k : ℤ),
      x.1 = h.1 * g ^ k → f x = ψ (ofMul h) * w ^ k := by
    intro x h k hxk
    dsimp only [f]
    exact hwd _ h _ k (((hmem_iff x.1).mp x.2).choose_spec.choose_spec.symm.trans hxk)
  refine ⟨{
    toFun := fun a => f (Additive.toMul a)
    map_zero_eq_one' := by
      have h1 : ((1 : (H ⊔ Subgroup.zpowers g : Subgroup G)) : G) = (1 : H).1 * g ^ (0 : ℤ) := by simp
      change f 1 = 1
      rw [hf_eq 1 1 0 h1, ofMul_one, ψ.map_zero_eq_one, zpow_zero, mul_one]
    map_add_eq_mul' := fun a b => by
      change f (Additive.toMul a * Additive.toMul b) = f (Additive.toMul a) * f (Additive.toMul b)
      obtain ⟨h₁, k₁, hk₁⟩ := (hmem_iff (Additive.toMul a).1).mp (Additive.toMul a).2
      obtain ⟨h₂, k₂, hk₂⟩ := (hmem_iff (Additive.toMul b).1).mp (Additive.toMul b).2
      have hmul : (Additive.toMul a * Additive.toMul b : (H ⊔ Subgroup.zpowers g : Subgroup G)).1 =
          (h₁ * h₂).1 * g ^ (k₁ + k₂) := by
        simp only [Subgroup.coe_mul, hk₁, hk₂, zpow_add]
        ac_rfl
      rw [hf_eq _ h₁ k₁ hk₁, hf_eq _ h₂ k₂ hk₂, hf_eq _ (h₁ * h₂) (k₁ + k₂) hmul,
        ofMul_mul, ψ.map_add_eq_mul, zpow_add₀ hw_ne]
      ring
  }, fun h => ?_⟩
  change f ⟨h.1, (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g) h.2⟩ = ψ (ofMul h)
  rw [hf_eq ⟨h.1, (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g) h.2⟩ h 0 (by simp), zpow_zero, mul_one]

/-- **Character extension for finite abelian groups**: every complex character of a subgroup
`H ≤ G` extends to a complex character of `G`. -/
theorem exists_addChar_extension {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (ψ : AddChar (Additive H) ℂ) :
    ∃ χ : AddChar (Additive G) ℂ, ∀ h : H, χ (ofMul h.1) = ψ (ofMul h) := by
  -- Strong induction on the complement size Fintype.card G - Fintype.card H
  suffices ∀ n : ℕ, ∀ (K : Subgroup G), Fintype.card G - Fintype.card K ≤ n →
      ∀ (φ : AddChar (Additive K) ℂ),
        ∃ χ : AddChar (Additive G) ℂ, ∀ k : K, χ (ofMul k.1) = φ (ofMul k) from
    this (Fintype.card G - Fintype.card H) H le_rfl ψ
  intro n
  induction n with
  | zero =>
    intro K hK φ
    have hcard : Fintype.card K = Fintype.card G :=
      le_antisymm (Fintype.card_subtype_le _) (by omega)
    have htop : ∀ g : G, g ∈ K := by
      have hsub : (Finset.univ.filter (fun g : G => g ∈ K)).card = (Finset.univ : Finset G).card := by
        simpa [Fintype.card_subtype] using hcard
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hsub.symm)
      intro g
      have hg : g ∈ Finset.univ.filter (fun g : G => g ∈ K) := by rw [heq]; exact Finset.mem_univ g
      exact (Finset.mem_filter.mp hg).2
    refine ⟨{
      toFun := fun x => φ (ofMul ⟨Additive.toMul x, htop _⟩)
      map_zero_eq_one' := by
        change φ (ofMul (1 : K)) = 1; rw [ofMul_one, φ.map_zero_eq_one]
      map_add_eq_mul' := fun x y => by
        change φ (ofMul (⟨Additive.toMul x, htop _⟩ * ⟨Additive.toMul y, htop _⟩ : K)) = _
        rw [ofMul_mul, φ.map_add_eq_mul]
    }, fun k => rfl⟩
  | succ n ih =>
    intro K hK φ
    by_cases htop : ∀ g : G, g ∈ K
    · refine ⟨{
        toFun := fun x => φ (ofMul ⟨Additive.toMul x, htop _⟩)
        map_zero_eq_one' := by
          change φ (ofMul (1 : K)) = 1; rw [ofMul_one, φ.map_zero_eq_one]
        map_add_eq_mul' := fun x y => by
          change φ (ofMul (⟨Additive.toMul x, htop _⟩ * ⟨Additive.toMul y, htop _⟩ : K)) = _
          rw [ofMul_mul, φ.map_add_eq_mul]
      }, fun k => rfl⟩
    · push Not at htop
      obtain ⟨g, hg⟩ := htop
      let K' : Subgroup G := K ⊔ Subgroup.zpowers g
      have hstrict : Fintype.card K < Fintype.card K' := by
        have hsub : (Finset.univ.filter (fun x : G => x ∈ K)) ⊂
            (Finset.univ.filter (fun x : G => x ∈ K')) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun hEq => ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              (le_sup_left : K ≤ K ⊔ Subgroup.zpowers g) (Finset.mem_filter.mp hx).2⟩
          · have hgK' : g ∈ Finset.univ.filter (fun x : G => x ∈ K') :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ g,
                (le_sup_right : Subgroup.zpowers g ≤ K ⊔ Subgroup.zpowers g) (Subgroup.mem_zpowers g)⟩
            rw [← hEq] at hgK'
            exact hg (Finset.mem_filter.mp hgK').2
        simpa [Fintype.card_subtype] using Finset.card_lt_card hsub
      obtain ⟨φ', hφ'⟩ := exists_addChar_extension_one K g φ
      obtain ⟨χ, hχ⟩ := ih K' (by omega) φ'
      exact ⟨χ, fun k => by rw [hχ ⟨k.1, (le_sup_left : K ≤ K ⊔ Subgroup.zpowers g) k.2⟩, hφ' k]⟩

/-- The number of complex characters of a finite abelian group `G` that are trivial on a
subgroup `H ≤ G` equals the index `[G : H]` (`Nat.card (G ⧸ H)`). -/
theorem card_addChar_trivial_on_eq_index {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) :
    ((Finset.univ : Finset (AddChar (Additive G) ℂ)).filter
      (fun χ => ∀ h ∈ H, χ (ofMul h) = 1)).card = H.index := by
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  -- Bijection between AddChar (Additive (G ⧸ H)) ℂ and characters of G trivial on H
  let lift : AddChar (Additive (G ⧸ H)) ℂ → AddChar (Additive G) ℂ := fun ψ =>
    { toFun := fun x => ψ (ofMul (QuotientGroup.mk (Additive.toMul x)))
      map_zero_eq_one' := by
        change ψ (ofMul (QuotientGroup.mk (1 : G))) = 1
        simp [QuotientGroup.mk_one, ofMul_one]
      map_add_eq_mul' := fun x y => by
        change ψ (ofMul (QuotientGroup.mk (Additive.toMul x * Additive.toMul y))) = _
        rw [QuotientGroup.mk_mul, ofMul_mul, ψ.map_add_eq_mul] }
  have hinj : Function.Injective lift := by
    intro ψ₁ ψ₂ hEq
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have h1 := congrArg (fun f => f (ofMul g)) hEq
    exact h1
  have himg : (Finset.univ : Finset (AddChar (Additive (G ⧸ H)) ℂ)).image lift =
      (Finset.univ : Finset (AddChar (Additive G) ℂ)).filter (fun χ => ∀ h ∈ H, χ (ofMul h) = 1) := by
    ext χ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨ψ, rfl⟩ h hh
      change ψ (ofMul (QuotientGroup.mk h : G ⧸ H)) = 1
      rw [(QuotientGroup.eq_one_iff h).mpr hh, ofMul_one, ψ.map_zero_eq_one]
    · intro htriv
      -- Descent to G ⧸ H
      let f : G ⧸ H → ℂ := Quotient.lift (fun g => χ (ofMul g)) (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply).mp hrel
        have h1 : χ (ofMul (g₁⁻¹ * g₂)) = 1 := htriv _ hmem
        rw [ofMul_mul, χ.map_add_eq_mul] at h1
        have h2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        rw [h2, ofMul_mul, χ.map_add_eq_mul, htriv _ hmem, mul_one])
      refine ⟨{
        toFun := fun q => f (Additive.toMul q)
        map_zero_eq_one' := by
          change f (QuotientGroup.mk (1 : G)) = 1
          change χ (ofMul (1 : G)) = 1
          rw [ofMul_one, χ.map_zero_eq_one]
        map_add_eq_mul' := fun q₁ q₂ => by
          obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective (Additive.toMul q₁)
          obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective (Additive.toMul q₂)
          change f (Additive.toMul q₁ * Additive.toMul q₂) = f (Additive.toMul q₁) * f (Additive.toMul q₂)
          rw [← hg₁, ← hg₂, ← QuotientGroup.mk_mul]
          change χ (ofMul (g₁ * g₂)) = χ (ofMul g₁) * χ (ofMul g₂)
          rw [ofMul_mul, χ.map_add_eq_mul]
      }, ?_⟩
      ext x
      rfl
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, AddChar.card_eq,
    Fintype.card_additive, Subgroup.index, ← Fintype.card_eq_nat_card]

/-! ### Part 2: Character equivalence modulo `L` and Lemma 5.1 (second moment on one progression) -/

/-- Two Dirichlet characters `χ₁` (mod `m₁`) and `χ₂` (mod `m₂`) are equivalent modulo `L`
if on the common modulus `m₁ * m₂ * L` their quotient is induced by a character modulo `L`. -/
def CharEquivMod (L : ℕ) {m₁ m₂ : ℕ} (χ₁ : DirichletCharacter ℂ m₁)
    (χ₂ : DirichletCharacter ℂ m₂) : Prop :=
  ∃ ψ : DirichletCharacter ℂ L,
    χ₁.changeLevel (dvd_mul_of_dvd_left (dvd_mul_right m₁ m₂) L) =
      χ₂.changeLevel (dvd_mul_of_dvd_left (dvd_mul_left m₂ m₁) L) *
        ψ.changeLevel (dvd_mul_left L (m₁ * m₂))

/-- Character mean `μ_T(χ) = |T|⁻¹ ∑_{p ∈ T} χ(p)` (Section 5.1). -/
def charMean (T : Finset ℕ) {m : ℕ} (χ : DirichletCharacter ℂ m) : ℂ :=
  ((T.card : ℝ) : ℂ)⁻¹ * ∑ p ∈ T, χ (p : ZMod m)

/-- Number of distinct prime divisors of a positive integer `n` is at most `2 * log n`. -/
lemma primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℕ) ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hpowR : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

/-- Count of integers `n ∈ (x/2, x]` with `n ≡ t [MOD L]` is at most `x / L + 1`. -/
lemma progression_prime_count_le {x : ℝ} (hx : 1 ≤ x) {L t : ℕ} (hL : 0 < L) :
    ((((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
      (fun (p : ℕ) => x / 2 < (p : ℝ) ∧ p ≡ t [MOD L])).card : ℝ) ≤ x / (L : ℝ) + 1 := by
  set S := ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
    (fun (p : ℕ) => x / 2 < (p : ℝ) ∧ p ≡ t [MOD L])
  have hcard : S.card ≤ ⌊x⌋₊ / L + 1 := by
    calc S.card
        ≤ (Finset.range (⌊x⌋₊ / L + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun p => p / L) (fun p hp => ?_) (fun p hp q hq hEq => ?_)
          · have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
          · have hpm := (Finset.mem_filter.mp hp).2.2
            have hqm := (Finset.mem_filter.mp hq).2.2
            have hmod : p % L = q % L := hpm.trans hqm.symm
            dsimp only at hEq
            exact (Nat.mod_add_div p L).symm.trans
              (by rw [hmod, hEq]; exact Nat.mod_add_div q L)
      _ = ⌊x⌋₊ / L + 1 := Finset.card_range _
  have hdiv : ((⌊x⌋₊ / L : ℕ) : ℝ) ≤ x / (L : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hL)]
    have h1 : (⌊x⌋₊ / L) * L ≤ ⌊x⌋₊ := Nat.div_mul_le_self _ _
    have h2 : ((⌊x⌋₊ / L : ℕ) : ℝ) * (L : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith only [hx]))
  have hcast : (S.card : ℝ) ≤ ((⌊x⌋₊ / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith only [hcast, hdiv]

/-- Off-diagonal cross-term bound in Lemma 5.1: for two inequivalent characters `χ₁, χ₂`
of moduli `m₁, m₂` (`NeZero m₁, NeZero m₂, NeZero L`), the sum over primes `p ∈ (x/2, x]`
with `p ≡ t [MOD L]` is bounded by the ERH character-sum bound plus the primes dividing
`m₁ * m₂ * L`. -/
private lemma cross_term_bound
    {C : ℝ} (hC : 0 < C)
    (hERH : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ y : ℝ, 10 ≤ y →
      ‖∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod m)‖ ≤
        C * Real.sqrt y * (Real.log y) ^ 3 * Real.log ((m : ℝ) * y))
    {x : ℝ} (hx : 20 ≤ x)
    {L t m₁ m₂ : ℕ} [NeZero L] [NeZero m₁] [NeZero m₂]
    (htL : Nat.Coprime t L)
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂)
    (hineq : ¬ CharEquivMod L χ₁ χ₂) :
    ‖∑ p ∈ ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
        (fun (p : ℕ) => x / 2 < (p : ℝ) ∧ p ≡ t [MOD L]),
        χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂))‖ ≤
      2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m₁ * m₂ * L : ℕ) * x) +
        4 * Real.log ((m₁ * m₂ * L : ℕ) : ℝ) := by
  have hxpos : 0 < x := by linarith only [hx]
  have hx2 : 10 ≤ x / 2 := by linarith only [hx]
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hm1_pos : 0 < m₁ := Nat.pos_of_ne_zero (NeZero.ne m₁)
  have hm2_pos : 0 < m₂ := Nat.pos_of_ne_zero (NeZero.ne m₂)
  set Q : ℕ := m₁ * m₂ * L
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos hm1_pos hm2_pos) hL_pos
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  have hφ_pos : 0 < L.totient := Nat.totient_pos.mpr hL_pos
  have hφ_neC : (L.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
  have ht_unit : IsUnit (t : ZMod L) := (ZMod.isUnit_iff_coprime t L).mpr htL
  -- Domain of all primes in (x/2, x]
  set P_int := ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter (fun (p : ℕ) => x / 2 < (p : ℝ))
  -- Expand progression indicator p ≡ t [MOD L] using orthogonality mod L
  have hexpand :
      (∑ p ∈ ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
          (fun (p : ℕ) => x / 2 < (p : ℝ) ∧ p ≡ t [MOD L]),
          χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂))) =
      (L.totient : ℂ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ L,
          ψ ((t : ZMod L)⁻¹) *
            ∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) := by
    have hfilt : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
          (fun (p : ℕ) => x / 2 < (p : ℝ) ∧ p ≡ t [MOD L]) =
        P_int.filter (fun p => p ≡ t [MOD L]) := by
      ext p; simp only [P_int, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    have hmul :
        (∑ p ∈ P_int, if p ≡ t [MOD L] then χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) else 0) *
          (L.totient : ℂ) =
        ∑ ψ : DirichletCharacter ℂ L, ψ ((t : ZMod L)⁻¹) *
          ∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) := by
      rw [Finset.sum_mul]
      calc ∑ p ∈ P_int,
            (if p ≡ t [MOD L] then χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) else 0) *
              (L.totient : ℂ)
          = ∑ p ∈ P_int, (χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂))) *
              (if (t : ZMod L) = (p : ZMod L) then (L.totient : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have hiff : p ≡ t [MOD L] ↔ (t : ZMod L) = (p : ZMod L) := by
              rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm]
            by_cases h : p ≡ t [MOD L]
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (mt hiff.mpr h), zero_mul, mul_zero]
        _ = ∑ p ∈ P_int, (χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂))) *
              (∑ ψ : DirichletCharacter ℂ L, ψ ((t : ZMod L)⁻¹) * ψ (p : ZMod L)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := L) ht_unit (p : ZMod L)]
        _ = _ := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun p _ => by ring
    rw [← hmul, mul_comm _ (L.totient : ℂ), inv_mul_cancel_left₀ hφ_neC]
  -- For each ψ mod L, bound the inner sum using the nonprincipal character ξ_ψ mod Q
  have hinner : ∀ ψ : DirichletCharacter ℂ L,
      ‖∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖ ≤
        2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((Q : ℝ) * x) +
          4 * Real.log (Q : ℝ) := by
    intro ψ
    have hd1 : m₁ ∣ Q := dvd_mul_of_dvd_left (dvd_mul_right m₁ m₂) L
    have hd2 : m₂ ∣ Q := dvd_mul_of_dvd_left (dvd_mul_left m₂ m₁) L
    have hdL : L ∣ Q := dvd_mul_left L (m₁ * m₂)
    let ξ : DirichletCharacter ℂ Q :=
      χ₁.changeLevel hd1 * (χ₂.changeLevel hd2)⁻¹ * ψ.changeLevel hdL
    have hξ_ne : ξ ≠ 1 := by
      intro h1
      apply hineq
      refine ⟨ψ⁻¹, ?_⟩
      have hmul : χ₁.changeLevel hd1 * (χ₂.changeLevel hd2)⁻¹ * ψ.changeLevel hdL = 1 := h1
      have h2 : χ₁.changeLevel hd1 = (χ₂.changeLevel hd2) * (ψ.changeLevel hdL)⁻¹ := by
        calc χ₁.changeLevel hd1
            = (χ₁.changeLevel hd1 * (χ₂.changeLevel hd2)⁻¹ * ψ.changeLevel hdL) *
                ((χ₂.changeLevel hd2) * (ψ.changeLevel hdL)⁻¹) := by
              rw [mul_assoc (χ₁.changeLevel hd1 * (χ₂.changeLevel hd2)⁻¹),
                mul_left_comm (ψ.changeLevel hdL), mul_inv_cancel, mul_one,
                mul_assoc, inv_mul_cancel, mul_one]
          _ = 1 * ((χ₂.changeLevel hd2) * (ψ.changeLevel hdL)⁻¹) := by rw [hmul]
          _ = (χ₂.changeLevel hd2) * (ψ.changeLevel hdL)⁻¹ := one_mul _
      rw [← map_inv (DirichletCharacter.changeLevel hdL) ψ] at h2
      exact h2
    -- Pointwise agreement on p coprime to Q
    have hcop_eq : ∀ p : ℕ, Nat.Coprime p Q →
        χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) = ξ (p : ZMod Q) := by
      intro p hpQ
      have hpQ_int : IsCoprime (p : ℤ) Q := (Nat.isCoprime_iff_coprime.mpr hpQ)
      have h1 : (χ₁.changeLevel hd1) (p : ZMod Q) = χ₁ (p : ZMod m₁) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ hd1 hpQ_int
      have h2 : (χ₂.changeLevel hd2) (p : ZMod Q) = χ₂ (p : ZMod m₂) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ hd2 hpQ_int
      have h3 : (ψ.changeLevel hdL) (p : ZMod Q) = ψ (p : ZMod L) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdL hpQ_int
      dsimp only [ξ]
      rw [MulChar.mul_apply, MulChar.mul_apply, dirichlet_inv_apply, h1, h2, h3]
    -- Compare sum of original terms with sum of ξ(p)
    have hdiff_bd :
        ‖(∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)) -
          (∑ p ∈ P_int, ξ (p : ZMod Q))‖ ≤ 4 * Real.log (Q : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_zero : ∀ p ∈ P_int, p ∉ Q.primeFactors →
          χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q) = 0 := by
        intro p hp hnot
        have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hcop : Nat.Coprime p Q := hpr.coprime_iff_not_dvd.mpr fun hd =>
          hnot (Nat.mem_primeFactors.mpr ⟨hpr, hd, hQ_pos.ne'⟩)
        rw [hcop_eq p hcop, sub_self]
      have hterm_le : ∀ p ∈ P_int,
          ‖χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q)‖ ≤ 2 := by
        intro p _
        calc ‖χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q)‖
            ≤ ‖χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖ + ‖ξ (p : ZMod Q)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (by
              rw [norm_mul, norm_mul, Complex.norm_conj]
              have h1 := dirichlet_norm_le_one χ₁ (p : ZMod m₁)
              have h2 := dirichlet_norm_le_one χ₂ (p : ZMod m₂)
              have h3 := dirichlet_norm_le_one ψ (p : ZMod L)
              exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
                (by norm_num)).trans (by norm_num)) (dirichlet_norm_le_one ξ _)
          _ = 2 := by norm_num
      have hsum_eq :
          (∑ p ∈ P_int, (χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q))) =
          ∑ p ∈ P_int ∩ Q.primeFactors,
            (χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q)) := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
        exact hsub_zero p hp fun hQ => hnot (Finset.mem_inter.mpr ⟨hp, hQ⟩)
      rw [hsum_eq]
      calc ‖∑ p ∈ P_int ∩ Q.primeFactors,
              (χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q))‖
          ≤ ∑ p ∈ P_int ∩ Q.primeFactors,
              ‖χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L) - ξ (p : ZMod Q)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _p ∈ P_int ∩ Q.primeFactors, (2 : ℝ) :=
            Finset.sum_le_sum fun p hp => hterm_le p (Finset.mem_inter.mp hp).1
        _ = ((P_int ∩ Q.primeFactors).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q.primeFactors.card : ℝ) * 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by norm_num)
        _ ≤ (2 * Real.log (Q : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log hQ_pos) (by norm_num)
        _ = 4 * Real.log (Q : ℝ) := by ring
    -- Bound ∑_{p ∈ P_int} ξ(p) as difference of two prefix sums (at x and x/2)
    have hsplit_int :
        P_int = (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime \
          (Finset.range (⌊x / 2⌋₊ + 1)).filter Nat.Prime := by
      ext p
      simp only [P_int, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hgt⟩
        refine ⟨⟨hp1, hp2⟩, fun ⟨hlt, _⟩ => ?_⟩
        have hle : p ≤ ⌊x / 2⌋₊ := by omega
        have hleR : (p : ℝ) ≤ x / 2 := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
        linarith only [hgt, hleR]
      · rintro ⟨⟨hp1, hp2⟩, hnot⟩
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        have hgt : ⌊x / 2⌋₊ < p := by
          by_contra hle; push Not at hle
          exact hnot ⟨by omega, hp2⟩
        have h1 : x / 2 < (⌊x / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
        have h2 : (⌊x / 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
        linarith only [h1, h2]
    have hsub_half : (Finset.range (⌊x / 2⌋₊ + 1)).filter Nat.Prime ⊆
        (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime := fun p hp => by
      obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
      have hfl : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith only [hx])
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hpr⟩
    have hsum_ξ :
        (∑ p ∈ P_int, ξ (p : ZMod Q)) =
          (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, ξ (p : ZMod Q)) -
          (∑ p ∈ (Finset.range (⌊x / 2⌋₊ + 1)).filter Nat.Prime, ξ (p : ZMod Q)) := by
      rw [hsplit_int, Finset.sum_sdiff_eq_sub hsub_half]
    have hξ_bd : ‖∑ p ∈ P_int, ξ (p : ZMod Q)‖ ≤
        2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((Q : ℝ) * x) := by
      rw [hsum_ξ]
      have h1 := hERH Q ξ hξ_ne x (by linarith only [hx])
      have h2 := hERH Q ξ hξ_ne (x / 2) hx2
      have h2_le : C * Real.sqrt (x / 2) * (Real.log (x / 2)) ^ 3 * Real.log ((Q : ℝ) * (x / 2)) ≤
          C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((Q : ℝ) * x) := by
        have hs : Real.sqrt (x / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith only [hx])
        have hl : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith only [hx2]) (by linarith only [hx])
        have hl0 : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith only [hx2])
        have hl3 : (Real.log (x / 2)) ^ 3 ≤ (Real.log x) ^ 3 := pow_le_pow_left₀ hl0 hl 3
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        have hlQ : Real.log ((Q : ℝ) * (x / 2)) ≤ Real.log ((Q : ℝ) * x) :=
          Real.log_le_log (by positivity) (by nlinarith only [hQ1, hx])
        have hlQ0 : 0 ≤ Real.log ((Q : ℝ) * (x / 2)) := Real.log_nonneg (by nlinarith only [hQ1, hx2])
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) hl3 (pow_nonneg hl0 3) (by positivity))
          hlQ hlQ0 (mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) (pow_nonneg (Real.log_nonneg (by linarith only [hx])) 3))
      calc ‖(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, ξ (p : ZMod Q)) -
              (∑ p ∈ (Finset.range (⌊x / 2⌋₊ + 1)).filter Nat.Prime, ξ (p : ZMod Q))‖
          ≤ ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, ξ (p : ZMod Q)‖ +
            ‖∑ p ∈ (Finset.range (⌊x / 2⌋₊ + 1)).filter Nat.Prime, ξ (p : ZMod Q)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith only [h1, h2, h2_le]
    have htri : ‖∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖ ≤
        ‖(∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)) -
          (∑ p ∈ P_int, ξ (p : ZMod Q))‖ + ‖∑ p ∈ P_int, ξ (p : ZMod Q)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        ((∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)) -
          (∑ p ∈ P_int, ξ (p : ZMod Q))) (∑ p ∈ P_int, ξ (p : ZMod Q))
    linarith only [htri, hdiff_bd, hξ_bd]
  -- Average over ψ : DirichletCharacter ℂ L
  rw [hexpand, norm_mul, norm_inv, Complex.norm_natCast]
  have hcard_L : (Finset.univ : Finset (DirichletCharacter ℂ L)).card = L.totient := by
    let e : DirichletCharacter ℂ L ≃ AddChar (Additive (ZMod L)ˣ) ℂ :=
      { toFun := dirichletToAddChar
        invFun := addCharToDirichlet
        left_inv := addCharToDirichlet_dirichletToAddChar
        right_inv := dirichletToAddChar_addCharToDirichlet }
    rw [Finset.card_univ, Fintype.card_congr e, AddChar.card_eq, Fintype.card_additive,
      ZMod.card_units_eq_totient]
  have hsum_le :
      ‖∑ ψ : DirichletCharacter ℂ L, ψ ((t : ZMod L)⁻¹) *
          ∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖ ≤
      (L.totient : ℝ) *
        (2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((Q : ℝ) * x) + 4 * Real.log (Q : ℝ)) := by
    calc ‖∑ ψ : DirichletCharacter ℂ L, ψ ((t : ZMod L)⁻¹) *
            ∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖
        ≤ ∑ ψ : DirichletCharacter ℂ L, ‖ψ ((t : ZMod L)⁻¹) *
            ∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ψ : DirichletCharacter ℂ L,
            (2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((Q : ℝ) * x) + 4 * Real.log (Q : ℝ)) := by
          refine Finset.sum_le_sum fun ψ _ => ?_
          rw [norm_mul]
          have hψ1 : ‖ψ ((t : ZMod L)⁻¹)‖ ≤ 1 := dirichlet_norm_le_one ψ _
          exact (mul_le_mul_of_nonneg_right hψ1 (norm_nonneg _)).trans (by rw [one_mul]; exact hinner ψ)
      _ = (L.totient : ℝ) * _ := by rw [Finset.sum_const, hcard_L, nsmul_eq_mul]
  have hQcast : ((m₁ * m₂ * L : ℕ) : ℝ) = (Q : ℝ) := rfl
  rw [hQcast]
  calc (L.totient : ℝ)⁻¹ * ‖∑ ψ : DirichletCharacter ℂ L, ψ ((t : ZMod L)⁻¹) *
          ∑ p ∈ P_int, χ₁ (p : ZMod m₁) * starRingEnd ℂ (χ₂ (p : ZMod m₂)) * ψ (p : ZMod L)‖
      ≤ (L.totient : ℝ)⁻¹ * ((L.totient : ℝ) *
          (2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((Q : ℝ) * x) + 4 * Real.log (Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hφ_pos.ne') _

/-- **Lemma 5.1 (`lem_means_second_moment`)**: uniform Granville–Soundararajan bound on
pairwise inequivalent characters modulo `L` of moduli `≤ exp(x^(5γ/4))` with
`‖μ_T(χ)‖ ≥ 1/2` on any `T ⊆ P` with `|T| ≥ x^(1 - δ) / (2 L)`.
Returns `l ≤ 32 * x ^ δ` (for `δ < 1/4` and `γ < 1/400000`). -/
theorem lem_means_second_moment
    (hChar : HasDirichletCharBound)
    {γ δ : ℝ} (_hγ0 : 0 < γ) (hγ_small : γ < 1 / 400000) (_hδ0 : 0 < δ) (hδ_small : δ < 1 / 10) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ L t : ℕ, 0 < L → (L : ℝ) ≤ x ^ (1 / 7 : ℝ) → Nat.Coprime t L →
          ∀ T : Finset ℕ,
            (∀ p ∈ T, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L]) →
            x ^ (1 - δ) / (2 * (L : ℝ)) ≤ (T.card : ℝ) →
            ∀ (l : ℕ) (m : Fin l → ℕ), (∀ i, 0 < m i) →
              (∀ i, Real.log (m i : ℝ) ≤ x ^ (5 * γ / 4)) →
              ∀ (χ : ∀ i : Fin l, DirichletCharacter ℂ (m i)),
                (∀ i j : Fin l, i ≠ j → ¬ CharEquivMod L (χ i) (χ j)) →
                (∀ i : Fin l, (1 / 2 : ℝ) ≤ ‖charMean T (χ i)‖) →
                (l : ℝ) ≤ 32 * x ^ δ := by
  obtain ⟨C, hC, hERH⟩ := hChar
  -- Choose x₀ so that the ERH cross-term error is ≤ x^(1 - δ) / (16 L)
  let K_err : ℝ := 16 * (10 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3 + 200) + 1
  let x₀ : ℝ := max 100 (K_err ^ (1 / (1 / 10 : ℝ)))
  refine ⟨x₀, le_max_left _ _, fun x hx L t hL hL_le htL T hT_mem hT_card l m hm hm_log χ hineq hmean => ?_⟩
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at this
  haveI : NeZero L := ⟨hL.ne'⟩
  haveI : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  by_cases hl0 : l = 0
  · rw [hl0, Nat.cast_zero]; positivity
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0)
  have hT_pos : (0 : ℝ) < (T.card : ℝ) :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hxpos _) (by positivity)) hT_card
  -- Rotate each character sum to the nonnegative real axis
  let S_i : Fin l → ℂ := fun i => ∑ p ∈ T, χ i (p : ZMod (m i))
  let z : Fin l → ℂ := fun i =>
    if h : S_i i = 0 then 1 else starRingEnd ℂ (S_i i) / (‖S_i i‖ : ℂ)
  have hz_norm : ∀ i : Fin l, ‖z i‖ = 1 := fun i => by
    dsimp only [z]; split_ifs with h
    · exact norm_one
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hz_rot : ∀ i : Fin l, (z i * S_i i).re = ‖S_i i‖ := fun i => by
    dsimp only [z]; split_ifs with h
    · rw [h, mul_zero, Complex.zero_re, norm_zero]
    · have h1 : starRingEnd ℂ (S_i i) / (‖S_i i‖ : ℂ) * S_i i = (‖S_i i‖ : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hn : (‖S_i i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
        push_cast
        rw [sq, mul_div_cancel_right₀ _ hn]
      rw [h1, Complex.ofReal_re]
  have hS_ge : ∀ i : Fin l, (T.card : ℝ) / 2 ≤ ‖S_i i‖ := fun i => by
    have h1 := hmean i
    dsimp only [charMean] at h1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hT_pos.le
    rw [mul_inv_cancel_left₀ hT_pos.ne'] at h2
    linarith only [h2]
  -- Step 1: Cauchy–Schwarz on p ∈ T gives l² |T| / 4 ≤ ∑_{p ∈ P_prog} ‖∑_i z_i χ_i(p)‖²
  set P_prog := ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
    (fun (p : ℕ) => x / 2 < (p : ℝ) ∧ p ≡ t [MOD L])
  have hT_sub : T ⊆ P_prog := fun p hp => by
    obtain ⟨hpr, hlo, hhi, hmod⟩ := hT_mem p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hhi)), hpr⟩, hlo, hmod⟩
  have hCS : (l : ℝ) ^ 2 * (T.card : ℝ) / 4 ≤
      ∑ p ∈ P_prog, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 := by
    have hlow_sum : (l : ℝ) * (T.card : ℝ) / 2 ≤
        ∑ p ∈ T, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ := by
      have h1 : (l : ℝ) * (T.card : ℝ) / 2 ≤ ∑ i : Fin l, ‖S_i i‖ := by
        calc (l : ℝ) * (T.card : ℝ) / 2
            = ∑ _i : Fin l, (T.card : ℝ) / 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ i : Fin l, ‖S_i i‖ := Finset.sum_le_sum fun i _ => hS_ge i
      have h2 : ∑ i : Fin l, ‖S_i i‖ = (∑ p ∈ T, ∑ i : Fin l, z i * χ i (p : ZMod (m i))).re := by
        simp_rw [← hz_rot, ← Complex.re_sum]
        congr 1
        dsimp only [S_i]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [h2, Complex.re_sum] at h1
      exact h1.trans (Finset.sum_le_sum fun p _ => Complex.re_le_norm _)
    have hsq := sq_sum_le_card_mul_sum_sq (s := T)
      (f := fun p => ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖)
    have hsq1 : ((l : ℝ) * (T.card : ℝ) / 2) ^ 2 ≤
        (T.card : ℝ) * ∑ p ∈ T, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hlow_sum 2).trans hsq
    have hsub_sum : ∑ p ∈ T, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 ≤
        ∑ p ∈ P_prog, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ => sq_nonneg _
    have hmul : (T.card : ℝ) * ((l : ℝ) ^ 2 * (T.card : ℝ) / 4) ≤
        (T.card : ℝ) * ∑ p ∈ P_prog, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 := by
      calc (T.card : ℝ) * ((l : ℝ) ^ 2 * (T.card : ℝ) / 4)
          = ((l : ℝ) * (T.card : ℝ) / 2) ^ 2 := by ring
        _ ≤ (T.card : ℝ) * ∑ p ∈ T, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 := hsq1
        _ ≤ _ := mul_le_mul_of_nonneg_left hsub_sum hT_pos.le
    exact le_of_mul_le_mul_left hmul hT_pos
  -- Step 2: Expand the squared norm on P_prog into diagonal + off-diagonal cross terms
  have hexp :
      (∑ p ∈ P_prog, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2) ≤
      (l : ℝ) * (2 * x / (L : ℝ)) +
        ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i,
          ‖∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))‖ := by
    have hC_eq :
        ((∑ p ∈ P_prog, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin l, ∑ j : Fin l,
          (z i * starRingEnd ℂ (z j)) *
            ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j))) := by
      push_cast
      have hterm : ∀ p ∈ P_prog,
          ((‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ : ℂ) ^ 2) =
          ∑ i : Fin l, ∑ j : Fin l,
            (z i * starRingEnd ℂ (z j)) * (χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))) := by
        intro p _
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hR_eq :
        (∑ p ∈ P_prog, ‖∑ i : Fin l, z i * χ i (p : ZMod (m i))‖ ^ 2) =
        ∑ i : Fin l, ∑ j : Fin l,
          ((z i * starRingEnd ℂ (z j)) *
            ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))).re := by
      have hre := congrArg Complex.re hC_eq
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      simp_rw [Complex.re_sum] at hre
      exact hre
    rw [hR_eq]
    have hdiag_le : ∀ i : Fin l,
        ((z i * starRingEnd ℂ (z i)) *
          ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ i (p : ZMod (m i)))).re ≤
        2 * x / (L : ℝ) := by
      intro i
      have h1 : ‖(z i * starRingEnd ℂ (z i)) *
          ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ i (p : ZMod (m i)))‖ ≤
          (P_prog.card : ℝ) := by
        rw [norm_mul, norm_mul, Complex.norm_conj, hz_norm i, one_mul, one_mul]
        calc ‖∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ i (p : ZMod (m i)))‖
            ≤ ∑ p ∈ P_prog, ‖χ i (p : ZMod (m i)) * starRingEnd ℂ (χ i (p : ZMod (m i)))‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ P_prog, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
              rw [norm_mul, Complex.norm_conj]
              have h := dirichlet_norm_le_one (χ i) (p : ZMod (m i))
              exact (mul_le_mul h h (norm_nonneg _) zero_le_one).trans (by norm_num)
          _ = (P_prog.card : ℝ) := by simp
      have hprog : (P_prog.card : ℝ) ≤ x / (L : ℝ) + 1 :=
        progression_prime_count_le (by linarith only [hx100]) (t := t) hL
      have h1_le : (1 : ℝ) ≤ x / (L : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr hL)]
        exact hL_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num : (1 / 7 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
      have h2x : x / (L : ℝ) + x / (L : ℝ) = 2 * x / (L : ℝ) := by ring
      exact (Complex.re_le_norm _).trans (h1.trans (by linarith only [hprog, h1_le, h2x]))
    calc ∑ i : Fin l, ∑ j : Fin l,
            ((z i * starRingEnd ℂ (z j)) *
              ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))).re
        = ∑ i : Fin l, (
            ((z i * starRingEnd ℂ (z i)) *
              ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ i (p : ZMod (m i)))).re +
            ∑ j ∈ Finset.univ.erase i,
              ((z i * starRingEnd ℂ (z j)) *
                ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))).re) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      _ = (∑ i : Fin l, ((z i * starRingEnd ℂ (z i)) *
              ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ i (p : ZMod (m i)))).re) +
          (∑ i : Fin l, ∑ j ∈ Finset.univ.erase i,
            ((z i * starRingEnd ℂ (z j)) *
              ∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))).re) :=
          Finset.sum_add_distrib
      _ ≤ (l : ℝ) * (2 * x / (L : ℝ)) +
          ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i,
            ‖∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))‖ := by
          refine add_le_add ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
          · calc _ ≤ ∑ _i : Fin l, (2 * x / (L : ℝ)) := Finset.sum_le_sum fun i _ => hdiag_le i
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_conj, hz_norm i, hz_norm j, one_mul, one_mul]
  -- Step 3: Bound each off-diagonal term by |T| / 8!
  have hoff_le : ∀ i : Fin l, ∀ j ∈ Finset.univ.erase i,
      ‖∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))‖ ≤ (T.card : ℝ) / 8 := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hct := cross_term_bound hC hERH (by linarith only [hx100]) htL (χ i) (χ j) (hineq i j hij)
    have hlogL : Real.log (L : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr hL)
        (hL_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num : (1 / 7 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])))
    have hlogQ : Real.log ((m i * m j * L : ℕ) : ℝ) ≤ 2 * x ^ (5 * γ / 4) + Real.log x := by
      have hcast : ((m i * m j * L : ℕ) : ℝ) = (m i : ℝ) * (m j : ℝ) * (L : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr (hm i).ne') (Nat.cast_ne_zero.mpr (hm j).ne'))
        (Nat.cast_ne_zero.mpr hL.ne'),
        Real.log_mul (Nat.cast_ne_zero.mpr (hm i).ne') (Nat.cast_ne_zero.mpr (hm j).ne')]
      linarith only [hm_log i, hm_log j, hlogL]
    have hlogQx : Real.log ((m i * m j * L : ℕ) * x) ≤ 2 * x ^ (5 * γ / 4) + 2 * Real.log x := by
      rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (hm i) (hm j)) hL).ne') hxpos.ne']
      linarith only [hlogQ]
    have hlog3 : (Real.log x) ^ 3 ≤ ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3 * x ^ (1 / 20 : ℝ) := by
      have h1 : Real.log x ≤ ((3 : ℝ) / (1 / 20 : ℝ)) * x ^ (1 / 60 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 60 : ℝ))
        rw [Real.log_rpow hxpos] at h
        linarith only [h]
      have h2 := pow_le_pow_left₀ (by linarith only [hlogx_ge1]) h1 3
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 60 : ℝ)) 3, ← Real.rpow_mul hxpos.le] at h2
      simpa only [show (1 / 60 : ℝ) * (3 : ℕ) = (1 / 20 : ℝ) by norm_num] using h2
    have hlog_x20 : Real.log x ≤ 20 * x ^ (1 / 20 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 20 : ℝ))
      rw [Real.log_rpow hxpos] at h; linarith only [h]
    have h2_le_Qx : 2 * x ^ (5 * γ / 4) + 2 * Real.log x ≤ 42 * x ^ (1 / 20 : ℝ) := by
      have h5γ : x ^ (5 * γ / 4) ≤ x ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hγ_small])
      linarith only [h5γ, hlog_x20]
    -- Wait: K_err has 10 C * 60^3 + 16; notice 2 C * 42 = 84 C > 10 C! Let's bound (2 x^(5γ/4) + 2 log x) ≤ 5 * x^(1/10)!
    -- Actually log x ≤ x^(1/10) for x ≥ 100? Wait: 100^(1/10) = 1.58 < log 100 = 4.6, so use 2 log x ≤ 3 x^(1/10) for x ≥ x₀!
    -- Even better: for x ≥ x₀ ≥ K_err^10, x^(1/10) ≥ K_err ≥ 1000, so log x ≤ 20 x^(1/20) ⇒ 42 x^(1/20) ≤ x^(1/10) when x^(1/20) ≥ 42!
    have hx_10 : K_err ≤ x ^ (1 / 10 : ℝ) := by
      have h1 : K_err ^ (1 / (1 / 10 : ℝ)) ≤ x := (le_max_right _ _).trans hx
      have hKp : 0 < K_err := by dsimp only [K_err]; positivity
      calc K_err = (K_err ^ (1 / (1 / 10 : ℝ))) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul hKp.le]; norm_num
        _ ≤ x ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h42_le : (42 : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
      have hsq : (42 : ℝ) * 42 ≤ K_err := by
        have hpos : (0 : ℝ) < 10 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3 := by positivity
        dsimp only [K_err]
        linarith only [hpos]
      have hxsq : x ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) = x ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      nlinarith only [hsq, hx_10, hxsq, Real.rpow_pos_of_pos hxpos (1 / 20 : ℝ)]
    -- Combine: cross_term ≤ (2 C * 60^3 + 4 * 2) * x^(1/2 + 1/20 + 1/10) ≤ (K_err / 16) * x^(13/20)
    have hterm1 : 2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m i * m j * L : ℕ) * x) ≤
        (2 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3) * x ^ (13 / 20 : ℝ) := by
      have hQx_le : Real.log ((m i * m j * L : ℕ) * x) ≤ x ^ (1 / 10 : ℝ) := by
        calc Real.log ((m i * m j * L : ℕ) * x)
            ≤ 42 * x ^ (1 / 20 : ℝ) := hlogQx.trans h2_le_Qx
          _ ≤ x ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right h42_le (by positivity)
          _ = x ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      have hQx_nn : 0 ≤ Real.log ((m i * m j * L : ℕ) * x) :=
        Real.log_nonneg (by
          have h1 : (1 : ℝ) ≤ ((m i * m j * L : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.mul_pos (hm i) (hm j)) hL
          nlinarith only [h1, hx100])
      calc 2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m i * m j * L : ℕ) * x)
          ≤ 2 * C * x ^ (1 / 2 : ℝ) * (((3 : ℝ) / (1 / 20 : ℝ)) ^ 3 * x ^ (1 / 20 : ℝ)) * x ^ (1 / 10 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog3 (by positivity)) hQx_le hQx_nn (by positivity)
        _ = (2 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 20 : ℝ) * x ^ (1 / 10 : ℝ)) := by ring
        _ = (2 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3) * x ^ (13 / 20 : ℝ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
    have hterm2 : 4 * Real.log ((m i * m j * L : ℕ) : ℝ) ≤ 16 * x ^ (13 / 20 : ℝ) := by
      have h1 : Real.log ((m i * m j * L : ℕ) : ℝ) ≤ 42 * x ^ (1 / 20 : ℝ) := by
        linarith only [hlogQ, h2_le_Qx, hlogx_ge1]
      have h2 : 42 * x ^ (1 / 20 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
        calc 42 * x ^ (1 / 20 : ℝ) ≤ x ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) :=
              mul_le_mul_of_nonneg_right h42_le (by positivity)
          _ = x ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      have h3 : x ^ (1 / 10 : ℝ) ≤ x ^ (13 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by norm_num)
      linarith only [h1, h2, h3, Real.rpow_pos_of_pos hxpos (13 / 20 : ℝ)]
    have htot : 2 * C * Real.sqrt x * (Real.log x) ^ 3 * Real.log ((m i * m j * L : ℕ) * x) +
        4 * Real.log ((m i * m j * L : ℕ) : ℝ) ≤ x ^ (1 - δ) / (16 * (L : ℝ)) := by
      have hcoef : 2 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3 + 16 ≤ K_err / 16 := by
        dsimp only [K_err]; linarith only [hC]
      have h1 : (2 * C * ((3 : ℝ) / (1 / 20 : ℝ)) ^ 3 + 16) * x ^ (13 / 20 : ℝ) ≤
          (1 / 16 : ℝ) * (x ^ (1 / 10 : ℝ) * x ^ (13 / 20 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right (hcoef.trans (div_le_div_of_nonneg_right hx_10 (by norm_num)))
          (Real.rpow_nonneg hxpos.le (13 / 20 : ℝ))
        linarith only [hmul]
      have hpow : x ^ (1 / 10 : ℝ) * x ^ (13 / 20 : ℝ) * (L : ℝ) ≤ x ^ (1 - δ) := by
        calc x ^ (1 / 10 : ℝ) * x ^ (13 / 20 : ℝ) * (L : ℝ)
            ≤ x ^ (1 / 10 : ℝ) * x ^ (13 / 20 : ℝ) * x ^ (1 / 7 : ℝ) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = x ^ (1 / 10 + 13 / 20 + 1 / 7 : ℝ) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          _ ≤ x ^ (1 - δ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by linarith only [hδ_small])
      have hfin : (1 / 16 : ℝ) * (x ^ (1 / 10 : ℝ) * x ^ (13 / 20 : ℝ)) ≤ x ^ (1 - δ) / (16 * (L : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [hpow]
      linarith only [hterm1, hterm2, h1, hfin]
    have hT8 : x ^ (1 - δ) / (16 * (L : ℝ)) ≤ (T.card : ℝ) / 8 := by
      have : x ^ (1 - δ) / (16 * (L : ℝ)) = (x ^ (1 - δ) / (2 * (L : ℝ))) / 8 := by ring
      rw [this]; linarith only [hT_card]
    exact hct.trans (htot.trans hT8)
  -- Step 4: Conclude l² |T| / 4 ≤ l (2 x / L) + l² |T| / 8 ⇒ l ≤ 16 x / (L |T|) ≤ 32 x^δ!
  have hoff_sum :
      (∑ i : Fin l, ∑ j ∈ Finset.univ.erase i,
        ‖∑ p ∈ P_prog, χ i (p : ZMod (m i)) * starRingEnd ℂ (χ j (p : ZMod (m j)))‖) ≤
      (l : ℝ) ^ 2 * ((T.card : ℝ) / 8) := by
    calc _ ≤ ∑ i : Fin l, ∑ _j ∈ Finset.univ.erase i, ((T.card : ℝ) / 8) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hoff_le i j hj
      _ ≤ ∑ _i : Fin l, ∑ _j : Fin l, ((T.card : ℝ) / 8) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
            (fun _ _ _ => by positivity)
      _ = (l : ℝ) ^ 2 * ((T.card : ℝ) / 8) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hmain : (l : ℝ) ^ 2 * (T.card : ℝ) / 8 ≤ (l : ℝ) * (2 * x / (L : ℝ)) := by
    have heq : (l : ℝ) ^ 2 * (T.card : ℝ) / 4 - (l : ℝ) ^ 2 * ((T.card : ℝ) / 8) =
        (l : ℝ) ^ 2 * (T.card : ℝ) / 8 := by ring
    linarith only [hCS, hexp, hoff_sum, heq]
  have hdiv_l : (l : ℝ) * (T.card : ℝ) / 8 ≤ 2 * x / (L : ℝ) := by
    have : (l : ℝ) * ((l : ℝ) * (T.card : ℝ) / 8) ≤ (l : ℝ) * (2 * x / (L : ℝ)) := by linarith only [hmain]
    exact le_of_mul_le_mul_left this hl_pos
  have h1 : (l : ℝ) * (x ^ (1 - δ) / (2 * (L : ℝ))) ≤ 16 * x / (L : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT_card hl_pos.le
    have h8 : 8 * (2 * x / (L : ℝ)) = 16 * x / (L : ℝ) := by ring
    linarith only [hdiv_l, hmul, h8]
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h2 : (l : ℝ) * x ^ (1 - δ) ≤ 32 * x := by
    have h1' : (l : ℝ) * x ^ (1 - δ) / (2 * (L : ℝ)) ≤ 32 * x / (2 * (L : ℝ)) := by
      calc (l : ℝ) * x ^ (1 - δ) / (2 * (L : ℝ))
          = (l : ℝ) * (x ^ (1 - δ) / (2 * (L : ℝ))) := by ring
        _ ≤ 16 * x / (L : ℝ) := h1
        _ = 32 * x / (2 * (L : ℝ)) := by ring
    exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (L : ℝ))).mp h1'
  have hsplit : x = x ^ δ * x ^ (1 - δ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  conv_rhs at h2 => rw [hsplit]
  have h3 : (l : ℝ) * x ^ (1 - δ) ≤ (32 * x ^ δ) * x ^ (1 - δ) := by linarith only [h2]
  exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hxpos _)

/-! ### Part 3: Ratio group, index bound `[G_t : D_T] ≤ 4 K₀`, and Lemma 5.2 (pruning) -/

/-- The subgroup `G_t = {g ∈ (ZMod M)ˣ : g mod L ∈ ⟨t⟩}` from Section 5. -/
def subgroupGt {L M : ℕ} (hLM : L ∣ M) (t : ℕ) (htL : Nat.Coprime t L) : Subgroup (ZMod M)ˣ :=
  (Subgroup.zpowers (ZMod.unitOfCoprime t htL)).comap (ZMod.unitsMap hLM)

/-- The ratio subgroup `D_T = ⟨p / p' : p, p' ∈ T⟩ ≤ (ZMod M)ˣ` for a finite set `T` of
integers coprime to `M`. -/
def ratioSubgroup (M : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Coprime p M) : Subgroup (ZMod M)ˣ :=
  Subgroup.closure
    {g : (ZMod M)ˣ | ∃ (p : ℕ) (hp : p ∈ T) (q : ℕ) (hq : q ∈ T),
      g = ZMod.unitOfCoprime p (hT p hp) * (ZMod.unitOfCoprime q (hT q hq))⁻¹}

/-- Every generator of `D_T` lies in `ker(ZMod.unitsMap hLM)` when all `p ∈ T` satisfy
`p ≡ t [MOD L]`, so `D_T ≤ G_t`. -/
lemma ratioSubgroup_le_ker {L M t : ℕ} (hLM : L ∣ M)
    (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Coprime p M) (hmod : ∀ p ∈ T, p ≡ t [MOD L]) :
    ratioSubgroup M T hT ≤ (ZMod.unitsMap hLM).ker := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g ⟨p, hp, q, hq, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  ext
  simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hLM]
  exact (ZMod.natCast_eq_natCast_iff p q L).mpr ((hmod p hp).trans (hmod q hq).symm)

lemma ratioSubgroup_le_Gt {L M t : ℕ} (hLM : L ∣ M) (htL : Nat.Coprime t L)
    (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Coprime p M) (hmod : ∀ p ∈ T, p ≡ t [MOD L]) :
    ratioSubgroup M T hT ≤ subgroupGt hLM t htL :=
  (ratioSubgroup_le_ker hLM T hT hmod).trans fun _ hx => by
    rw [subgroupGt, Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _

/-- Index bound `[G_t : D_T] ≤ 4 * K₀` from Lemma 5.1 (Section 5.2). -/
lemma ratioSubgroup_index_le
    {L M t K₀ : ℕ} [NeZero L] [NeZero M]
    (hLM : L ∣ M) (htL : Nat.Coprime t L) (ht4 : t ^ 4 ≡ 1 [MOD L])
    (T : Finset ℕ) (hTne : T.Nonempty)
    (hT : ∀ p ∈ T, Nat.Coprime p M) (hmod : ∀ p ∈ T, p ≡ t [MOD L])
    (hK₀ : ∀ (l : ℕ) (χ : Fin l → DirichletCharacter ℂ M),
      (∀ i j : Fin l, i ≠ j → ¬ CharEquivMod L (χ i) (χ j)) →
      (∀ i : Fin l, (1 / 2 : ℝ) ≤ ‖charMean T (χ i)‖) → l ≤ K₀) :
    ((ratioSubgroup M T hT).subgroupOf (subgroupGt hLM t htL)).index ≤ 4 * K₀ := by
  let Gt := subgroupGt hLM t htL
  let DT := (ratioSubgroup M T hT).subgroupOf Gt
  -- Count characters of Gt trivial on DT via card_addChar_trivial_on_eq_index
  rw [← card_addChar_trivial_on_eq_index DT]
  let Ann : Finset (AddChar (Additive Gt) ℂ) :=
    Finset.univ.filter (fun φ => ∀ d ∈ DT, φ (ofMul d) = 1)
  -- Extend each φ ∈ Ann to a DirichletCharacter ℂ M
  let extChar : AddChar (Additive Gt) ℂ → DirichletCharacter ℂ M := fun φ =>
    addCharToDirichlet (exists_addChar_extension Gt φ).choose
  have hext_eq : ∀ (φ : AddChar (Additive Gt) ℂ) (g : Gt),
      extChar φ (g.1 : ZMod M) = φ (ofMul g) := fun φ g => by
    dsimp only [extChar]
    rw [addCharToDirichlet_apply_unit]
    exact (exists_addChar_extension Gt φ).choose_spec g
  -- Every φ ∈ Ann gives |μ_T(extChar φ)| = 1 ≥ 1/2
  have hext_mean : ∀ φ ∈ Ann, (1 / 2 : ℝ) ≤ ‖charMean T (extChar φ)‖ := by
    intro φ hφ
    have htriv : ∀ d ∈ DT, φ (ofMul d) = 1 := (Finset.mem_filter.mp hφ).2
    obtain ⟨p₀, hp₀⟩ := hTne
    let u₀ : (ZMod M)ˣ := ZMod.unitOfCoprime p₀ (hT p₀ hp₀)
    have hconst : ∀ p ∈ T, extChar φ (p : ZMod M) = extChar φ (p₀ : ZMod M) := by
      intro p hp
      let u : (ZMod M)ˣ := ZMod.unitOfCoprime p (hT p hp)
      have hrat : u * u₀⁻¹ ∈ ratioSubgroup M T hT :=
        Subgroup.subset_closure ⟨p, hp, p₀, hp₀, rfl⟩
      have hratGt : u * u₀⁻¹ ∈ Gt := ratioSubgroup_le_Gt hLM htL T hT hmod hrat
      have h1 : extChar φ ((u * u₀⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        rw [hext_eq φ ⟨u * u₀⁻¹, hratGt⟩]
        exact htriv ⟨u * u₀⁻¹, hratGt⟩ hrat
      have h2 : extChar φ (u : ZMod M) * extChar φ ((u₀⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        rwa [Units.val_mul, map_mul] at h1
      have h3 : extChar φ (u₀ : ZMod M) * extChar φ ((u₀⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have hne : extChar φ ((u₀⁻¹ : (ZMod M)ˣ) : ZMod M) ≠ 0 := fun hz => by
        rw [hz, mul_zero] at h3; exact zero_ne_one h3
      have heq := mul_right_cancel₀ hne (h2.trans h3.symm)
      simpa [u, u₀, ZMod.coe_unitOfCoprime] using heq
    dsimp only [charMean]
    have hTpos_ne : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨p₀, hp₀⟩).ne'
    rw [Finset.sum_congr rfl fun p hp => hconst p hp, Finset.sum_const, nsmul_eq_mul,
      Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hTpos_ne, one_mul]
    have hunit : IsUnit (p₀ : ZMod M) := (ZMod.isUnit_iff_coprime p₀ M).mpr (hT p₀ hp₀)
    rw [dirichlet_norm_eq_one_of_isUnit (extChar φ) hunit]; norm_num
  -- Equivalence modulo L on Ann: each class has size ≤ 4!
  -- First pick a maximal set of pairwise inequivalent elements in Ann (size ≤ K₀)
  let R : Finset (Finset (AddChar (Additive Gt) ℂ)) :=
    Ann.powerset.filter (fun B => ∀ φ₁ ∈ B, ∀ φ₂ ∈ B, φ₁ ≠ φ₂ → ¬ CharEquivMod L (extChar φ₁) (extChar φ₂))
  have hR_ne : R.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := R.exists_max_image Finset.card hR_ne
  obtain ⟨hB_sub, hB_ineq⟩ := Finset.mem_filter.mp hB_mem
  have hB_sub_Ann : B ⊆ Ann := Finset.mem_powerset.mp hB_sub
  have hB_card : B.card ≤ K₀ := by
    let e : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    refine hK₀ B.card (fun i => extChar (e i).1) (fun i j hij => ?_) (fun i => hext_mean (e i).1 (hB_sub_Ann (e i).2))
    exact hB_ineq (e i).1 (e i).2 (e j).1 (e j).2 (fun hEq => hij (e.injective (Subtype.ext hEq)))
  -- Every φ ∈ Ann is equivalent mod L to some β ∈ B
  have hcover : ∀ φ ∈ Ann, ∃ β ∈ B, CharEquivMod L (extChar φ) (extChar β) := by
    intro φ hφ
    by_contra hnone; push Not at hnone
    have hφ_notB : φ ∉ B := fun h => hnone φ h ⟨1, by simp⟩
    have hins : insert φ B ∈ R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hφ, hB_sub_Ann⟩), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haB <;> rcases Finset.mem_insert.mp hb with rfl | hbB
      · exact absurd rfl hab
      · exact hnone b hbB
      · intro ⟨ψ, hψ⟩
        apply hnone a haB
        refine ⟨ψ⁻¹, ?_⟩
        calc (extChar b).changeLevel (dvd_mul_of_dvd_left (dvd_mul_right M M) L)
            = ((extChar b).changeLevel (dvd_mul_of_dvd_left (dvd_mul_right M M) L) *
                ψ.changeLevel (dvd_mul_left L (M * M))) *
              (ψ.changeLevel (dvd_mul_left L (M * M)))⁻¹ := by
              rw [mul_assoc ((extChar b).changeLevel _), mul_inv_cancel, mul_one]
          _ = (extChar a).changeLevel (dvd_mul_of_dvd_left (dvd_mul_left M M) L) *
                (ψ.changeLevel (dvd_mul_left L (M * M)))⁻¹ := by rw [← hψ]
          _ = (extChar a).changeLevel (dvd_mul_of_dvd_left (dvd_mul_left M M) L) *
                (ψ⁻¹).changeLevel (dvd_mul_left L (M * M)) := by rw [map_inv]
      · exact hB_ineq a haB b hbB hab
    have hle := hB_max _ hins
    rw [Finset.card_insert_of_notMem hφ_notB] at hle
    omega
  -- For each β ∈ B, at most 4 elements φ ∈ Ann satisfy CharEquivMod L (extChar φ) (extChar β)
  have hfiber_le4 : ∀ β ∈ B, (Ann.filter (fun φ => CharEquivMod L (extChar φ) (extChar β))).card ≤ 4 := by
    intro β _
    -- Map each φ in the fiber to the 4th root of unity ψ(t_L) ∈ {1, -1, I, -I}!
    let tL : (ZMod L)ˣ := ZMod.unitOfCoprime t htL
    have htL4 : tL ^ 4 = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, tL, ZMod.coe_unitOfCoprime]
      rw [← Nat.cast_pow, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht4
    -- Actually easier: for any φ in the fiber, φ * β⁻¹ on Gt factors through ⟨tL⟩,
    -- which has cardinality ≤ 4, so there are at most 4 choices for its value at a lift of tL!
    -- Even better: fix a lift u_t ∈ Gt with ZMod.unitsMap hLM u_t = tL!
    obtain ⟨u_t, hu_t⟩ := ZMod.unitsMap_surjective hLM tL
    have hu_t_Gt : u_t ∈ Gt := by
      dsimp only [Gt]
      rw [subgroupGt, Subgroup.mem_comap, hu_t]
      exact Subgroup.mem_zpowers tL
    let F := Ann.filter (fun φ => CharEquivMod L (extChar φ) (extChar β))
    let val4 : AddChar (Additive Gt) ℂ → ℂ := fun φ => φ (ofMul ⟨u_t, hu_t_Gt⟩) * (β (ofMul ⟨u_t, hu_t_Gt⟩))⁻¹
    -- Every val4 φ is a 4th root of unity (hence in {1, -1, I, -I})
    have hroots : ∀ φ ∈ F, val4 φ ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ) := by
      intro φ hφ
      obtain ⟨ψ, hψ⟩ := (Finset.mem_filter.mp hφ).2
      have hψ_eval : ∀ g : Gt, φ (ofMul g) = β (ofMul g) * ψ ((ZMod.unitsMap hLM g.1 : (ZMod L)ˣ) : ZMod L) := by
        intro g
        obtain ⟨gQ, hgQ⟩ := ZMod.unitsMap_surjective (dvd_mul_left M (M * L)) g.1
        -- Simpler: use ZMod.unitsMap_surjective for M ∣ M * M * L!
        have hdM : M ∣ M * M * L := dvd_mul_of_dvd_left (dvd_mul_right M M) L
        have hdL : L ∣ M * M * L := dvd_mul_left L (M * M)
        obtain ⟨uQ, huQ⟩ := ZMod.unitsMap_surjective hdM g.1
        have h1 := congrArg (fun f : DirichletCharacter ℂ (M * M * L) => f (uQ : ZMod (M * M * L))) hψ
        rw [MulChar.mul_apply] at h1
        have hL_eq : (ZMod.unitsMap hdL uQ : (ZMod L)ˣ) = ZMod.unitsMap hLM g.1 := by
          rw [← huQ, ← MonoidHom.comp_apply, ZMod.unitsMap_comp hLM hdM]
        have he1 : (extChar φ).changeLevel hdM (uQ : ZMod (M * M * L)) = extChar φ (g.1 : ZMod M) := by
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hdM, huQ]
        have he2 : (extChar β).changeLevel (dvd_mul_of_dvd_left (dvd_mul_left M M) L) (uQ : ZMod (M * M * L)) =
            extChar β (g.1 : ZMod M) := by
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val (dvd_mul_of_dvd_left (dvd_mul_left M M) L)]
          have : ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_left M M) L) uQ = g.1 := huQ
          rw [this]
        have he3 : (ψ.changeLevel hdL) (uQ : ZMod (M * M * L)) = ψ ((ZMod.unitsMap hLM g.1 : (ZMod L)ˣ) : ZMod L) := by
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hdL, hL_eq]
        rw [he1, he2, he3, hext_eq, hext_eq] at h1
        exact h1
      have hv_eq : val4 φ = ψ (tL : ZMod L) := by
        dsimp only [val4]
        rw [hψ_eval ⟨u_t, hu_t_Gt⟩, hu_t]
        have hne : β (ofMul ⟨u_t, hu_t_Gt⟩) ≠ 0 := fun h0 => by
          have := β.norm_apply (ofMul ⟨u_t, hu_t_Gt⟩); rw [h0, norm_zero] at this; norm_num at this
        field_simp [hne]
      have hpow4 : (val4 φ) ^ 4 = 1 := by
        rw [hv_eq, ← map_pow, ← Units.val_pow_eq_pow_val, htL4, Units.val_one, map_one]
      have hfac : (val4 φ - 1) * (val4 φ + 1) * (val4 φ - Complex.I) * (val4 φ + Complex.I) = 0 := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        calc (val4 φ - 1) * (val4 φ + 1) * (val4 φ - Complex.I) * (val4 φ + Complex.I)
            = ((val4 φ) ^ 2 - 1) * ((val4 φ) ^ 2 - Complex.I ^ 2) := by ring
          _ = ((val4 φ) ^ 2 - 1) * ((val4 φ) ^ 2 + 1) := by rw [hI2]; ring
          _ = (val4 φ) ^ 4 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hpow4
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hfac with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · rcases mul_eq_zero.mp h2 with ha | hb
          · exact Or.inl (sub_eq_zero.mp ha)
          · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hb))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
      · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
    -- val4 is injective on F!
    have hval_inj : Set.InjOn val4 (F : Set (AddChar (Additive Gt) ℂ)) := by
      intro φ₁ hφ₁ φ₂ hφ₂ hEq
      obtain ⟨ψ₁, hψ₁⟩ := (Finset.mem_filter.mp hφ₁).2
      obtain ⟨ψ₂, hψ₂⟩ := (Finset.mem_filter.mp hφ₂).2
      have heval : ∀ (φ : AddChar (Additive Gt) ℂ) (ψ : DirichletCharacter ℂ L),
          (extChar φ).changeLevel (dvd_mul_of_dvd_left (dvd_mul_right M M) L) =
            (extChar β).changeLevel (dvd_mul_of_dvd_left (dvd_mul_left M M) L) *
              ψ.changeLevel (dvd_mul_left L (M * M)) →
          ∀ g : Gt, φ (ofMul g) = β (ofMul g) * ψ ((ZMod.unitsMap hLM g.1 : (ZMod L)ˣ) : ZMod L) := by
        intro φ ψ hψ g
        have hdM : M ∣ M * M * L := dvd_mul_of_dvd_left (dvd_mul_right M M) L
        have hdL : L ∣ M * M * L := dvd_mul_left L (M * M)
        obtain ⟨uQ, huQ⟩ := ZMod.unitsMap_surjective hdM g.1
        have h1 := congrArg (fun f : DirichletCharacter ℂ (M * M * L) => f (uQ : ZMod (M * M * L))) hψ
        rw [MulChar.mul_apply] at h1
        have hL_eq : (ZMod.unitsMap hdL uQ : (ZMod L)ˣ) = ZMod.unitsMap hLM g.1 := by
          rw [← huQ, ← MonoidHom.comp_apply, ZMod.unitsMap_comp hLM hdM]
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, DirichletCharacter.changeLevel_eq_cast_of_dvd,
          DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hdM, ← ZMod.unitsMap_val hdL,
          huQ, hL_eq, hext_eq, hext_eq] at h1
        exact h1
      have hψ_eq : ψ₁ (tL : ZMod L) = ψ₂ (tL : ZMod L) := by
        have h1 : val4 φ₁ = ψ₁ (tL : ZMod L) := by
          dsimp only [val4]; rw [heval φ₁ ψ₁ hψ₁ ⟨u_t, hu_t_Gt⟩, hu_t]
          have hne : β (ofMul ⟨u_t, hu_t_Gt⟩) ≠ 0 := fun h0 => by
            have := β.norm_apply (ofMul ⟨u_t, hu_t_Gt⟩); rw [h0, norm_zero] at this; norm_num at this
          field_simp [hne]
        have h2 : val4 φ₂ = ψ₂ (tL : ZMod L) := by
          dsimp only [val4]; rw [heval φ₂ ψ₂ hψ₂ ⟨u_t, hu_t_Gt⟩, hu_t]
          have hne : β (ofMul ⟨u_t, hu_t_Gt⟩) ≠ 0 := fun h0 => by
            have := β.norm_apply (ofMul ⟨u_t, hu_t_Gt⟩); rw [h0, norm_zero] at this; norm_num at this
          field_simp [hne]
        rw [← h1, ← h2, hEq]
      ext x
      have hx : x = ofMul (Additive.toMul x) := rfl
      rw [hx, heval φ₁ ψ₁ hψ₁ _, heval φ₂ ψ₂ hψ₂ _]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Additive.toMul x).2
      rw [← hk]
      have hψk : ∀ (ψ : DirichletCharacter ℂ L),
          ψ ((tL ^ k : (ZMod L)ˣ) : ZMod L) = (ψ (tL : ZMod L)) ^ k := fun ψ => by
        cases k with
        | ofNat n =>
          change ψ ((tL ^ n : (ZMod L)ˣ) : ZMod L) = (ψ (tL : ZMod L)) ^ n
          rw [Units.val_pow_eq_pow_val, map_pow]
        | negSucc n =>
          simp only [zpow_negSucc]
          have hmul : ψ (((tL ^ (n + 1))⁻¹ : (ZMod L)ˣ) : ZMod L) * ψ ((tL : ZMod L) ^ (n + 1)) = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
          rw [map_pow] at hmul
          exact eq_inv_of_mul_eq_one_left hmul
      rw [hψk ψ₁, hψk ψ₂, hψ_eq]
    calc F.card ≤ ({1, -1, Complex.I, -Complex.I} : Finset ℂ).card :=
          Finset.card_le_card_of_injOn val4 (fun φ hφ => hroots φ hφ) hval_inj
      _ ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp
  -- Sum over β ∈ B
  have hsub_biUnion : Ann ⊆ B.biUnion (fun β => Ann.filter (fun φ => CharEquivMod L (extChar φ) (extChar β))) :=
    fun φ hφ => by
      obtain ⟨β, hβ, heq⟩ := hcover φ hφ
      exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨hφ, heq⟩⟩
  calc Ann.card
      ≤ (B.biUnion (fun β => Ann.filter (fun φ => CharEquivMod L (extChar φ) (extChar β)))).card :=
        Finset.card_le_card hsub_biUnion
    _ ≤ ∑ β ∈ B, (Ann.filter (fun φ => CharEquivMod L (extChar φ) (extChar β))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _β ∈ B, 4 := Finset.sum_le_sum hfiber_le4
    _ = B.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ K₀ * 4 := Nat.mul_le_mul_right 4 hB_card
    _ = 4 * K₀ := Nat.mul_comm _ _

/-- One fiber-shrinking step in Lemma 5.2: if a character `χ : DirichletCharacter ℂ M`
nontrivial on `D_T` satisfies `1 - ‖μ_T(χ)‖ < ε` with `K₀² ε ≤ 1 / 2`, then there exists
a fiber `T' ⊆ T` of size `≥ (1 - 4 K₀² ε) |T|` whose ratio subgroup `D_{T'}` is a STRICT
subgroup of `D_T` (so `[G_t : D_{T'}] ≥ 2 [G_t : D_T]`). -/
private lemma prune_one_step
    {L M t K₀ : ℕ} [NeZero L] [NeZero M] {ε : ℝ}
    (hLM : L ∣ M) (htL : Nat.Coprime t L)
    (hK₀_pos : 0 < K₀) (_hε_pos : 0 < ε) (hK₀ε : (K₀ : ℝ) ^ 2 * ε ≤ 1 / 2)
    (T : Finset ℕ) (hTne : T.Nonempty)
    (hT : ∀ p ∈ T, Nat.Coprime p M) (hmod : ∀ p ∈ T, p ≡ t [MOD L])
    (hK₀ : ∀ (l : ℕ) (χ : Fin l → DirichletCharacter ℂ M),
      (∀ i j : Fin l, i ≠ j → ¬ CharEquivMod L (χ i) (χ j)) →
      (∀ i : Fin l, (1 / 2 : ℝ) ≤ ‖charMean T (χ i)‖) → l ≤ K₀)
    (χ : DirichletCharacter ℂ M)
    (hnontriv : ∃ d ∈ ratioSubgroup M T hT, χ (d : ZMod M) ≠ 1)
    (hclose : 1 - ‖charMean T χ‖ < ε) :
    ∃ (T' : Finset ℕ) (hsub : T' ⊆ T), T'.Nonempty ∧
      (1 - 4 * (K₀ : ℝ) ^ 2 * ε) * (T.card : ℝ) ≤ (T'.card : ℝ) ∧
      (∀ p ∈ T', ∀ q ∈ T', χ (p : ZMod M) = χ (q : ZMod M)) ∧
      2 * ((ratioSubgroup M T hT).subgroupOf (subgroupGt hLM t htL)).index ≤
        ((ratioSubgroup M T' (fun p hp => hT p (hsub hp))).subgroupOf (subgroupGt hLM t htL)).index := by
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hχ_norm : ∀ p ∈ T, ‖χ (p : ZMod M)‖ = 1 := fun p hp =>
    dirichlet_norm_eq_one_of_isUnit χ ((ZMod.isUnit_iff_coprime p M).mpr (hT p hp))
  -- Step 1: Powers χ^0, ..., χ^{K₀} all have |μ_T(χ^k)| ≥ 1/2
  have hpow_mean : ∀ k : ℕ, k ≤ K₀ → (1 / 2 : ℝ) ≤ ‖charMean T (χ ^ k)‖ := by
    intro k hk
    -- Rotate by the phase w of μ_T(χ)
    set μ := charMean T χ
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hclose
      have h1 : (1 : ℝ) ≤ (K₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ K₀ ^ 2)
      nlinarith only [hclose, hK₀ε, h1]
    let w : ℂ := μ / (‖μ‖ : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hμ_ne)]
    have havg_chord : (∑ p ∈ T, ‖1 - w⁻¹ * χ (p : ZMod M)‖ ^ 2) = 2 * (T.card : ℝ) * (1 - ‖μ‖) := by
      have hterm : ∀ p ∈ T, ‖1 - w⁻¹ * χ (p : ZMod M)‖ ^ 2 = 2 - 2 * (w⁻¹ * χ (p : ZMod M)).re := by
        intro p hp
        have h1 : ‖w⁻¹ * χ (p : ZMod M)‖ = 1 := by rw [norm_mul, norm_inv, hw_norm, hχ_norm p hp]; norm_num
        rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, h1]
        simp; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
      have hre : (w⁻¹ * ∑ p ∈ T, χ (p : ZMod M)).re = (T.card : ℝ) * ‖μ‖ := by
        have hsum : ∑ p ∈ T, χ (p : ZMod M) = (T.card : ℂ) * μ := by
          dsimp only [μ, charMean]
          rw [Complex.ofReal_natCast, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hTne.card_pos.ne'), one_mul]
        rw [hsum]
        have hwμ : w⁻¹ * μ = (‖μ‖ : ℂ) := by
          dsimp only [w]
          rw [inv_div, div_mul_cancel₀ _ hμ_ne]
        have h2 : w⁻¹ * ((T.card : ℂ) * μ) = ((T.card : ℝ) * ‖μ‖ : ℝ) := by
          rw [mul_left_comm, hwμ]; push_cast; ring
        rw [h2, Complex.ofReal_re]
      rw [hre]; ring
    have hpow_chord : (∑ p ∈ T, ‖1 - (w⁻¹ * χ (p : ZMod M)) ^ k‖ ^ 2) ≤
        (k : ℝ) ^ 2 * (2 * (T.card : ℝ) * (1 - ‖μ‖)) := by
      rw [← havg_chord, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 : ‖w⁻¹ * χ (p : ZMod M)‖ = 1 := by rw [norm_mul, norm_inv, hw_norm, hχ_norm p hp]; norm_num
      have h2 := AstraShunia.unit_chord_pow _ h1 k
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hre_bound : (T.card : ℝ) - (∑ p ∈ T, ‖1 - (w⁻¹ * χ (p : ZMod M)) ^ k‖ ^ 2) / 2 ≤
        ‖∑ p ∈ T, (w⁻¹ * χ (p : ZMod M)) ^ k‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      have hterm : ∀ p ∈ T, ‖1 - (w⁻¹ * χ (p : ZMod M)) ^ k‖ ^ 2 =
          2 - 2 * ((w⁻¹ * χ (p : ZMod M)) ^ k).re := by
        intro p hp
        set z := (w⁻¹ * χ (p : ZMod M)) ^ k
        have h1 : ‖z‖ = 1 := by
          dsimp only [z]
          rw [norm_pow, norm_mul, norm_inv, hw_norm, hχ_norm p hp]; norm_num
        rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, h1]
        simp; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Complex.re_sum]
      linarith
    have hnorm_eq : ‖∑ p ∈ T, (w⁻¹ * χ (p : ZMod M)) ^ k‖ = (T.card : ℝ) * ‖charMean T (χ ^ k)‖ := by
      have h1 : (∑ p ∈ T, (w⁻¹ * χ (p : ZMod M)) ^ k) = (w⁻¹) ^ k * ∑ p ∈ T, (χ ^ k) (p : ZMod M) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mul_pow, dirichlet_pow_apply χ k ((ZMod.isUnit_iff_coprime p M).mpr (hT p hp))]
      rw [h1, norm_mul, norm_pow, norm_inv, hw_norm, inv_one, one_pow, one_mul]
      dsimp only [charMean]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
        mul_inv_cancel_left₀ hT_pos.ne']
    have hk_le : (k : ℝ) ^ 2 ≤ (K₀ : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) 2
    have h1_nn : 0 ≤ 1 - ‖μ‖ := by
      have hμ_le1 : ‖μ‖ ≤ 1 := by
        dsimp only [μ, charMean]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        calc (T.card : ℝ)⁻¹ * ‖∑ p ∈ T, χ (p : ZMod M)‖
            ≤ (T.card : ℝ)⁻¹ * ∑ p ∈ T, ‖χ (p : ZMod M)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = (T.card : ℝ)⁻¹ * (T.card : ℝ) := by
              rw [Finset.sum_congr rfl fun p hp => hχ_norm p hp, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = 1 := inv_mul_cancel₀ hT_pos.ne'
      linarith only [hμ_le1]
    have hcomb : (T.card : ℝ) * (1 - (K₀ : ℝ) ^ 2 * ε) ≤ (T.card : ℝ) * ‖charMean T (χ ^ k)‖ := by
      have hprod : (k : ℝ) ^ 2 * (1 - ‖μ‖) ≤ (K₀ : ℝ) ^ 2 * ε :=
        mul_le_mul hk_le hclose.le h1_nn (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod hT_pos.le
      linarith only [hre_bound, hpow_chord, hnorm_eq, hmul]
    have h2 : 1 - (K₀ : ℝ) ^ 2 * ε ≤ ‖charMean T (χ ^ k)‖ := le_of_mul_le_mul_left hcomb hT_pos
    linarith only [h2, hK₀ε]
  -- Step 2: By Lemma 5.1, two powers 0 ≤ a < b ≤ K₀ are equivalent modulo L!
  have hex_equiv : ∃ a b : Fin (K₀ + 1), a.val < b.val ∧ CharEquivMod L (χ ^ a.val) (χ ^ b.val) := by
    by_contra hnone; push Not at hnone
    have hineq : ∀ i j : Fin (K₀ + 1), i ≠ j → ¬ CharEquivMod L (χ ^ i.val) (χ ^ j.val) := by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hnone i j hlt
      · intro ⟨ψ, hψ⟩
        apply hnone j i hgt
        refine ⟨ψ⁻¹, ?_⟩
        calc (χ ^ j.val).changeLevel (dvd_mul_of_dvd_left (dvd_mul_right M M) L)
            = ((χ ^ j.val).changeLevel (dvd_mul_of_dvd_left (dvd_mul_right M M) L) *
                ψ.changeLevel (dvd_mul_left L (M * M))) *
              (ψ.changeLevel (dvd_mul_left L (M * M)))⁻¹ := by
              rw [mul_assoc ((χ ^ j.val).changeLevel _), mul_inv_cancel, mul_one]
          _ = (χ ^ i.val).changeLevel (dvd_mul_of_dvd_left (dvd_mul_left M M) L) *
                (ψ.changeLevel (dvd_mul_left L (M * M)))⁻¹ := by rw [← hψ]
          _ = (χ ^ i.val).changeLevel (dvd_mul_of_dvd_left (dvd_mul_left M M) L) *
                (ψ⁻¹).changeLevel (dvd_mul_left L (M * M)) := by rw [map_inv]
    have hle := hK₀ (K₀ + 1) (fun i => χ ^ i.val) hineq fun i => hpow_mean i.val (by omega)
    omega
  obtain ⟨a, b, hab, ψ_eq, hψ_eq⟩ := hex_equiv
  set m : ℕ := b.val - a.val
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ K₀ := by omega
  -- Hence (χ(p) / χ(q))^m = 1 for all p, q ∈ T!
  have hpow_m_eq : ∀ p ∈ T, ∀ q ∈ T, (χ (p : ZMod M) * (χ (q : ZMod M))⁻¹) ^ m = 1 := by
    intro p hp q hq
    let up : (ZMod M)ˣ := ZMod.unitOfCoprime p (hT p hp)
    let uq : (ZMod M)ˣ := ZMod.unitOfCoprime q (hT q hq)
    let u : (ZMod M)ˣ := up * uq⁻¹
    have hu_ker : ZMod.unitsMap hLM u = 1 :=
      MonoidHom.mem_ker.mp (ratioSubgroup_le_ker hLM T hT hmod (Subgroup.subset_closure ⟨p, hp, q, hq, rfl⟩))
    have hdM : M ∣ M * M * L := dvd_mul_of_dvd_left (dvd_mul_right M M) L
    have hdL : L ∣ M * M * L := dvd_mul_left L (M * M)
    obtain ⟨uQ, huQ⟩ := ZMod.unitsMap_surjective hdM u
    have hL_one : ZMod.unitsMap hdL uQ = 1 := by
      rw [← hu_ker, ← huQ, ← MonoidHom.comp_apply, ZMod.unitsMap_comp hLM hdM]
    have h1 := congrArg (fun f : DirichletCharacter ℂ (M * M * L) => f (uQ : ZMod (M * M * L))) hψ_eq
    rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      ← ZMod.unitsMap_val hdM, ← ZMod.unitsMap_val hdL, huQ, hL_one, Units.val_one, map_one, mul_one] at h1
    have hχu_eq : χ (u : ZMod M) = χ (p : ZMod M) * (χ (q : ZMod M))⁻¹ := by
      dsimp only [u]
      rw [Units.val_mul, map_mul]
      have hinv : χ ((uq⁻¹ : (ZMod M)ˣ) : ZMod M) = (χ (uq : ZMod M))⁻¹ := by
        have hmul : χ ((uq⁻¹ : (ZMod M)ˣ) : ZMod M) * χ (uq : ZMod M) = 1 := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        exact eq_inv_of_mul_eq_one_left hmul
      rw [hinv]; simp [up, uq, ZMod.coe_unitOfCoprime]
    have hne : χ (u : ZMod M) ≠ 0 := fun hz => by
      have := dirichlet_norm_eq_one_of_isUnit χ u.isUnit; rw [hz, norm_zero] at this; norm_num at this
    rw [dirichlet_pow_apply χ a.val u.isUnit, dirichlet_pow_apply χ b.val u.isUnit] at h1
    have hb_eq : b.val = a.val + m := by omega
    rw [hb_eq, pow_add] at h1
    have h2 : (χ (u : ZMod M)) ^ a.val * 1 = (χ (u : ZMod M)) ^ a.val * (χ (u : ZMod M)) ^ m := by
      rw [mul_one]; exact h1
    rw [← hχu_eq]
    exact (mul_left_cancel₀ (pow_ne_zero a.val hne) h2).symm
  -- Step 3: Average squared distance identity & root separation ≥ 1 / K₀!
  have havg_sq : (∑ p ∈ T, ∑ q ∈ T, ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2) =
      2 * (T.card : ℝ) ^ 2 * (1 - ‖charMean T χ‖ ^ 2) := by
    have hterm : ∀ p ∈ T, ∀ q ∈ T,
        ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2 =
          2 - 2 * (χ (p : ZMod M) * starRingEnd ℂ (χ (q : ZMod M))).re := by
      intro p hp q hq
      rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
        hχ_norm p hp, hχ_norm q hq]
      simp; ring
    have hdouble :
        (∑ p ∈ T, ∑ q ∈ T, (χ (p : ZMod M) * starRingEnd ℂ (χ (q : ZMod M))).re) =
        (T.card : ℝ) ^ 2 * ‖charMean T χ‖ ^ 2 := by
      have hC : (∑ p ∈ T, ∑ q ∈ T, χ (p : ZMod M) * starRingEnd ℂ (χ (q : ZMod M))) =
          ((T.card : ℝ) ^ 2 * ‖charMean T χ‖ ^ 2 : ℝ) := by
        rw [← Finset.sum_mul_sum, ← map_sum (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hμ : ‖∑ p ∈ T, χ (p : ZMod M)‖ = (T.card : ℝ) * ‖charMean T χ‖ := by
          dsimp only [charMean]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
            mul_inv_cancel_left₀ hT_pos.ne']
        rw [hμ, mul_pow]
      have hre := congrArg Complex.re hC
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      simp_rw [Complex.re_sum] at hre
      exact hre
    calc ∑ p ∈ T, ∑ q ∈ T, ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2
        = ∑ p ∈ T, ∑ q ∈ T, (2 - 2 * (χ (p : ZMod M) * starRingEnd ℂ (χ (q : ZMod M))).re) :=
          Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hterm p hp q hq
      _ = 2 * (T.card : ℝ) ^ 2 - 2 * ∑ p ∈ T, ∑ q ∈ T, (χ (p : ZMod M) * starRingEnd ℂ (χ (q : ZMod M))).re := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ = 2 * (T.card : ℝ) ^ 2 * (1 - ‖charMean T χ‖ ^ 2) := by rw [hdouble]; ring
  -- Distinct values on T are separated by ≥ 1 / K₀!
  have hsep : ∀ p ∈ T, ∀ q ∈ T, χ (p : ZMod M) ≠ χ (q : ZMod M) →
      (1 : ℝ) / (K₀ : ℝ) ^ 2 ≤ ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2 := by
    intro p hp q hq hne
    let z := χ (p : ZMod M) * (χ (q : ZMod M))⁻¹
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [norm_mul, norm_inv, hχ_norm p hp, hχ_norm q hq]; norm_num
    have hz_ne1 : z ≠ 1 := fun h1 => by
      dsimp only [z] at h1
      have hq_ne : χ (q : ZMod M) ≠ 0 := fun h0 => by
        have := hχ_norm q hq; rw [h0, norm_zero] at this; norm_num at this
      exact hne (by
        calc χ (p : ZMod M) = χ (p : ZMod M) * ((χ (q : ZMod M))⁻¹ * χ (q : ZMod M)) := by
              rw [inv_mul_cancel₀ hq_ne, mul_one]
          _ = (χ (p : ZMod M) * (χ (q : ZMod M))⁻¹) * χ (q : ZMod M) := by ring
          _ = 1 * χ (q : ZMod M) := by rw [h1]
          _ = χ (q : ZMod M) := one_mul _)
    have hlow := AstraShunia.root_chord_lower z hz_norm m hm_pos (hpow_m_eq p hp q hq) hz_ne1
    have hnorm_eq : ‖χ (p : ZMod M) - χ (q : ZMod M)‖ = ‖1 - z‖ := by
      have h1 : χ (p : ZMod M) - χ (q : ZMod M) = -(χ (q : ZMod M) * (1 - z)) := by
        dsimp only [z]
        have hq_ne : χ (q : ZMod M) ≠ 0 := fun h0 => by
          have := hχ_norm q hq; rw [h0, norm_zero] at this; norm_num at this
        field_simp [hq_ne]; ring
      rw [h1, norm_neg, norm_mul, hχ_norm q hq, one_mul]
    rw [hnorm_eq]
    have hK_ge : (1 : ℝ) ≤ (K₀ : ℝ) * ‖1 - z‖ :=
      hlow.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (norm_nonneg _))
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hK₀_pos) 2), mul_comm, ← mul_pow]
    exact one_le_pow₀ hK_ge
  -- Pick the largest fiber T' = {p ∈ T : χ(p) = v₀}
  let fib : ℕ → Finset ℕ := fun p => T.filter (fun q => χ (q : ZMod M) = χ (p : ZMod M))
  obtain ⟨p₀, hp₀, hmax_fib⟩ := T.exists_max_image (fun p => (fib p).card) hTne
  set T' := fib p₀
  have hT'_sub : T' ⊆ T := Finset.filter_subset _ _
  have hT'_ne : T'.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
  have hT'_const : ∀ p ∈ T', ∀ q ∈ T', χ (p : ZMod M) = χ (q : ZMod M) := fun p hp q hq =>
    (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  -- Lower bound |T'| ≥ (1 - 4 K₀² ε) |T|
  have hT'_card : (1 - 4 * (K₀ : ℝ) ^ 2 * ε) * (T.card : ℝ) ≤ (T'.card : ℝ) := by
    have hdisagree :
        (1 / (K₀ : ℝ) ^ 2) * ∑ p ∈ T, ((T.card : ℝ) - ((fib p).card : ℝ)) ≤
        ∑ p ∈ T, ∑ q ∈ T, ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hcard_ne : ((T.filter (fun (q : ℕ) => χ (q : ZMod M) ≠ χ (p : ZMod M))).card : ℝ) =
          (T.card : ℝ) - ((fib p).card : ℝ) := by
        have hsum := Finset.card_filter_add_card_filter_not (s := T)
          (p := fun (q : ℕ) => χ (q : ZMod M) = χ (p : ZMod M))
        have hcast : ((fib p).card : ℝ) + ((T.filter (fun (q : ℕ) => χ (q : ZMod M) ≠ χ (p : ZMod M))).card : ℝ) =
            (T.card : ℝ) := by exact_mod_cast hsum
        linarith only [hcast]
      rw [← hcard_ne]
      calc (1 / (K₀ : ℝ) ^ 2) * ((T.filter (fun (q : ℕ) => χ (q : ZMod M) ≠ χ (p : ZMod M))).card : ℝ)
          = ∑ _q ∈ T.filter (fun (q : ℕ) => χ (q : ZMod M) ≠ χ (p : ZMod M)), (1 / (K₀ : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ T.filter (fun (q : ℕ) => χ (q : ZMod M) ≠ χ (p : ZMod M)), ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2 :=
            Finset.sum_le_sum fun q hq =>
              hsep p hp q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2.symm
        _ ≤ ∑ q ∈ T, ‖χ (p : ZMod M) - χ (q : ZMod M)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hmax_sum : (T.card : ℝ) * ((T.card : ℝ) - (T'.card : ℝ)) ≤
        ∑ p ∈ T, ((T.card : ℝ) - ((fib p).card : ℝ)) := by
      calc (T.card : ℝ) * ((T.card : ℝ) - (T'.card : ℝ))
          = ∑ _p ∈ T, ((T.card : ℝ) - (T'.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ T, ((T.card : ℝ) - ((fib p).card : ℝ)) :=
            Finset.sum_le_sum fun p hp => by
              have hle : ((fib p).card : ℝ) ≤ (T'.card : ℝ) := by exact_mod_cast hmax_fib p hp
              linarith only [hle]
    have hμ_le1 : ‖charMean T χ‖ ≤ 1 := by
      dsimp only [charMean]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      calc (T.card : ℝ)⁻¹ * ‖∑ p ∈ T, χ (p : ZMod M)‖
          ≤ (T.card : ℝ)⁻¹ * ∑ p ∈ T, ‖χ (p : ZMod M)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (T.card : ℝ)⁻¹ * (T.card : ℝ) := by
            rw [Finset.sum_congr rfl fun p hp => hχ_norm p hp, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 1 := inv_mul_cancel₀ hT_pos.ne'
    have hsq_gap : 1 - ‖charMean T χ‖ ^ 2 ≤ 2 * ε := by
      have h1 : 1 - ‖charMean T χ‖ ^ 2 = (1 - ‖charMean T χ‖) * (1 + ‖charMean T χ‖) := by ring
      nlinarith only [h1, hclose, hμ_le1, norm_nonneg (charMean T χ)]
    have hcomb : (1 / (K₀ : ℝ) ^ 2) * ((T.card : ℝ) * ((T.card : ℝ) - (T'.card : ℝ))) ≤
        4 * (T.card : ℝ) ^ 2 * ε := by
      calc _ ≤ (1 / (K₀ : ℝ) ^ 2) * ∑ p ∈ T, ((T.card : ℝ) - ((fib p).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax_sum (by positivity)
        _ ≤ 2 * (T.card : ℝ) ^ 2 * (1 - ‖charMean T χ‖ ^ 2) := hdisagree.trans havg_sq.le
        _ ≤ 2 * (T.card : ℝ) ^ 2 * (2 * ε) := mul_le_mul_of_nonneg_left hsq_gap (by positivity)
        _ = 4 * (T.card : ℝ) ^ 2 * ε := by ring
    have hK2_pos : (0 : ℝ) < (K₀ : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hK₀_pos) 2
    have hmulK := mul_le_mul_of_nonneg_left hcomb hK2_pos.le
    rw [← mul_assoc, mul_one_div_cancel hK2_pos.ne', one_mul] at hmulK
    have hdivT : (T.card : ℝ) - (T'.card : ℝ) ≤ 4 * (K₀ : ℝ) ^ 2 * ε * (T.card : ℝ) := by
      have h1 : (T.card : ℝ) * ((T.card : ℝ) - (T'.card : ℝ)) ≤
          (T.card : ℝ) * (4 * (K₀ : ℝ) ^ 2 * ε * (T.card : ℝ)) := by linarith only [hmulK]
      exact le_of_mul_le_mul_left h1 hT_pos
    linarith only [hdivT]
  -- Step 4: D_{T'} is a strict subgroup of D_T, so [G_t : D_{T'}] ≥ 2 * [G_t : D_T]!
  have hT'_cop : ∀ p ∈ T', Nat.Coprime p M := fun p hp => hT p (hT'_sub hp)
  have hD_le : ratioSubgroup M T' hT'_cop ≤ ratioSubgroup M T hT := by
    refine Subgroup.closure_mono ?_
    rintro g ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hT'_sub hp, q, hT'_sub hq, rfl⟩
  have hD_triv : ∀ d ∈ ratioSubgroup M T' hT'_cop, χ (d : ZMod M) = 1 := by
    have hle : ratioSubgroup M T' hT'_cop ≤ χ.toUnitHom.ker := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro g ⟨p, hp, q, hq, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, Units.val_one, MulChar.coe_toUnitHom,
        Units.val_mul, map_mul]
      have hinv : χ (((ZMod.unitOfCoprime q (hT'_cop q hq))⁻¹ : (ZMod M)ˣ) : ZMod M) =
          (χ (q : ZMod M))⁻¹ := by
        have hmul : χ (((ZMod.unitOfCoprime q (hT'_cop q hq))⁻¹ : (ZMod M)ˣ) : ZMod M) *
            χ (q : ZMod M) = 1 := by
          have : (q : ZMod M) = (ZMod.unitOfCoprime q (hT'_cop q hq) : ZMod M) :=
            (ZMod.coe_unitOfCoprime q (hT'_cop q hq)).symm
          rw [this, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        exact eq_inv_of_mul_eq_one_left hmul
      rw [ZMod.coe_unitOfCoprime, hinv, hT'_const p hp q hq]
      have hne : χ (q : ZMod M) ≠ 0 := fun h0 => by
        have := hχ_norm q (hT'_sub hq); rw [h0, norm_zero] at this; norm_num at this
      exact mul_inv_cancel₀ hne
    intro d hd
    have h1 := MonoidHom.mem_ker.mp (hle hd)
    simpa [Units.ext_iff] using h1
  have hD_lt : (ratioSubgroup M T' hT'_cop).subgroupOf (subgroupGt hLM t htL) <
      (ratioSubgroup M T hT).subgroupOf (subgroupGt hLM t htL) := by
    refine lt_of_le_of_ne (Subgroup.subgroupOf_mono _ hD_le) fun hEq => ?_
    obtain ⟨d, hdT, hdne⟩ := hnontriv
    have hdGt : d ∈ subgroupGt hLM t htL := ratioSubgroup_le_Gt hLM htL T hT hmod hdT
    have hdT' : (⟨d, hdGt⟩ : subgroupGt hLM t htL) ∈
        (ratioSubgroup M T' hT'_cop).subgroupOf (subgroupGt hLM t htL) := by
      rw [hEq]; exact hdT
    exact hdne (hD_triv d hdT')
  have hidx_double :
      2 * ((ratioSubgroup M T hT).subgroupOf (subgroupGt hLM t htL)).index ≤
        ((ratioSubgroup M T' hT'_cop).subgroupOf (subgroupGt hLM t htL)).index := by
    set H₁ := (ratioSubgroup M T' hT'_cop).subgroupOf (subgroupGt hLM t htL)
    set H₂ := (ratioSubgroup M T hT).subgroupOf (subgroupGt hLM t htL)
    have hmul := Subgroup.relIndex_mul_index hD_lt.le
    have hrel_ge2 : 2 ≤ H₁.relIndex H₂ := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < H₁.relIndex H₂ := by
        rw [Subgroup.relIndex]
        exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have h1 : H₁.relIndex H₂ = 1 := by omega
      have htop : H₁.subgroupOf H₂ = ⊤ := Subgroup.index_eq_one.mp h1
      have hge : H₂ ≤ H₁ := fun x hx => by
        have : (⟨x, hx⟩ : H₂) ∈ H₁.subgroupOf H₂ := htop ▸ Subgroup.mem_top _
        exact this
      exact hD_lt.not_ge hge
    rw [← hmul]
    exact Nat.mul_le_mul_right _ hrel_ge2
  exact ⟨T', hT'_sub, hT'_ne, hT'_card, hT'_const, hidx_double⟩

/-- Packaged output of Lemma 5.2: pruned subset `S ⊆ P_rem` with all primes coprime to `M`
and `(Q_p, M) = 1`, ratio subgroup `D ≤ G_t` of index `I ≤ 4 K₀`, and uniform character
gap `1 - |μ_S(χ)| ≥ x^(-3 τ)` for every character nontrivial on `D`. -/
structure PrunedPool (x γ H₀ : ℝ) (L M t : ℕ) (hLM : L ∣ M) (htL : Nat.Coprime t L)
    (P_rem : Finset ℕ) where
  S : Finset ℕ
  K₀ : ℕ
  hK₀_pos : 0 < K₀
  hS_sub : S ⊆ P_rem
  hS_ne : S.Nonempty
  hS_cop : ∀ p ∈ S, Nat.Coprime p M
  hS_Qcop : ∀ p ∈ S, Nat.Coprime (bigPart x H₀ γ p) M
  hS_card : (1 - x ^ (-(γ / 20))) * (P_rem.card : ℝ) ≤ (S.card : ℝ)
  hI_le : ((ratioSubgroup M S hS_cop).subgroupOf (subgroupGt hLM t htL)).index ≤ 4 * K₀
  hgap : ∀ χ : DirichletCharacter ℂ M,
    (∃ d ∈ ratioSubgroup M S hS_cop, χ (d : ZMod M) ≠ 1) →
    x ^ (-(3 * (γ / 20))) ≤ 1 - ‖charMean S χ‖

/-- **Lemma 5.2 (`lem_prune_ratio_group`, eqs. (5.1)–(5.3))**:
Given a reserve pool `P_rem` with `|P_rem| ≥ x^(1 - δ) / L` (`δ < γ / 40`), modulus
`L ∣ M` with `log M ≤ C_M x^γ`, prunes `P_rem` to `S` satisfying `[G_t : D] ≤ 4 K₀`
(`K₀ = ⌊32 x^δ⌋₊ + 1`) and uniform character gap `1 - ‖μ_S(χ)‖ ≥ x^(-3τ)` (`τ = γ / 20`). -/
theorem lem_prune_ratio_group
    (hChar : HasDirichletCharBound)
    {γ H₀ δ C_M : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 400000)
    (hH₀_ge : 40 ≤ H₀) (hδ0 : 0 < δ) (hδ_small : δ < γ / 40) (hCM : 0 < C_M) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ L M t : ℕ, 0 < L → (L : ℝ) ≤ x ^ (1 / 7 : ℝ) →
          ∀ (hLM : L ∣ M), 0 < M → Real.log (M : ℝ) ≤ C_M * x ^ γ →
          ∀ (htL : Nat.Coprime t L), t ^ 4 ≡ 1 [MOD L] →
          ∀ P_rem : Finset ℕ,
            (∀ p ∈ P_rem,
              p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ t [MOD L] ∧
              Nat.Coprime L (bigPart x H₀ γ p) ∧
              (L : ℝ) * (bigPart x H₀ γ p : ℝ) ≤ 2 * x ∧
              ∀ q ∈ (bigPart x H₀ γ p).primeFactors, x ^ (H₀ * γ) < (q : ℝ)) →
            x ^ (1 - δ) / (L : ℝ) ≤ (P_rem.card : ℝ) →
            ∃ pp : PrunedPool x γ H₀ L M t hLM htL P_rem,
              (pp.K₀ : ℝ) ≤ 33 * x ^ δ := by
  obtain ⟨x₁, hx₁, hlem51⟩ := lem_means_second_moment hChar hγ0 hγ_small hδ0 (by linarith only [hδ_small, hγ_small])
  set τ : ℝ := γ / 20
  have hτ_pos : 0 < τ := by dsimp only [τ]; linarith only [hγ0]
  -- Threshold x₀ so all o(1) losses are absorbed into (1/4) x^(-τ) and (1/2) x^(-τ)
  set η_gap : ℝ := τ / 4
  have hη_pos : 0 < η_gap := by dsimp only [η_gap]; linarith only [hτ_pos]
  let C_prune : ℝ := 100000 * (C_M + 1) * (1 / η_gap) + 100000
  let x₀ : ℝ := max (max x₁ 100) (max (C_prune ^ (1 / η_gap)) ((C_M + 1) ^ (4 / γ)))
  refine ⟨x₀, le_trans (le_max_right _ _) (le_max_left _ _),
    fun x hx L M t hL hL_le hLM hM hM_log htL ht4 P_rem hP_mem hP_card => ?_⟩
  have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx100 : 100 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by linarith only [hx100] : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at this
  haveI : NeZero L := ⟨hL.ne'⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hCprune_le : C_prune ≤ x ^ η_gap := by
    have h1 : C_prune ^ (1 / η_gap) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hCp : 0 < C_prune := by dsimp only [C_prune]; positivity
    calc C_prune = (C_prune ^ (1 / η_gap)) ^ η_gap := by
          rw [← Real.rpow_mul hCp.le, one_div_mul_cancel hη_pos.ne', Real.rpow_one]
      _ ≤ x ^ η_gap := Real.rpow_le_rpow (by positivity) h1 hη_pos.le
  have hM_le_L0 : Real.log (M : ℝ) ≤ x ^ (5 * γ / 4) := by
    have h1 : (C_M + 1) ^ (4 / γ) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hCM_le : C_M ≤ x ^ (γ / 4) := by
      calc C_M ≤ C_M + 1 := by linarith
        _ = ((C_M + 1) ^ (4 / γ)) ^ (γ / 4) := by
            rw [← Real.rpow_mul (by linarith only [hCM]), show (4 / γ) * (γ / 4) = 1 by field_simp [hγ0.ne'],
              Real.rpow_one]
        _ ≤ x ^ (γ / 4) := Real.rpow_le_rpow (by positivity) h1 (by linarith only [hγ0])
    calc Real.log (M : ℝ) ≤ C_M * x ^ γ := hM_log
      _ ≤ x ^ (γ / 4) * x ^ γ := mul_le_mul_of_nonneg_right hCM_le (by positivity)
      _ = x ^ (5 * γ / 4) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hxη_ge100 : (100000 : ℝ) ≤ x ^ η_gap := by
    have hnn : (0 : ℝ) ≤ 100000 * (C_M + 1) * (1 / η_gap) := by positivity
    have : (100000 : ℝ) ≤ C_prune := by dsimp only [C_prune]; linarith only [hnn]
    linarith only [this, hCprune_le]
  have hxτ_ge4 : (4 : ℝ) ≤ x ^ τ := by
    have h1 : x ^ η_gap ≤ x ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by dsimp only [η_gap]; linarith only [hτ_pos])
    linarith only [hxη_ge100, h1]
  -- Step 1: Prune primes dividing M and primes with (Q_p, M) > 1 (eq. (5.1))
  set P₁ := P_rem.filter (fun p => Nat.Coprime p M ∧ Nat.Coprime (bigPart x H₀ γ p) M)
  have hP₁_card : (1 - (1 / 4 : ℝ) * x ^ (-τ)) * (P_rem.card : ℝ) ≤ (P₁.card : ℝ) := by
    set B₁ := P_rem.filter (fun p => ¬ Nat.Coprime p M)
    set B₂ := P_rem.filter (fun p => ¬ Nat.Coprime (bigPart x H₀ γ p) M)
    have hB₁_le : (B₁.card : ℝ) ≤ 2 * C_M * x ^ γ := by
      have hsub : B₁ ⊆ M.primeFactors := fun p hp => by
        obtain ⟨hpP, hnc⟩ := Finset.mem_filter.mp hp
        have hpr := (hP_mem p hpP).1
        exact Nat.mem_primeFactors.mpr ⟨hpr, by
          by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd), hM.ne'⟩
      calc (B₁.card : ℝ) ≤ (M.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ 2 * Real.log (M : ℝ) := primeFactors_card_le_two_log hM
        _ ≤ 2 * (C_M * x ^ γ) := mul_le_mul_of_nonneg_left hM_log (by norm_num)
        _ = 2 * C_M * x ^ γ := by ring
    have hB₂_le : (B₂.card : ℝ) ≤ 4 * C_M * x ^ (1 - (H₀ - 1) * γ) / (L : ℝ) := by
      set Q_bad := M.primeFactors.filter (fun (q : ℕ) => x ^ (H₀ * γ) < (q : ℝ))
      have hsub : B₂ ⊆ Q_bad.biUnion (fun q => P_rem.filter (fun p => q ∣ bigPart x H₀ γ p)) := by
        intro p hp
        obtain ⟨hpP, hnc⟩ := Finset.mem_filter.mp hp
        have hne1 : Nat.gcd (bigPart x H₀ γ p) M ≠ 1 := hnc
        obtain ⟨q, hqp, hq_gcd⟩ := Nat.exists_prime_and_dvd hne1
        have hqQ : q ∣ bigPart x H₀ γ p := hq_gcd.trans (Nat.gcd_dvd_left _ _)
        have hqM : q ∣ M := hq_gcd.trans (Nat.gcd_dvd_right _ _)
        have hq_memQ : q ∈ (bigPart x H₀ γ p).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp, hqQ, (bigPart_pos x H₀ γ p).ne'⟩
        have hq_gt : x ^ (H₀ * γ) < (q : ℝ) := (hP_mem p hpP).2.2.2.2.2.2 q hq_memQ
        exact Finset.mem_biUnion.mpr ⟨q,
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqM, hM.ne'⟩, hq_gt⟩,
          Finset.mem_filter.mpr ⟨hpP, hqQ⟩⟩
      have hfib_le : ∀ q ∈ Q_bad,
          ((P_rem.filter (fun p => q ∣ bigPart x H₀ γ p)).card : ℝ) ≤
            4 * x / ((L : ℝ) * x ^ (H₀ * γ)) := by
        intro q hq
        set Fq := P_rem.filter (fun p => q ∣ bigPart x H₀ γ p)
        rcases Fq.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
        · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hq_gt : x ^ (H₀ * γ) < (q : ℝ) := (Finset.mem_filter.mp hq).2
        obtain ⟨hp₀P, hqQ₀⟩ := Finset.mem_filter.mp hp₀
        have hm₀ := hP_mem p₀ hp₀P
        have hcop_Lq : Nat.Coprime L q :=
          Nat.Coprime.coprime_dvd_right hqQ₀ hm₀.2.2.2.2.1
        have hLq_le : L * q ≤ ⌊2 * x⌋₊ := by
          have h1 : L * q ≤ L * bigPart x H₀ γ p₀ :=
            Nat.mul_le_mul_left L (Nat.le_of_dvd (bigPart_pos x H₀ γ p₀) hqQ₀)
          have h2 : ((L * q : ℕ) : ℝ) ≤ 2 * x := by
            calc ((L * q : ℕ) : ℝ) ≤ ((L * bigPart x H₀ γ p₀ : ℕ) : ℝ) := by exact_mod_cast h1
              _ = (L : ℝ) * (bigPart x H₀ γ p₀ : ℝ) := by push_cast; rfl
              _ ≤ 2 * x := hm₀.2.2.2.2.2.1
          exact Nat.le_floor h2
        have hpc := AstraShunia.prefix_count Fq (X := ⌊2 * x⌋₊) (r := L) (t := t) (D := q)
          hL hqp.pos hcop_Lq hLq_le (fun p hp => by
            obtain ⟨hpP, hqQ⟩ := Finset.mem_filter.mp hp
            have hmp := hP_mem p hpP
            exact ⟨Nat.le_floor (by linarith only [hmp.2.2.1, hx100]), hmp.2.2.2.1,
              hqQ.trans (bigPart_dvd x H₀ γ p)⟩)
        have hfl_le : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
        calc (Fq.card : ℝ) ≤ 2 * (⌊2 * x⌋₊ : ℝ) / ((L * q : ℕ) : ℝ) := hpc
          _ ≤ 2 * (2 * x) / ((L : ℝ) * (q : ℝ)) := by
              push_cast; exact div_le_div_of_nonneg_right (by linarith only [hfl_le]) (by positivity)
          _ ≤ 4 * x / ((L : ℝ) * x ^ (H₀ * γ)) := by
              rw [show 2 * (2 * x) = 4 * x by ring]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hq_gt.le (Nat.cast_nonneg L))
      have hQbad_card : (Q_bad.card : ℝ) ≤ C_M * x ^ γ := by
        -- (x^(H₀ γ))^|Q_bad| ≤ M ⇒ |Q_bad| * H₀ γ log x ≤ log M ≤ C_M x^γ
        have hpow : (x ^ (H₀ * γ)) ^ Q_bad.card ≤ (M : ℝ) := by
          calc (x ^ (H₀ * γ)) ^ Q_bad.card
              = ∏ _q ∈ Q_bad, x ^ (H₀ * γ) := (Finset.prod_const _).symm
            _ ≤ ∏ q ∈ Q_bad, (q : ℝ) :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => (Finset.mem_filter.mp hq).2.le
            _ = ((∏ q ∈ Q_bad, q : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
            _ ≤ (M : ℝ) := by
                have hdvd : (∏ q ∈ Q_bad, q) ∣ M :=
                  (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
                    (Nat.prod_primeFactors_dvd M)
                exact_mod_cast Nat.le_of_dvd hM hdvd
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_rpow hxpos] at hlog
        have hHγ : (0 : ℝ) < H₀ * γ := mul_pos (by linarith only [hH₀_ge]) hγ0
        have h1 : (Q_bad.card : ℝ) * (H₀ * γ * Real.log x) ≤ C_M * x ^ γ := by
          linarith only [hlog, hM_log]
        -- Actually H₀ γ might be < 1! Better: just use Q_bad.card ≤ M.primeFactors.card ≤ 2 log M ≤ 2 C_M x^γ?
        -- WAIT: check 2 * 4 = 8 instead of 4! Wait: we want 4 * C_M, OR just use hQbad ≤ 2 * C_M * x^γ and bound B₂ by 8 C_M!
        -- Actually since x^(H₀ γ) ≥ 2 (as x^η ≥ 100000 and H₀ γ ≥ 40 γ > η!), we have 2 ^ |Q_bad| ≤ x^(H₀ γ * |Q_bad|) ≤ M,
        -- Wait: x^(H₀ γ) ≥ e² > 4! Because H₀ γ ≥ 40 γ > η_gap = γ/80, so x^(H₀ γ) ≥ x^η_gap ≥ 100000 > e^1!
        have hHγ_ge : Real.exp 1 ≤ x ^ (H₀ * γ) := by
          have h1' : x ^ η_gap ≤ x ^ (H₀ * γ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) (by dsimp only [η_gap, τ]; nlinarith only [hH₀_ge, hγ0])
          linarith only [Real.exp_one_lt_d9, hxη_ge100, h1']
        have hlogH : 1 ≤ H₀ * γ * Real.log x := by
          have := Real.log_le_log (Real.exp_pos 1) hHγ_ge
          rwa [Real.log_exp, Real.log_rpow hxpos] at this
        nlinarith only [h1, hlogH, Nat.cast_nonneg (α := ℝ) Q_bad.card]
      calc (B₂.card : ℝ)
          ≤ ((Q_bad.biUnion (fun q => P_rem.filter (fun p => q ∣ bigPart x H₀ γ p))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Q_bad, ((P_rem.filter (fun p => q ∣ bigPart x H₀ γ p)).card : ℝ) := by
            have hnat : (Q_bad.biUnion (fun q => P_rem.filter (fun p => q ∣ bigPart x H₀ γ p))).card ≤
                ∑ q ∈ Q_bad, (P_rem.filter (fun p => q ∣ bigPart x H₀ γ p)).card := Finset.card_biUnion_le
            calc _ ≤ ((∑ q ∈ Q_bad, (P_rem.filter (fun p => q ∣ bigPart x H₀ γ p)).card : ℕ) : ℝ) := by
                  exact_mod_cast hnat
              _ = _ := by push_cast; rfl
        _ ≤ ∑ _q ∈ Q_bad, (4 * x / ((L : ℝ) * x ^ (H₀ * γ))) := Finset.sum_le_sum hfib_le
        _ = (Q_bad.card : ℝ) * (4 * x / ((L : ℝ) * x ^ (H₀ * γ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_M * x ^ γ) * (4 * x / ((L : ℝ) * x ^ (H₀ * γ))) :=
            mul_le_mul_of_nonneg_right hQbad_card (by positivity)
        _ = 4 * C_M * x ^ (1 - (H₀ - 1) * γ) / (L : ℝ) := by
            have hpow_eq : x ^ γ * x / x ^ (H₀ * γ) = x ^ (1 - (H₀ - 1) * γ) := by
              rw [← Real.rpow_add_one hxpos.ne', ← Real.rpow_sub hxpos]; congr 1; ring
            calc (C_M * x ^ γ) * (4 * x / ((L : ℝ) * x ^ (H₀ * γ)))
                = 4 * C_M * (x ^ γ * x / x ^ (H₀ * γ)) / (L : ℝ) := by ring
              _ = _ := by rw [hpow_eq]
    -- Show B₁.card + B₂.card ≤ (1/4) x^(-τ) |P_rem|
    have hloss : (B₁.card : ℝ) + (B₂.card : ℝ) ≤ (1 / 4 : ℝ) * x ^ (-τ) * (P_rem.card : ℝ) := by
      have hB1_small : 2 * C_M * x ^ γ ≤ (1 / 8 : ℝ) * x ^ (-τ) * (x ^ (1 - δ) / (L : ℝ)) := by
        have hcoef : 16 * C_M ≤ x ^ η_gap := by
          have : 16 * C_M ≤ C_prune := by
            have h1 : (1 : ℝ) ≤ 1 / η_gap := by
              rw [one_le_div hη_pos]; dsimp only [η_gap, τ]; linarith only [hγ_small]
            have h2 : 16 * C_M ≤ 100000 * (C_M + 1) * (1 / η_gap) := by nlinarith only [h1, hCM]
            dsimp only [C_prune]; linarith only [h2]
          linarith only [this, hCprune_le]
        rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr hL)]
        calc 2 * C_M * x ^ γ * (L : ℝ)
            ≤ (1 / 8 : ℝ) * (16 * C_M) * x ^ γ * x ^ (1 / 7 : ℝ) := by
              have : 2 * C_M * x ^ γ = (1 / 8 : ℝ) * (16 * C_M) * x ^ γ := by ring
              rw [this]; exact mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ ≤ (1 / 8 : ℝ) * x ^ η_gap * x ^ γ * x ^ (1 / 7 : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcoef (by norm_num)) (by positivity)) (by positivity)
          _ = (1 / 8 : ℝ) * x ^ (η_gap + γ + 1 / 7) := by
              rw [mul_assoc, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
          _ ≤ (1 / 8 : ℝ) * x ^ (-τ + (1 - δ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) ?_) (by norm_num)
              dsimp only [η_gap, τ]; linarith only [hδ_small, hγ_small]
          _ = (1 / 8 : ℝ) * x ^ (-τ) * x ^ (1 - δ) := by rw [Real.rpow_add hxpos]; ring
      have hB2_small : 4 * C_M * x ^ (1 - (H₀ - 1) * γ) / (L : ℝ) ≤
          (1 / 8 : ℝ) * x ^ (-τ) * (x ^ (1 - δ) / (L : ℝ)) := by
        have hcoef : 32 * C_M ≤ x ^ η_gap := by
          have : 32 * C_M ≤ C_prune := by
            have h1 : (1 : ℝ) ≤ 1 / η_gap := by
              rw [one_le_div hη_pos]; dsimp only [η_gap, τ]; linarith only [hγ_small]
            have h2 : 32 * C_M ≤ 100000 * (C_M + 1) * (1 / η_gap) := by nlinarith only [h1, hCM]
            dsimp only [C_prune]; linarith only [h2]
          linarith only [this, hCprune_le]
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
        calc 4 * C_M * x ^ (1 - (H₀ - 1) * γ)
            = (1 / 8 : ℝ) * (32 * C_M) * x ^ (1 - (H₀ - 1) * γ) := by ring
          _ ≤ (1 / 8 : ℝ) * x ^ η_gap * x ^ (1 - (H₀ - 1) * γ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num)) (by positivity)
          _ = (1 / 8 : ℝ) * x ^ (η_gap + (1 - (H₀ - 1) * γ)) := by rw [mul_assoc, ← Real.rpow_add hxpos]
          _ ≤ (1 / 8 : ℝ) * x ^ (-τ + (1 - δ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) ?_) (by norm_num)
              dsimp only [η_gap, τ]; nlinarith only [hH₀_ge, hγ0, hδ_small]
          _ = (1 / 8 : ℝ) * x ^ (-τ) * x ^ (1 - δ) := by rw [Real.rpow_add hxpos]; ring
      have hcard_mul : (1 / 4 : ℝ) * x ^ (-τ) * (x ^ (1 - δ) / (L : ℝ)) ≤
          (1 / 4 : ℝ) * x ^ (-τ) * (P_rem.card : ℝ) :=
        mul_le_mul_of_nonneg_left hP_card (by positivity)
      linarith only [hB₁_le, hB₂_le, hB1_small, hB2_small, hcard_mul]
    have hcov : P_rem ⊆ P₁ ∪ (B₁ ∪ B₂) := fun p hp => by
      by_cases h1 : Nat.Coprime p M
      · by_cases h2 : Nat.Coprime (bigPart x H₀ γ p) M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
    have hcard_ub : (P_rem.card : ℝ) ≤ (P₁.card : ℝ) + ((B₁.card : ℝ) + (B₂.card : ℝ)) := by
      have hnat : P_rem.card ≤ P₁.card + (B₁.card + B₂.card) :=
        (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      exact_mod_cast hnat
    linarith only [hcard_ub, hloss]
  -- Step 2: Set K₀ = ⌊32 x^δ⌋₊ + 1 and prepare the induction invariant!
  set K₀ : ℕ := ⌊32 * x ^ δ⌋₊ + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  have hK₀_le : (K₀ : ℝ) ≤ 33 * x ^ δ := by
    have h1 : (⌊32 * x ^ δ⌋₊ : ℝ) ≤ 32 * x ^ δ := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith only [hx100]) hδ0.le
    dsimp only [K₀]; push_cast; linarith only [h1, h2]
  have hK₀_lemma51 : ∀ T : Finset ℕ, T ⊆ P₁ → (P_rem.card : ℝ) / 2 ≤ (T.card : ℝ) →
      ∀ (l : ℕ) (χ : Fin l → DirichletCharacter ℂ M),
        (∀ i j : Fin l, i ≠ j → ¬ CharEquivMod L (χ i) (χ j)) →
        (∀ i : Fin l, (1 / 2 : ℝ) ≤ ‖charMean T (χ i)‖) → l ≤ K₀ := by
    intro T hT hTcard l χ hineq hmean
    have hT_bd : x ^ (1 - δ) / (2 * (L : ℝ)) ≤ (T.card : ℝ) := by
      have : x ^ (1 - δ) / (2 * (L : ℝ)) = (x ^ (1 - δ) / (L : ℝ)) / 2 := by ring
      rw [this]; linarith only [hP_card, hTcard]
    have hl_real := hlem51 x hx1 L t hL hL_le htL T
      (fun p hp => by
        have hm := hP_mem p (Finset.filter_subset _ _ (hT hp))
        exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩)
      hT_bd l (fun _ => M) (fun _ => hM) (fun _ => hM_le_L0) χ hineq hmean
    have hfl : l ≤ ⌊32 * x ^ δ⌋₊ := Nat.le_floor hl_real
    dsimp only [K₀]; omega
  -- Step 3: Bound the step loss: 4 K₀² x^(-3τ) * (log₂(4 K₀) + 2) ≤ (1/2) x^(-τ)!
  have hstep_loss_small :
      4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)) * ((Nat.log 2 (4 * K₀) : ℝ) + 2) ≤ (1 / 2 : ℝ) * x ^ (-τ) := by
    have h4K₀_le : ((4 * K₀ : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h1 : (132 : ℝ) ≤ x ^ η_gap := by linarith only [hxη_ge100]
      calc ((4 * K₀ : ℕ) : ℝ) = 4 * (K₀ : ℝ) := by push_cast; rfl
        _ ≤ 4 * (33 * x ^ δ) := mul_le_mul_of_nonneg_left hK₀_le (by norm_num)
        _ = 132 * x ^ δ := by ring
        _ ≤ x ^ η_gap * x ^ δ := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = x ^ (η_gap + δ) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100])
            (by dsimp only [η_gap, τ]; linarith only [hδ_small, hγ_small])
    have hlog2_le : (Nat.log 2 (4 * K₀) : ℝ) + 2 ≤ 2 * Real.log x := by
      have h2pow : (2 : ℕ) ^ Nat.log 2 (4 * K₀) ≤ 4 * K₀ := Nat.pow_log_le_self 2 (by omega)
      have h2R : (2 : ℝ) ^ Nat.log 2 (4 * K₀) ≤ x ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast h2pow : (2 : ℝ) ^ Nat.log 2 (4 * K₀) ≤ ((4 * K₀ : ℕ) : ℝ)).trans h4K₀_le
      have hlog := Real.log_le_log (by positivity) h2R
      rw [Real.log_pow, Real.log_rpow hxpos] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hlogx_ge4 : 4 ≤ Real.log x := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hx100
        have h100 : (4 : ℝ) < Real.log 100 := by
          have he4 : Real.exp 4 < 100 := by
            have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
            calc Real.exp 4 = Real.exp (((4 : ℕ) : ℝ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ (4 : ℕ) := by rw [Real.exp_nat_mul]
              _ < 3 ^ (4 : ℕ) := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
              _ < 100 := by norm_num
          have := Real.log_lt_log (Real.exp_pos 4) he4
          rwa [Real.log_exp] at this
        linarith only [this, h100]
      nlinarith only [hlog, hlog2, hlogx_ge4, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (4 * K₀))]
    have hlogx_η : Real.log x ≤ (1 / η_gap) * x ^ η_gap := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos η_gap)
      rw [Real.log_rpow hxpos] at h
      calc Real.log x = (1 / η_gap) * (η_gap * Real.log x) := by field_simp [hη_pos.ne']
        _ ≤ (1 / η_gap) * x ^ η_gap := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    have hcoef_le : 2 * (4 * 33 ^ 2) * (1 / η_gap) ≤ (1 / 2 : ℝ) * x ^ η_gap := by
      have h1 : 4 * (4 * 33 ^ 2) * (1 / η_gap) ≤ C_prune := by
        have hCM1 : (1 : ℝ) ≤ C_M + 1 := by linarith only [hCM]
        have h2 : 4 * (4 * 33 ^ 2) * (1 / η_gap) ≤ 100000 * (C_M + 1) * (1 / η_gap) := by
          have : (4 * (4 * 33 ^ 2) : ℝ) ≤ 100000 * (C_M + 1) := by nlinarith only [hCM1]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        dsimp only [C_prune]; linarith only [h2]
      linarith only [h1, hCprune_le]
    calc 4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)) * ((Nat.log 2 (4 * K₀) : ℝ) + 2)
        ≤ 4 * (33 * x ^ δ) ^ 2 * x ^ (-(3 * τ)) * (2 * ((1 / η_gap) * x ^ η_gap)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hK₀_le 2) (by norm_num)) (by positivity))
            (hlog2_le.trans (mul_le_mul_of_nonneg_left hlogx_η (by norm_num)))
            (by positivity) (by positivity)
      _ = (2 * (4 * 33 ^ 2) * (1 / η_gap)) * ((x ^ δ) ^ 2 * x ^ (-(3 * τ)) * x ^ η_gap) := by ring
      _ ≤ ((1 / 2 : ℝ) * x ^ η_gap) * ((x ^ δ) ^ 2 * x ^ (-(3 * τ)) * x ^ η_gap) :=
          mul_le_mul_of_nonneg_right hcoef_le (by positivity)
      _ = (1 / 2 : ℝ) * x ^ (2 * δ + 2 * η_gap - 3 * τ) := by
          rw [← Real.rpow_natCast (x ^ δ) 2, ← Real.rpow_mul hxpos.le]
          push_cast
          rw [mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ (1 / 2 : ℝ) * x ^ (-τ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx100]) ?_) (by norm_num)
          dsimp only [η_gap, τ]; linarith only [hδ_small, hγ0]
  have hK₀ε_half : (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)) ≤ 1 / 2 := by
    have hge1 : (1 : ℝ) ≤ (Nat.log 2 (4 * K₀) : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (4 * K₀))]
    have h1 : 4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)) ≤ (1 / 2 : ℝ) * x ^ (-τ) := by
      have hmul := mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ 4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)))
      linarith only [hmul, hstep_loss_small]
    have hx_le1 : x ^ (-τ) ≤ 1 := by
      rw [Real.rpow_neg hxpos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith only [hx100]) hτ_pos.le)
    linarith only [h1, hx_le1]
  -- Step 4: Iterated fiber-shrinking (induction on remaining budget `Nat.log 2 (4 * K₀) + 1 - k`)!
  have hiter :
      ∀ (rem : ℕ) (k : ℕ) (T : Finset ℕ) (hT : T ⊆ P₁),
        k + rem = Nat.log 2 (4 * K₀) + 1 →
        (1 - (1 / 4 : ℝ) * x ^ (-τ) - (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)))) * (P_rem.card : ℝ) ≤ (T.card : ℝ) →
        2 ^ k ≤ ((ratioSubgroup M T (fun p hp => (Finset.mem_filter.mp (hT hp)).2.1)).subgroupOf
          (subgroupGt hLM t htL)).index →
        ∃ S : Finset ℕ, ∃ hS_sub : S ⊆ P₁,
          (1 - x ^ (-τ)) * (P_rem.card : ℝ) ≤ (S.card : ℝ) ∧
          (∀ χ : DirichletCharacter ℂ M,
            (∃ d ∈ ratioSubgroup M S (fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2.1), χ (d : ZMod M) ≠ 1) →
            x ^ (-(3 * τ)) ≤ 1 - ‖charMean S χ‖) := by
    intro rem
    induction rem with
    | zero =>
      -- Impossible for any step to happen since 2^(log₂(4 K₀) + 1) > 4 K₀!
      intro k T hT hsum hTcard h2k
      have hk_eq : k = Nat.log 2 (4 * K₀) + 1 := by omega
      have hT_half : (P_rem.card : ℝ) / 2 ≤ (T.card : ℝ) := by
        have h1 : (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) ≤ (1 / 2 : ℝ) * x ^ (-τ) := by
          have hk_le : (k : ℝ) ≤ (Nat.log 2 (4 * K₀) : ℝ) + 2 := by rw [hk_eq]; push_cast; linarith
          calc (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)))
              ≤ ((Nat.log 2 (4 * K₀) : ℝ) + 2) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) :=
                mul_le_mul_of_nonneg_right hk_le (by positivity)
            _ ≤ (1 / 2 : ℝ) * x ^ (-τ) := by linarith only [hstep_loss_small]
        have hxτ_le : x ^ (-τ) ≤ 1 / 4 := by
          rw [Real.rpow_neg hxpos.le]
          calc (x ^ τ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hxτ_ge4
            _ = 1 / 4 := by norm_num
        have hfrac : (1 / 2 : ℝ) ≤ 1 - (1 / 4 : ℝ) * x ^ (-τ) - (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) := by
          linarith only [h1, hxτ_le]
        have hmul := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg P_rem.card)
        linarith only [hmul, hTcard]
      have hT_ne : T.Nonempty := by
        have hP_pos : (0 : ℝ) < (P_rem.card : ℝ) :=
          lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hxpos _) (Nat.cast_pos.mpr hL)) hP_card
        have hT_posR : (0 : ℝ) < (T.card : ℝ) := by linarith only [hP_pos, hT_half]
        exact Finset.card_pos.mp (Nat.cast_pos.mp hT_posR)
      have hidx_le := ratioSubgroup_index_le hLM htL ht4 T hT_ne
        (fun p hp => (Finset.mem_filter.mp (hT hp)).2.1)
        (fun p hp => (hP_mem p (Finset.filter_subset _ _ (hT hp))).2.2.2.1)
        (hK₀_lemma51 T hT hT_half)
      have hgt : 4 * K₀ < 2 ^ k := by
        rw [hk_eq]; exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) (4 * K₀)
      omega
    | succ rem ih =>
      intro k T hT hsum hTcard h2k
      have hk_le : (k : ℝ) ≤ (Nat.log 2 (4 * K₀) : ℝ) + 2 := by
        have : k ≤ Nat.log 2 (4 * K₀) + 1 := by omega
        have hR : (k : ℝ) ≤ ((Nat.log 2 (4 * K₀) + 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith only [hR]
      have hk_loss : (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) ≤ (1 / 2 : ℝ) * x ^ (-τ) := by
        calc (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)))
            ≤ ((Nat.log 2 (4 * K₀) : ℝ) + 2) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ ≤ (1 / 2 : ℝ) * x ^ (-τ) := by linarith only [hstep_loss_small]
      have hT_ge_1mτ : (1 - x ^ (-τ)) * (P_rem.card : ℝ) ≤ (T.card : ℝ) := by
        have hxτ_nn : 0 ≤ x ^ (-τ) := Real.rpow_nonneg hxpos.le (-τ)
        have h1 : 1 - x ^ (-τ) ≤ 1 - (1 / 4 : ℝ) * x ^ (-τ) - (k : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) := by
          linarith only [hk_loss, hxτ_nn]
        exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hTcard
      by_cases hgap_ok : ∀ χ : DirichletCharacter ℂ M,
          (∃ d ∈ ratioSubgroup M T (fun p hp => (Finset.mem_filter.mp (hT hp)).2.1), χ (d : ZMod M) ≠ 1) →
          x ^ (-(3 * τ)) ≤ 1 - ‖charMean T χ‖
      · exact ⟨T, hT, hT_ge_1mτ, hgap_ok⟩
      · push Not at hgap_ok
        obtain ⟨χ, hnontriv, hclose⟩ := hgap_ok
        have hxτ_le : x ^ (-τ) ≤ 1 / 4 := by
          rw [Real.rpow_neg hxpos.le]
          calc (x ^ τ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hxτ_ge4
            _ = 1 / 4 := by norm_num
        have hT_half : (P_rem.card : ℝ) / 2 ≤ (T.card : ℝ) := by
          have h1 : (1 / 2 : ℝ) ≤ 1 - x ^ (-τ) := by linarith only [hxτ_le]
          have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg P_rem.card)
          linarith only [hmul, hT_ge_1mτ]
        have hT_ne : T.Nonempty := by
          have hP_pos : (0 : ℝ) < (P_rem.card : ℝ) :=
            lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hxpos _) (Nat.cast_pos.mpr hL)) hP_card
          have hT_posR : (0 : ℝ) < (T.card : ℝ) := by linarith only [hP_pos, hT_half]
          exact Finset.card_pos.mp (Nat.cast_pos.mp hT_posR)
        obtain ⟨T', hT'_sub, _, hT'_card, _, hidx_double⟩ :=
          prune_one_step hLM htL hK₀_pos (Real.rpow_pos_of_pos hxpos (-(3 * τ))) hK₀ε_half T hT_ne
            (fun p hp => (Finset.mem_filter.mp (hT hp)).2.1)
            (fun p hp => (hP_mem p (Finset.filter_subset _ _ (hT hp))).2.2.2.1)
            (hK₀_lemma51 T hT hT_half) χ hnontriv hclose
        have hT'_sub_P1 : T' ⊆ P₁ := hT'_sub.trans hT
        have hT'_card_next :
            (1 - (1 / 4 : ℝ) * x ^ (-τ) - ((k + 1 : ℕ) : ℝ) * (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)))) *
              (P_rem.card : ℝ) ≤ (T'.card : ℝ) := by
          have hT_le_P : (T.card : ℝ) ≤ (P_rem.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (hT.trans (Finset.filter_subset _ _))
          have h1 : (T.card : ℝ) - (4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ))) * (P_rem.card : ℝ) ≤ (T'.card : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hT_le_P
              (by positivity : 0 ≤ 4 * (K₀ : ℝ) ^ 2 * x ^ (-(3 * τ)))
            linarith only [hT'_card, hmul]
          push_cast
          linarith only [h1, hTcard]
        have h2k_next : 2 ^ (k + 1) ≤
            ((ratioSubgroup M T' (fun p hp => (Finset.mem_filter.mp (hT'_sub_P1 hp)).2.1)).subgroupOf
              (subgroupGt hLM t htL)).index := by
          rw [pow_succ']
          exact (Nat.mul_le_mul_left 2 h2k).trans hidx_double
        exact ih (k + 1) T' hT'_sub_P1 (by omega) hT'_card_next h2k_next
  obtain ⟨S, hS_sub_P1, hS_card, hS_gap⟩ := hiter (Nat.log 2 (4 * K₀) + 1) 0 P₁ (Finset.Subset.refl _)
    (by omega) (by simpa using hP₁_card) (by rw [pow_zero]; exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  have hS_sub_P : S ⊆ P_rem := hS_sub_P1.trans (Finset.filter_subset _ _)
  have hS_cop : ∀ p ∈ S, Nat.Coprime p M := fun p hp => (Finset.mem_filter.mp (hS_sub_P1 hp)).2.1
  have hS_Qcop : ∀ p ∈ S, Nat.Coprime (bigPart x H₀ γ p) M := fun p hp => (Finset.mem_filter.mp (hS_sub_P1 hp)).2.2
  have hS_half : (P_rem.card : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hxτ_le : x ^ (-τ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hxpos.le]
      calc (x ^ τ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hxτ_ge4
        _ = 1 / 4 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - x ^ (-τ) by linarith only [hxτ_le])
      (Nat.cast_nonneg P_rem.card)
    linarith only [hmul, hS_card]
  have hS_ne : S.Nonempty := by
    have hP_pos : (0 : ℝ) < (P_rem.card : ℝ) :=
      lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hxpos _) (Nat.cast_pos.mpr hL)) hP_card
    have hS_posR : (0 : ℝ) < (S.card : ℝ) := by linarith only [hP_pos, hS_half]
    exact Finset.card_pos.mp (Nat.cast_pos.mp hS_posR)
  have hI_le := ratioSubgroup_index_le hLM htL ht4 S hS_ne hS_cop
    (fun p hp => (hP_mem p (hS_sub_P hp)).2.2.2.1) (hK₀_lemma51 S hS_sub_P1 hS_half)
  exact ⟨{
    S := S
    K₀ := K₀
    hK₀_pos := hK₀_pos
    hS_sub := hS_sub_P
    hS_ne := hS_ne
    hS_cop := hS_cop
    hS_Qcop := hS_Qcop
    hS_card := hS_card
    hI_le := hI_le
    hgap := hS_gap
  }, hK₀_le⟩

/-! ### Part 4: Lemma 5.3 (random pair coverage) and Lemma 5.4 (sublist deletion) -/

/-- Direct Fourier covering criterion (eq. (5.5)): if the sum of absolute values of
nonidentity Bernoulli Fourier terms is strictly below `1`, then subset products cover `G`. -/
theorem subset_products_of_fourier_lt_one {G ι : Type*} [CommGroup G] [Fintype G]
    (s : Finset ι) (f : ι → G)
    (hsum : (∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive G) ℂ)).erase 1,
      ‖∏ i ∈ s, (1 + ψ (ofMul (f i))) / 2‖) < 1)
    (g : G) :
    ∃ u ⊆ s, ∏ i ∈ u, f i = g := by
  by_contra hmiss; push Not at hmiss
  let A : AddChar (Additive G) ℂ → ℂ := fun ψ =>
    ψ (ofMul g⁻¹) * ∏ i ∈ s, (1 + ψ (ofMul (f i))) / 2
  have hzero : ∑ ψ : AddChar (Additive G) ℂ, A ψ = 0 := by
    simp only [A, Finset.prod_div_distrib, Finset.prod_const, ← mul_div_assoc, ← Finset.sum_div]
    rw [AstraShunia.subset_fourier_vanishing s f g hmiss, zero_div]
  have hid : A 1 = 1 := by simp [A, show (1 : ℂ) + 1 = 2 by norm_num]
  have hS : ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive G) ℂ)).erase 1, A ψ = -1 := by
    have h := Finset.sum_erase_add Finset.univ A (Finset.mem_univ 1)
    rw [hzero, hid] at h
    exact eq_neg_of_add_eq_zero_left h
  have hlt : ‖∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive G) ℂ)).erase 1, A ψ‖ < 1 := by
    calc ‖∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive G) ℂ)).erase 1, A ψ‖
        ≤ ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive G) ℂ)).erase 1, ‖A ψ‖ := norm_sum_le _ _
      _ = ∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive G) ℂ)).erase 1,
            ‖∏ i ∈ s, (1 + ψ (ofMul (f i))) / 2‖ := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          dsimp only [A]; rw [norm_mul, AddChar.norm_apply, one_mul]
      _ < 1 := hsum
  rw [hS, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Cauchy–Schwarz pair contraction (proof of Lemma 5.3): for any character `χ` mod `M`
with `1 - ‖μ_S(χ)‖ ≥ η` (`0 ≤ η ≤ 1`),
`(|S|² )⁻¹ ∑_{p, p' ∈ S} ‖(1 + χ(p' / p)) / 2‖ ≤ 1 - η / 4`. -/
lemma pair_chord_contraction
    {M : ℕ} [NeZero M] (S : Finset ℕ) (hSne : S.Nonempty) (hScop : ∀ p ∈ S, Nat.Coprime p M)
    (χ : DirichletCharacter ℂ M) {η : ℝ} (hη0 : 0 ≤ η) (hgap : η ≤ 1 - ‖charMean S χ‖) :
    ((S.card : ℝ) ^ 2)⁻¹ *
      (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖) ≤ 1 - η / 4 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hχ_norm : ∀ p ∈ S, ‖χ (p : ZMod M)‖ = 1 := fun p hp =>
    dirichlet_norm_eq_one_of_isUnit χ ((ZMod.isUnit_iff_coprime p M).mpr (hScop p hp))
  have hχ_inv : ∀ p ∈ S, (χ (p : ZMod M))⁻¹ = starRingEnd ℂ (χ (p : ZMod M)) := fun p hp => by
    have h1 := hχ_norm p hp
    have hne : χ (p : ZMod M) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; norm_num at h1
    have hconj : starRingEnd ℂ (χ (p : ZMod M)) * χ (p : ZMod M) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
    exact (eq_inv_of_mul_eq_one_left hconj).symm
  -- Exact second moment of ‖(1 + χ(p'/p)) / 2‖ over S × S equals (1 + ‖μ_S(χ)‖²) / 2
  have h2nd : ((S.card : ℝ) ^ 2)⁻¹ *
      (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖ ^ 2) =
      (1 + ‖charMean S χ‖ ^ 2) / 2 := by
    have hterm : ∀ p ∈ S, ∀ p' ∈ S,
        ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖ ^ 2 =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * (χ (p' : ZMod M) * starRingEnd ℂ (χ (p : ZMod M))).re := by
      intro p hp p' hp'
      rw [hχ_inv p hp, norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_add,
        Complex.normSq_one, ← Complex.sq_norm, norm_mul, Complex.norm_conj, hχ_norm p' hp', hχ_norm p hp]
      simp; ring
    have hdouble :
        (∑ p ∈ S, ∑ p' ∈ S, (χ (p' : ZMod M) * starRingEnd ℂ (χ (p : ZMod M))).re) =
        (S.card : ℝ) ^ 2 * ‖charMean S χ‖ ^ 2 := by
      have hC : (∑ p ∈ S, ∑ p' ∈ S, χ (p' : ZMod M) * starRingEnd ℂ (χ (p : ZMod M))) =
          ((S.card : ℝ) ^ 2 * ‖charMean S χ‖ ^ 2 : ℝ) := by
        rw [Finset.sum_comm, ← Finset.sum_mul_sum, ← map_sum (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hμ : ‖∑ p ∈ S, χ (p : ZMod M)‖ = (S.card : ℝ) * ‖charMean S χ‖ := by
          dsimp only [charMean]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
            mul_inv_cancel_left₀ hS_pos.ne']
        rw [hμ, mul_pow]
      have hre := congrArg Complex.re hC
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      simp_rw [Complex.re_sum] at hre
      exact hre
    rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => hterm p hp p' hp']
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hdouble]
    have hne : (S.card : ℝ) ≠ 0 := hS_pos.ne'
    field_simp [hne]
  -- Cauchy–Schwarz on S ×ˢ S
  set E1 : ℝ := ((S.card : ℝ) ^ 2)⁻¹ *
    (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖)
  have hE1_sq : E1 ^ 2 ≤ (1 + ‖charMean S χ‖ ^ 2) / 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S ×ˢ S)
      (f := fun x : ℕ × ℕ => ‖(1 + χ (x.2 : ZMod M) * (χ (x.1 : ZMod M))⁻¹) / 2‖)
    rw [Finset.sum_product, Finset.sum_product, Finset.card_product, Nat.cast_mul, ← sq] at hcs
    have h1 : E1 ^ 2 ≤ ((S.card : ℝ) ^ 2)⁻¹ *
        (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖ ^ 2) := by
      dsimp only [E1]
      rw [mul_pow, inv_pow]
      have hne : (S.card : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hS_pos.ne'
      calc (((S.card : ℝ) ^ 2) ^ 2)⁻¹ * (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖) ^ 2
          ≤ (((S.card : ℝ) ^ 2) ^ 2)⁻¹ * ((S.card : ℝ) ^ 2 *
              ∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by field_simp [hne]
    exact h1.trans h2nd.le
  -- Check (1 + (1 - η)²) / 2 ≤ (1 - η/4)² for 0 ≤ η ≤ 1!
  have hη_le1 : η ≤ 1 := by linarith only [hgap, norm_nonneg (charMean S χ)]
  have hμ_sq : ‖charMean S χ‖ ^ 2 ≤ (1 - η) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hgap]) 2
  have hsq_le : E1 ^ 2 ≤ (1 - η / 4) ^ 2 := by
    have hquad : (1 + (1 - η) ^ 2) / 2 ≤ (1 - η / 4) ^ 2 := by nlinarith only [hη0, hη_le1]
    linarith only [hE1_sq, hμ_sq, hquad]
  exact le_of_sq_le_sq hsq_le (by linarith only [hη_le1])

/-- Helper for Lemma 5.3: if a tuple `ω ∈ (S × S)^s` has Fourier observable `< 1`, then
selecting one entry from each pair covers the entire coset `p₀^s D`. -/
private lemma pair_tuple_covers_of_fourier_lt_one
    {M s : ℕ} [NeZero M] (S : Finset ℕ) (hScop : ∀ p ∈ S, Nat.Coprime p M)
    (p₀ : ℕ) (hp₀ : p₀ ∈ S) (ω : Fin s → ℕ × ℕ) (hω_mem : ∀ i : Fin s, (ω i).1 ∈ S ∧ (ω i).2 ∈ S)
    (hsum :
      (∑ ψ ∈ (Finset.univ : Finset (AddChar (Additive (ratioSubgroup M S hScop)) ℂ)).erase 1,
        ‖∏ i : Fin s, (1 + ψ (ofMul (⟨ZMod.unitOfCoprime (ω i).2 (hScop _ (hω_mem i).2) *
            (ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1))⁻¹,
          Subgroup.subset_closure ⟨(ω i).2, (hω_mem i).2, (ω i).1, (hω_mem i).1, rfl⟩⟩ :
          ratioSubgroup M S hScop))) / 2‖) < 1) :
    ∀ d ∈ ratioSubgroup M S hScop, ∃ choice : Fin s → Bool,
      (∏ i : Fin s, ((if choice i then (ω i).2 else (ω i).1 : ℕ) : ZMod M)) =
      ((p₀ : ZMod M) ^ s) * (d : ZMod M) := by
  set D := ratioSubgroup M S hScop
  let ratio : Fin s → D := fun i =>
    ⟨ZMod.unitOfCoprime (ω i).2 (hScop _ (hω_mem i).2) *
      (ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1))⁻¹,
      Subgroup.subset_closure ⟨(ω i).2, (hω_mem i).2, (ω i).1, (hω_mem i).1, rfl⟩⟩
  intro d hd
  let u₀ : (ZMod M)ˣ := ZMod.unitOfCoprime p₀ (hScop p₀ hp₀)
  let u₁ : (ZMod M)ˣ := ∏ i : Fin s, ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1)
  have hshift_D : u₀ ^ s * u₁⁻¹ ∈ D := by
    have heq : u₀ ^ s * u₁⁻¹ =
        ∏ i : Fin s, (u₀ * (ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1))⁻¹) := by
      dsimp only [u₁]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib]
    rw [heq]
    exact Subgroup.prod_mem D fun i _ =>
      Subgroup.subset_closure ⟨p₀, hp₀, (ω i).1, (hω_mem i).1, rfl⟩
  let target : D := ⟨u₀ ^ s * u₁⁻¹ * d, D.mul_mem hshift_D hd⟩
  obtain ⟨u, _, hu_eq⟩ := subset_products_of_fourier_lt_one Finset.univ ratio hsum target
  refine ⟨fun i => decide (i ∈ u), ?_⟩
  have hprod_val : (u₁ * (∏ i ∈ u, (ratio i).1) : (ZMod M)ˣ) = u₀ ^ s * d := by
    have h1 : (∏ i ∈ u, (ratio i).1) = (target : (ZMod M)ˣ) := by
      have := congrArg (D.subtype) hu_eq
      simpa only [map_prod, Subgroup.coe_subtype] using this
    rw [h1]
    dsimp only [target]
    calc u₁ * (u₀ ^ s * u₁⁻¹ * d) = u₀ ^ s * (u₁ * u₁⁻¹) * d := by ac_rfl
      _ = u₀ ^ s * d := by rw [mul_inv_cancel, mul_one]
  have hcast := congrArg (fun g : (ZMod M)ˣ => (g : ZMod M)) hprod_val
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, u₀, ZMod.coe_unitOfCoprime] at hcast
  rw [← hcast]
  have hfactor : ∀ i : Fin s,
      ((if decide (i ∈ u) then (ω i).2 else (ω i).1 : ℕ) : ZMod M) =
      ((ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1) : (ZMod M)ˣ) : ZMod M) *
        (if i ∈ u then ((ratio i).1 : ZMod M) else 1) := by
    intro i
    by_cases hi : i ∈ u
    · simp only [hi, decide_true, ↓reduceIte, ratio, Units.val_mul]
      rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ZMod.coe_unitOfCoprime]
    · simp [hi, ZMod.coe_unitOfCoprime]
  calc (∏ i : Fin s, ((if decide (i ∈ u) then (ω i).2 else (ω i).1 : ℕ) : ZMod M))
      = ∏ i : Fin s, (((ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1) : (ZMod M)ˣ) : ZMod M) *
          (if i ∈ u then ((ratio i).1 : ZMod M) else 1)) := Finset.prod_congr rfl fun i _ => hfactor i
    _ = (∏ i : Fin s, ((ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1) : (ZMod M)ˣ) : ZMod M)) *
          (∏ i : Fin s, if i ∈ u then ((ratio i).1 : ZMod M) else 1) := Finset.prod_mul_distrib
    _ = (u₁ : ZMod M) * (∏ i ∈ u, ((ratio i).1 : ZMod M)) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 1
        dsimp only [u₁]
        simpa only [Units.coeHom_apply] using (map_prod (Units.coeHom (ZMod M))
          (fun i : Fin s => ZMod.unitOfCoprime (ω i).1 (hScop _ (hω_mem i).1)) Finset.univ).symm
    _ = (u₁ : ZMod M) * ((∏ i ∈ u, (ratio i).1 : (ZMod M)ˣ) : ZMod M) := by
        congr 1
        simpa only [Units.coeHom_apply] using (map_prod (Units.coeHom (ZMod M))
          (fun i : Fin s => (ratio i).1) u).symm

/-- Pair ratio `(ω i).2 / (ω i).1` in `ratioSubgroup M S hScop` (defaulting to `1` outside `S`). -/
private def pairRatio (M : ℕ) (S : Finset ℕ) (hScop : ∀ p ∈ S, Nat.Coprime p M)
    (ab : ℕ × ℕ) : ratioSubgroup M S hScop :=
  if h : ab.1 ∈ S ∧ ab.2 ∈ S then
    ⟨ZMod.unitOfCoprime ab.2 (hScop _ h.2) * (ZMod.unitOfCoprime ab.1 (hScop _ h.1))⁻¹,
      Subgroup.subset_closure ⟨ab.2, h.2, ab.1, h.1, rfl⟩⟩
  else 1

/-- Helper for Lemma 5.3: expected Bernoulli product norm over `(S × S)^s` for any nonidentity
character `ψ` of `D = ratioSubgroup M S`, using character extension and `pair_chord_contraction`. -/
private lemma pair_char_expectation_bound
    {M s : ℕ} [NeZero M] (S : Finset ℕ) (hSne : S.Nonempty) (hScop : ∀ p ∈ S, Nat.Coprime p M)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hgap : ∀ χ : DirichletCharacter ℂ M,
      (∃ d ∈ ratioSubgroup M S hScop, χ (d : ZMod M) ≠ 1) → η ≤ 1 - ‖charMean S χ‖)
    (ψ : AddChar (Additive (ratioSubgroup M S hScop)) ℂ) (hψ_ne1 : ψ ≠ 1) :
    ((Fintype.piFinset (fun _ : Fin s => S ×ˢ S)).card : ℝ)⁻¹ *
      (∑ ω ∈ Fintype.piFinset (fun _ : Fin s => S ×ˢ S),
        ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M S hScop (ω i)))) / 2‖) ≤
      Real.exp (-(s : ℝ) * η / 4) := by
  let D := ratioSubgroup M S hScop
  let Ω := Fintype.piFinset (fun _ : Fin s => S ×ˢ S)
  have hΩ_card : (Ω.card : ℝ) = ((S.card : ℝ) ^ 2) ^ s := by
    dsimp only [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_product, Nat.cast_pow, Nat.cast_mul, sq]
  obtain ⟨χ_add, hχ_ext⟩ := exists_addChar_extension D ψ
  let χ : DirichletCharacter ℂ M := addCharToDirichlet χ_add
  have hχ_D : ∀ d : D, χ (d.1 : ZMod M) = ψ (ofMul d) := fun d => by
    dsimp only [χ]; rw [addCharToDirichlet_apply_unit, hχ_ext d]
  have hχ_nontriv : ∃ d ∈ D, χ (d : ZMod M) ≠ 1 := by
    by_contra hall; push Not at hall
    apply hψ_ne1
    ext a
    have ha : a = ofMul (Additive.toMul a) := rfl
    rw [ha, ← hχ_D (Additive.toMul a), hall _ (Additive.toMul a).2]; rfl
  have hpair := pair_chord_contraction S hSne hScop χ hη0 (hgap χ hχ_nontriv)
  have hfact_sum :
      (∑ ω ∈ Ω, ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M S hScop (ω i)))) / 2‖) =
      (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖) ^ s := by
    have hterm : ∀ ω ∈ Ω,
        ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M S hScop (ω i)))) / 2‖ =
        ∏ i : Fin s, ‖(1 + χ ((ω i).2 : ZMod M) * (χ ((ω i).1 : ZMod M))⁻¹) / 2‖ := by
      intro ω hω
      rw [norm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hmem := Finset.mem_product.mp (Fintype.mem_piFinset.mp hω i)
      rw [← hχ_D (pairRatio M S hScop (ω i))]
      dsimp only [pairRatio]
      rw [dif_pos hmem]
      have hval : χ ((ZMod.unitOfCoprime (ω i).2 (hScop _ hmem.2) *
          (ZMod.unitOfCoprime (ω i).1 (hScop _ hmem.1))⁻¹ : (ZMod M)ˣ) : ZMod M) =
          χ ((ω i).2 : ZMod M) * (χ ((ω i).1 : ZMod M))⁻¹ := by
        rw [Units.val_mul, map_mul, ZMod.coe_unitOfCoprime]
        congr 1
        have hmul : χ (((ZMod.unitOfCoprime (ω i).1 (hScop _ hmem.1))⁻¹ : (ZMod M)ˣ) : ZMod M) *
            χ ((ω i).1 : ZMod M) = 1 := by
          have : ((ω i).1 : ZMod M) = (ZMod.unitOfCoprime (ω i).1 (hScop _ hmem.1) : ZMod M) :=
            (ZMod.coe_unitOfCoprime _ _).symm
          rw [this, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        exact eq_inv_of_mul_eq_one_left hmul
      rw [hval]
    rw [Finset.sum_congr rfl hterm]
    dsimp only [Ω]
    rw [← Finset.prod_univ_sum (fun _ : Fin s => S ×ˢ S)
      (fun _ x => ‖(1 + χ (x.2 : ZMod M) * (χ (x.1 : ZMod M))⁻¹) / 2‖)]
    simp only [Finset.sum_product, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (Ω.card : ℝ)⁻¹ * (∑ ω ∈ Ω, ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M S hScop (ω i)))) / 2‖) ≤ _
  rw [hfact_sum, hΩ_card, ← inv_pow, ← mul_pow]
  have hexp1 : 1 - η / 4 ≤ Real.exp (-(η / 4)) := by
    have := Real.add_one_le_exp (-(η / 4)); linarith only [this]
  have hbase_nn : 0 ≤ ((S.card : ℝ) ^ 2)⁻¹ *
      (∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  calc (((S.card : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ S, ∑ p' ∈ S, ‖(1 + χ (p' : ZMod M) * (χ (p : ZMod M))⁻¹) / 2‖) ^ s
      ≤ (Real.exp (-(η / 4))) ^ s := pow_le_pow_left₀ hbase_nn (hpair.trans hexp1) s
    _ = Real.exp (-(s : ℝ) * η / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Lemma 5.3 (`lem_sample_pair_coverage`)**:
For any `ε > 0`, `C_M > 0`, `γ > 0`, sufficiently large `x`, modulus `M` with
`log M ≤ C_M x^γ`, pruned pool `pp` with ratio group `D ≤ (ZMod M)ˣ`, `p₀ ∈ S`, and
`x^(2γ) ≤ s ≤ 2 x^(2γ)`, among all `s`-tuples `ω ∈ (S × S)^s` of ordered pairs from `S`,
the fraction of tuples that FAIL to cover the coset `p₀^s D` (by choosing one prime from
each pair `ω i`) is at most `ε`! -/
theorem lem_sample_pair_coverage
    {γ C_M ε : ℝ} (hγ0 : 0 < γ) (hCM : 0 < C_M) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ L M t : ℕ, 0 < M → Real.log (M : ℝ) ≤ C_M * x ^ γ →
          ∀ (hLM : L ∣ M) (htL : Nat.Coprime t L) (H₀ : ℝ) (P_rem : Finset ℕ)
            (pp : PrunedPool x γ H₀ L M t hLM htL P_rem),
            ∀ p₀ ∈ pp.S, ∀ s : ℕ, x ^ (2 * γ) ≤ (s : ℝ) → (s : ℝ) ≤ 2 * x ^ (2 * γ) →
              let Ω := Fintype.piFinset (fun _ : Fin s => pp.S ×ˢ pp.S)
              let D := ratioSubgroup M pp.S pp.hS_cop
              (((Ω.filter (fun ω =>
                ¬ ∀ d ∈ D, ∃ choice : Fin s → Bool,
                    (∏ i : Fin s, ((if choice i then (ω i).2 else (ω i).1 : ℕ) : ZMod M)) =
                    ((p₀ : ZMod M) ^ s) * (d : ZMod M))).card : ℝ) ≤ ε * (Ω.card : ℝ)) := by
  set α_exp : ℝ := 17 * γ / 20
  have hα_pos : 0 < α_exp := by dsimp only [α_exp]; linarith only [hγ0]
  let K_cov : ℝ := 4 * (C_M + Real.log (1 / ε + 1) + 1)
  let x₀ : ℝ := max 100 (K_cov ^ (1 / α_exp))
  refine ⟨x₀, le_max_left _ _, fun x hx L M t hM hM_log hLM htL H₀ P_rem pp p₀ hp₀ s hs_lo _hs_hi => ?_⟩
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith only [hx100]
  dsimp only
  set Ω := Fintype.piFinset (fun _ : Fin s => pp.S ×ˢ pp.S)
  set D := ratioSubgroup M pp.S pp.hS_cop
  set B_bad := Ω.filter (fun ω =>
    ¬ ∀ d ∈ D, ∃ choice : Fin s → Bool,
      (∏ i : Fin s, ((if choice i then (ω i).2 else (ω i).1 : ℕ) : ZMod M)) =
      ((p₀ : ZMod M) ^ s) * (d : ZMod M))
  have hB_mem : ∀ ω ∈ B_bad, ω ∈ Ω ∧
      ¬ ∀ d ∈ D, ∃ choice : Fin s → Bool,
        (∏ i : Fin s, ((if choice i then (ω i).2 else (ω i).1 : ℕ) : ZMod M)) =
        ((p₀ : ZMod M) ^ s) * (d : ZMod M) := fun ω hω => Finset.mem_filter.mp hω
  have hB_sub : B_bad ⊆ Ω := Finset.filter_subset _ _
  haveI : NeZero M := ⟨hM.ne'⟩
  let D_nonid : Finset (AddChar (Additive D) ℂ) := Finset.univ.erase 1
  let Φ : (Fin s → ℕ × ℕ) → ℝ := fun ω =>
    ∑ ψ ∈ D_nonid, ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M pp.S pp.hS_cop (ω i)))) / 2‖
  have hΦ_nn : ∀ ω, 0 ≤ Φ ω := fun ω => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbad_ge1 : ∀ ω ∈ B_bad, 1 ≤ Φ ω := by
    intro ω hω
    obtain ⟨hωΩ, hnot⟩ := hB_mem ω hω
    by_contra hlt; push Not at hlt
    have hω_mem : ∀ i : Fin s, (ω i).1 ∈ pp.S ∧ (ω i).2 ∈ pp.S := fun i =>
      Finset.mem_product.mp (Fintype.mem_piFinset.mp hωΩ i)
    have hsum_eq :
        (∑ ψ ∈ D_nonid, ‖∏ i : Fin s, (1 + ψ (ofMul (⟨ZMod.unitOfCoprime (ω i).2 (pp.hS_cop _ (hω_mem i).2) *
            (ZMod.unitOfCoprime (ω i).1 (pp.hS_cop _ (hω_mem i).1))⁻¹,
          Subgroup.subset_closure ⟨(ω i).2, (hω_mem i).2, (ω i).1, (hω_mem i).1, rfl⟩⟩ : D))) / 2‖) = Φ ω := by
      refine Finset.sum_congr rfl fun ψ _ => congrArg norm (Finset.prod_congr rfl fun i _ => ?_)
      simp only [pairRatio, dif_pos (hω_mem i)]
    exact hnot (pair_tuple_covers_of_fourier_lt_one pp.S pp.hS_cop p₀ hp₀ ω hω_mem (hsum_eq.symm ▸ hlt))
  have hΩ_card : (Ω.card : ℝ) = ((pp.S.card : ℝ) ^ 2) ^ s := by
    dsimp only [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_product, Nat.cast_pow, Nat.cast_mul, sq]
  have hS_pos : (0 : ℝ) < (pp.S.card : ℝ) := Nat.cast_pos.mpr pp.hS_ne.card_pos
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩ_card]; positivity
  set τ : ℝ := γ / 20
  have hψ_exp : ∀ ψ ∈ D_nonid,
      (Ω.card : ℝ)⁻¹ * (∑ ω ∈ Ω, ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M pp.S pp.hS_cop (ω i)))) / 2‖) ≤
      Real.exp (-(s : ℝ) * x ^ (-(3 * τ)) / 4) := fun ψ hψ =>
    pair_char_expectation_bound pp.S pp.hS_ne pp.hS_cop
      (Real.rpow_nonneg hxpos.le (-(3 * τ))) pp.hgap ψ (Finset.mem_erase.mp hψ).1
  have hD_card_le : (D_nonid.card : ℝ) ≤ (M : ℝ) := by
    have h1 : D_nonid.card ≤ Fintype.card (AddChar (Additive D) ℂ) := Finset.card_le_univ _
    have h2 : Fintype.card (AddChar (Additive D) ℂ) = Fintype.card D := by
      rw [AddChar.card_eq, Fintype.card_additive]
    have h3 : Fintype.card D ≤ Fintype.card (ZMod M)ˣ := Fintype.card_subtype_le _
    have h4 : Fintype.card (ZMod M)ˣ = M.totient := ZMod.card_units_eq_totient M
    have h5 : M.totient ≤ M := Nat.totient_le M
    exact_mod_cast h1.trans (h2.le.trans (h3.trans (h4.le.trans h5)))
  have hlog_ε_nn : 0 ≤ Real.log (1 / ε + 1) :=
    Real.log_nonneg (by have h := div_pos one_pos hε; linarith only [h])
  have hexp_le_ε : (M : ℝ) * Real.exp (-(s : ℝ) * x ^ (-(3 * τ)) / 4) ≤ ε := by
    have hK_le : K_cov ≤ x ^ α_exp := by
      have h1 : K_cov ^ (1 / α_exp) ≤ x := (le_max_right _ _).trans hx
      have hKp : 0 < K_cov := by dsimp only [K_cov]; linarith only [hCM, hlog_ε_nn]
      calc K_cov = (K_cov ^ (1 / α_exp)) ^ α_exp := by
            rw [← Real.rpow_mul hKp.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        _ ≤ x ^ α_exp := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
    have hs_prod : x ^ (γ + α_exp) ≤ (s : ℝ) * x ^ (-(3 * τ)) := by
      calc x ^ (γ + α_exp)
          = x ^ (2 * γ) * x ^ (-(3 * τ)) := by
            rw [← Real.rpow_add hxpos]; congr 1; dsimp only [α_exp, τ]; ring
        _ ≤ (s : ℝ) * x ^ (-(3 * τ)) := mul_le_mul_of_nonneg_right hs_lo (by positivity)
    have hM_eq : (M : ℝ) = Real.exp (Real.log (M : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr hM)).symm
    have hε_eq : ε = Real.exp (Real.log ε) := (Real.exp_log hε).symm
    rw [hM_eq, ← Real.exp_add, hε_eq]
    refine Real.exp_le_exp.mpr ?_
    have hlog_inv : -Real.log ε ≤ Real.log (1 / ε + 1) := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) (by linarith)
    have hxγ_ge1 : 1 ≤ x ^ γ := Real.one_le_rpow (by linarith only [hx100]) hγ0.le
    have h4K : C_M * x ^ γ + Real.log (1 / ε + 1) ≤ (1 / 4 : ℝ) * (K_cov * x ^ γ) := by
      dsimp only [K_cov]
      nlinarith only [hxγ_ge1, hCM, hlog_ε_nn]
    have hKx : K_cov * x ^ γ ≤ x ^ (γ + α_exp) := by
      calc K_cov * x ^ γ ≤ x ^ α_exp * x ^ γ := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = x ^ (γ + α_exp) := by rw [mul_comm, ← Real.rpow_add hxpos]
    linarith only [hM_log, hlog_inv, h4K, hKx, hs_prod]
  have hmarkov : (B_bad.card : ℝ) ≤ ∑ ω ∈ Ω, Φ ω := by
    calc (B_bad.card : ℝ)
        = ∑ _ω ∈ B_bad, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ ω ∈ B_bad, Φ ω := Finset.sum_le_sum hbad_ge1
      _ ≤ ∑ ω ∈ Ω, Φ ω := Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun ω _ _ => hΦ_nn ω
  have hsum_Φ : (Ω.card : ℝ)⁻¹ * (∑ ω ∈ Ω, Φ ω) ≤ ε := by
    calc (Ω.card : ℝ)⁻¹ * (∑ ω ∈ Ω, Φ ω)
        = ∑ ψ ∈ D_nonid, (Ω.card : ℝ)⁻¹ *
            (∑ ω ∈ Ω, ‖∏ i : Fin s, (1 + ψ (ofMul (pairRatio M pp.S pp.hS_cop (ω i)))) / 2‖) := by
          dsimp only [Φ]
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _ψ ∈ D_nonid, Real.exp (-(s : ℝ) * x ^ (-(3 * τ)) / 4) := Finset.sum_le_sum hψ_exp
      _ = (D_nonid.card : ℝ) * Real.exp (-(s : ℝ) * x ^ (-(3 * τ)) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * Real.exp (-(s : ℝ) * x ^ (-(3 * τ)) / 4) :=
          mul_le_mul_of_nonneg_right hD_card_le (by positivity)
      _ ≤ ε := hexp_le_ε
  have hmul := mul_le_mul_of_nonneg_right hsum_Φ hΩ_pos.le
  rw [inv_mul_eq_div, div_mul_cancel₀ _ hΩ_pos.ne'] at hmul
  exact hmarkov.trans hmul

/-- **Lemma 5.4 (`lem_delete_sublist`)**:
Given a finite list of labels `f : s → G` in a finite abelian group `G` and a subgroup
`H ≤ G`, fewer than `[G : H]` labels can be discarded so that the product of the remaining
labels belongs to `H`. (Direct wrapper around `AstraShunia.retain_identity_coset`.) -/
theorem lem_delete_sublist {ι G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (f : ι → G) (s : Finset ι) :
    ∃ t ⊆ s, (∏ i ∈ t, f i) ∈ H ∧ s.card < t.card + H.index := by
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨t, hts, hprod, hcard⟩ :=
    AstraShunia.retain_identity_coset (fun i => (QuotientGroup.mk (f i) : G ⧸ H)) s
  have hprod_eq : (QuotientGroup.mk (∏ i ∈ t, f i) : G ⧸ H) = 1 := by
    have hmap : (QuotientGroup.mk' H) (∏ i ∈ t, f i) = ∏ i ∈ t, (QuotientGroup.mk' H) (f i) :=
      map_prod (QuotientGroup.mk' H) f t
    simpa [QuotientGroup.mk'_apply] using hmap.trans hprod
  refine ⟨t, hts, (QuotientGroup.eq_one_iff _).mp hprod_eq, ?_⟩
  rw [Subgroup.index, ← Fintype.card_eq_nat_card]
  exact hcard

end

end Williams.ProductGroup
