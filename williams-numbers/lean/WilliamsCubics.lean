/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
-/
import WilliamsReciprocal

/-!
# Cubic Frobenius tests, Perrin Q-signatures, and strong tests (Sections 11.3–11.6)

This module formalizes the remaining algebraic primality-test results of Section 11 of
*Infinitely many Williams numbers*:

* **Arbitrary finite Miller–Rabin base sets** (Section 11.3, `miller_rabin_bases_of_class`,
  `refine_class_fixing_bases`): any reduced class can be refined so that every prime factor
  of `n ∈ W*` shares the same Jacobi symbol `(b/p)` for every base in a prescribed finite set
  `B` of nonzero integers, forcing `b^((n-1)/2) ≡ (b/p) (mod n)`.
* **Proposition 11.4** (`prop_cubics_necessity`, `exists_class_jacobi_eq_neg_one`,
  `typeQ_frobenius_of_fullWilliams`, `prop_cubics_sufficiency`, `prop_cubics_iff`): complete
  necessary and sufficient condition (no odd product of the discriminants `Δ_i` is a rational
  square) for the existence of a reduced class forcing simultaneous type-Q cubic Frobenius
  pseudoprimes `n ∈ W*` for monic cubics `F_1, ..., F_v ∈ ℤ[X]`.
* **Perrin Q-signature (11.7)** (`perrinPos`, `perrinNeg`, `perrin_q_signature`,
  `perrin_of_cor_fixedagrawal`): for every `n ∈ W*` whose prime factors all satisfy
  `p ≡ -1 (mod 23)` (in particular for `p ≡ 2483 (mod 5520)` from Corollary 10.2),
  there is a unit `u ∈ (ℤ/nℤ)ˣ` with `u^3 = u + 1` such that all six bilateral Perrin
  trace entries `(P_{-n-1}, P_{-n}, P_{-n+1}, P_{n-1}, P_n, P_{n+1})` equal
  `(u^{-2} + 2u, -1, u, u, 0, u^2 + 2u^{-1}) (mod n)`.
* **Corollary 11.5 algebraic core** (`v2_sq_sub_one_of_fullWilliams`,
  `cyclic_two_pow_root_iff_order_v2`, `strong_linear_of_common_v2`,
  `strong_lucas_of_common_v2`, `strong_frobenius_partition`): `2`-adic valuation sharing,
  cyclic `2^j`-th root order criterion, Miller--Rabin for linear polynomials, strong Lucas
  for quadratics, and Grantham's square-root partition step for monic degree `1–3`
  polynomials whose mod-`p` roots lie in `𝔽_{p^2}` with shared `2`-adic root-order data.
-/

namespace Williams.Cubics

open Williams.Algebra Williams.Progressions Williams.Reciprocal
open AstraShunia Polynomial Finset

/-! ### Shared Jacobi-symbol and CRT helpers -/

private lemma jacobiSym_prod_primeFactors {n : ℕ} (hsf : Squarefree n) (a : ℤ) :
    jacobiSym a n = ∏ p ∈ n.primeFactors, jacobiSym a p := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p ≠ 0) →
      jacobiSym a (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym a p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp ih =>
      intro hne
      have hp0 : p ≠ 0 := hne p (mem_insert_self p s)
      have hs0 : ∀ q ∈ s, q ≠ 0 := fun q hq => hne q (mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        jacobiSym.mul_right' a hp0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]
  rw [← hprod n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
    Nat.prod_primeFactors_of_squarefree hsf]

private lemma jacobiSym_eq_of_forall_primeFactors {n : ℕ} (hn : IsFullWilliams n)
    {a s : ℤ} (hs : s = 1 ∨ s = -1) (h : ∀ p ∈ n.primeFactors, jacobiSym a p = s) :
    jacobiSym a n = s := by
  rw [jacobiSym_prod_primeFactors hn.1.2.1 a]
  have hconst : (∏ p ∈ n.primeFactors, jacobiSym a p) = s ^ n.primeFactors.card := by
    rw [Finset.prod_congr rfl h, Finset.prod_const]
  rw [hconst]
  rcases hs with rfl | rfl
  · simp
  · exact hn.odd_card.neg_one_pow

private lemma euler_of_fullWilliams {p n : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    (hle : p ≤ n) (hfull : p ^ 2 - 1 ∣ n - p) {a s : ℤ} (hs : s = 1 ∨ s = -1)
    (ha : jacobiSym a p = s) :
    (a : ZMod p) ^ ((n - 1) / 2) = (s : ZMod p) := by
  have hpow := legendreSym.eq_pow p a
  rw [jacobiSym.legendreSym.to_jacobiSym, ha] at hpow
  obtain ⟨k, hk⟩ := hfull
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hsub : p ^ 2 - 1 = (p - 1) * (p + 1) := (Williams.Local.prod_neighbors hp1).symm
  rw [hsub] at hk
  have heq : (n - 1) / 2 = (p / 2) * ((p + 1) * k + 1) := by
    have hpm1 : p - 1 = 2 * (p / 2) := by omega
    have hpn : p = 2 * (p / 2) + 1 := by omega
    have hnn : n - 1 = 2 * ((p / 2) * ((p + 1) * k + 1)) := by
      have h1 : n - 1 = (n - p) + (p - 1) := by omega
      rw [h1, hk, hpm1]; ring
    omega
  rw [heq, pow_mul, ← hpow]
  rcases hs with rfl | rfl
  · simp
  · push_cast
    exact Odd.neg_one_pow (by
      have h2 : 2 ∣ p + 1 := by omega
      obtain ⟨m, hm⟩ := h2
      exact ⟨m * k, by rw [hm]; ring⟩)

/-! ### Section 11.3: Arbitrary finite sets of Miller–Rabin bases -/

/-- For any finite set `B` of nonzero bases and any `n ∈ W*` whose prime factors all
satisfy `p % 4 = 3` and share a common Jacobi symbol `s b ∈ {1, -1}` for each `b ∈ B`,
`n` has odd `(n - 1) / 2` and satisfies `b^((n - 1) / 2) ≡ s b (mod n)` for every `b ∈ B`. -/
theorem miller_rabin_bases_of_class {B : Finset ℤ} {n : ℕ} (hn : IsFullWilliams n)
    (hp3 : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (s : ℤ → ℤ) (hs : ∀ b ∈ B, s b = 1 ∨ s b = -1)
    (hJ : ∀ b ∈ B, ∀ p ∈ n.primeFactors, jacobiSym b p = s b) :
    Odd ((n - 1) / 2) ∧ ∀ b ∈ B, (n : ℤ) ∣ b ^ ((n - 1) / 2) - s b := by
  have hn4 : n % 4 = 3 := by
    have hmod := Nat.ModEq.prod (fun p hp => show p ≡ 3 [MOD 4] from hp3 p hp)
    rw [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at hmod
    have h3k := pow_odd_modEq_self hn.odd_card (by decide : 3 ^ 2 ≡ 1 [MOD 4])
    simpa [Nat.ModEq] using hmod.trans h3k
  refine ⟨Nat.odd_iff.mpr (by omega), fun b hb => ?_⟩
  refine AstraShunia.squarefree_dvd_int hn.1.2.1 (fun p hp => ?_)
  haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have hle := Nat.le_of_dvd hn.1.pos (Nat.dvd_of_mem_primeFactors hp)
  rw [euler_of_fullWilliams (hp3 p hp) hle (hn.2 p hp) (hs b hb) (hJ b hb p hp), sub_self]

/-- Any reduced progression `a₀ mod m₀` (with `4 ∣ m₀`) can be refined to a reduced
progression `a mod M` (`m₀ ∣ M`) that fixes `jacobiSym b p` for every `b` in a given
finite set `B` of nonzero integers and every prime `p ≡ a (mod M)`. -/
theorem refine_class_fixing_bases {m₀ a₀ : ℕ} (hm₀ : 0 < m₀) (hcop₀ : Nat.Coprime a₀ m₀)
    (B : Finset ℤ) (hB : ∀ b ∈ B, b ≠ 0) :
    ∃ (M a : ℕ) (s : ℤ → ℤ), 0 < M ∧ m₀ ∣ M ∧ Nat.Coprime a M ∧ a ≡ a₀ [MOD m₀] ∧
      (∀ b ∈ B, s b = 1 ∨ s b = -1) ∧
      (∀ b ∈ B, ∀ p : ℕ, p.Prime → Odd p → p ≡ a [MOD M] → jacobiSym b p = s b) := by
  classical
  set P : ℕ := ∏ b ∈ B, b.natAbs
  have hP_pos : 0 < P := prod_pos fun b hb => Int.natAbs_pos.mpr (hB b hb)
  set M := Nat.lcm m₀ (4 * P)
  have hM_pos : 0 < M := Nat.lcm_pos hm₀ (by omega)
  have hm₀_M : m₀ ∣ M := Nat.dvd_lcm_left _ _
  have h4P_M : 4 * P ∣ M := Nat.dvd_lcm_right _ _
  -- Lift a₀ mod m₀ to a unit a mod M via prime-by-prime CRT
  set S := M.primeFactors
  have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  let aLoc (ℓ : ℕ) : ℕ := if ℓ ∣ m₀ then a₀ else 1
  obtain ⟨a, _, ha_crt⟩ := crt_exists_unique hS_pr (fun ℓ => M.factorization ℓ) aLoc
  have hM_prod : (∏ ℓ ∈ S, ℓ ^ (M.factorization ℓ)) = M := by
    have h := Nat.prod_factorization_pow_eq_self hM_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization, S] using h
  have ha_mod_m₀ : a ≡ a₀ [MOD m₀] := by
    have hm₀_prod : (∏ ℓ ∈ m₀.primeFactors, ℓ ^ (m₀.factorization ℓ)) = m₀ := by
      have h := Nat.prod_factorization_pow_eq_self hm₀.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h
    rw [← hm₀_prod, modEq_prod_prime_pow_iff (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    intro ℓ hℓ
    have hℓ_m₀ : ℓ ∣ m₀ := Nat.dvd_of_mem_primeFactors hℓ
    have hℓ_S : ℓ ∈ S := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hℓ, hℓ_m₀.trans hm₀_M, hM_pos.ne'⟩
    have hle : m₀.factorization ℓ ≤ M.factorization ℓ :=
      (Nat.factorization_le_iff_dvd hm₀.ne' hM_pos.ne').mpr hm₀_M ℓ
    have h1 := (ha_crt ℓ hℓ_S).of_dvd (pow_dvd_pow ℓ hle)
    simpa [aLoc, hℓ_m₀] using h1
  have ha_cop : Nat.Coprime a M := by
    rw [← hM_prod]
    apply Nat.coprime_prod_right_iff.mpr
    intro ℓ hℓ
    have hpr := hS_pr ℓ hℓ
    have hne : M.factorization ℓ ≠ 0 :=
      (hpr.factorization_pos_of_dvd hM_pos.ne' (Nat.dvd_of_mem_primeFactors hℓ)).ne'
    have h1 := (ha_crt ℓ hℓ).of_dvd (dvd_pow_self ℓ hne)
    apply Nat.Coprime.pow_right
    refine (coprime_of_modEq hpr h1).mpr ?_
    dsimp [aLoc]
    split_ifs with hd
    · exact hcop₀.coprime_dvd_right hd
    · exact Nat.coprime_one_left ℓ
  -- Wait: need Odd a for jacobiSym.mod_right; since 4 ∣ M and Coprime a M, a is odd!
  have ha_odd : Odd a := Nat.coprime_two_right.mp (ha_cop.coprime_dvd_right ((by decide : 2 ∣ 4).trans
    ((dvd_mul_right 4 P).trans h4P_M)))
  refine ⟨M, a, fun b => jacobiSym b a, hM_pos, hm₀_M, ha_cop, ha_mod_m₀, ?_, ?_⟩
  · intro b hb
    have hcop_ba : Nat.Coprime b.natAbs a :=
      (ha_cop.coprime_dvd_right (((dvd_prod_of_mem Int.natAbs hb).trans (dvd_mul_left P 4)).trans h4P_M)).symm
    haveI : NeZero a := ⟨ha_odd.pos.ne'⟩
    have hne0 : jacobiSym b a ≠ 0 := by
      intro h0
      have hg := jacobiSym.eq_zero_iff_not_coprime.mp h0
      exact hg (by simpa [Int.gcd] using hcop_ba.gcd_eq_one)
    rcases jacobiSym.trichotomy b a with h | h | h
    · exact absurd h hne0
    · exact Or.inl h
    · exact Or.inr h
  · intro b hb p _ hp_odd hpa
    have h4b_M : 4 * b.natAbs ∣ M :=
      (Nat.mul_dvd_mul_left 4 (dvd_prod_of_mem Int.natAbs hb)).trans h4P_M
    have hmod : p % (4 * b.natAbs) = a % (4 * b.natAbs) := hpa.of_dvd h4b_M
    dsimp only
    rw [jacobiSym.mod_right b hp_odd, jacobiSym.mod_right b ha_odd, hmod]

/-! ### Proposition 11.4: Quadratic-character realization and simultaneous type-Q cubics -/

/-- The monic cubic `X^3 + a X^2 + b X + c`. -/
noncomputable def cubicPoly {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The discriminant `a^2 b^2 - 4 b^3 - 4 a^3 c - 27 c^2 + 18 a b c` of `X^3 + a X^2 + b X + c`. -/
def cubicDisc {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c

/-- Grantham's type-Q cubic Frobenius pseudoprime condition for a monic cubic
`F(X) = X^3 + a X^2 + b X + c`: negative discriminant Jacobi symbol `(Δ/n) = -1`
and a global monic factorization `F = L * Q` in `(ZMod n)[X]` with `deg L = 1`, `deg Q = 2`,
`L ∣ X^n - X`, `Q ∣ X^(n^2) - X`, and `IsCoprime Q (X^n - X)`. -/
def PassesTypeQFrobenius (a b c : ℤ) (n : ℕ) : Prop :=
  jacobiSym (cubicDisc a b c) n = -1 ∧
    ∃ (u s t : ZMod n),
      let L : (ZMod n)[X] := X - C u
      let Q : (ZMod n)[X] := X ^ 2 + C s * X + C t
      cubicPoly (a : ZMod n) (b : ZMod n) (c : ZMod n) = L * Q ∧
      L ∣ X ^ n - X ∧
      Q ∣ X ^ (n ^ 2) - X ∧
      IsCoprime Q (X ^ n - X)

/-- **Proposition 11.4 (necessity)**: if an odd integer `n` satisfies `(Δ_i / n) = -1` for
all `i : Fin v`, then no product of an odd number of the `Δ_i` is a square in `ℚ`. -/
theorem prop_cubics_necessity {v : ℕ} {Δ : Fin v → ℤ} {n : ℕ} (hJ : ∀ i, jacobiSym (Δ i) n = -1) :
    ∀ I : Finset (Fin v), Odd I.card → ¬ IsSquare (∏ i ∈ I, (Δ i : ℚ)) := by
  intro I hI ⟨q, hq⟩
  have hprod_eq : ((∏ i ∈ I, Δ i : ℤ) : ℚ) = q * q := by push_cast; exact hq
  -- q^2 ∈ ℤ implies q.den = 1
  have hden1 : q.den = 1 := by
    have hmul : (∏ i ∈ I, Δ i) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
      have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hq_eq] at hprod_eq
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have h1 : ((∏ i ∈ I, Δ i : ℤ) : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hden0)] at hprod_eq
        exact hprod_eq
      exact_mod_cast h1
    have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
      have h1 : ((q.den ^ 2 : ℕ) : ℤ) ∣ q.num ^ 2 := ⟨∏ i ∈ I, Δ i, by push_cast; linarith⟩
      rw [← Int.dvd_natAbs, Int.natAbs_pow, Int.natCast_dvd_natCast] at h1
      exact h1
    have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
    have h1 : q.den ^ 2 ∣ 1 := by
      have := Nat.dvd_gcd dvd_rfl hdvd
      rwa [hcop.gcd_eq_one] at this
    have hle := Nat.le_of_dvd (by decide) h1
    have hpos := q.den_pos
    rcases h : q.den with _ | _ | k
    · omega
    · rfl
    · rw [h] at hle; nlinarith
  have hint : ∏ i ∈ I, Δ i = q.num ^ 2 := by
    have hq_eq : q = (q.num : ℚ) :=
      calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = (q.num : ℚ) := by rw [hden1]; simp
    rw [hq_eq, ← sq] at hprod_eq
    exact_mod_cast hprod_eq
  have hJ_lhs : jacobiSym (∏ i ∈ I, Δ i) n = -1 := by
    have hmul : ∀ s : Finset (Fin v), jacobiSym (∏ i ∈ s, Δ i) n = ∏ i ∈ s, jacobiSym (Δ i) n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, jacobiSym.mul_left, ih]
    rw [hmul, Finset.prod_congr rfl (fun i _ => hJ i), Finset.prod_const, hI.neg_one_pow]
  rw [hint, jacobiSym.pow_left] at hJ_lhs
  have hsq_nonneg : 0 ≤ (jacobiSym q.num n) ^ 2 := sq_nonneg _
  omega

/-- Existence of a quadratic nonresidue modulo any odd prime `q`. -/
private lemma exists_quadratic_nonresidue {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ jacobiSym (a : ℤ) q = -1 := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; obtain ⟨k, rfl⟩ := hq_odd; omega
  -- Squaring on (ZMod q)ˣ is not surjective since (-1)^2 = 1^2 and -1 ≠ 1
  have hneg1_ne : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod q) = (1 : ZMod q) := congrArg Units.val h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -hv
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_inj : ¬ Function.Injective (fun u : (ZMod q)ˣ => u ^ 2) := fun hinj =>
    hneg1_ne (hinj (by simp))
  have hnot_surj : ¬ Function.Surjective (fun u : (ZMod q)ˣ => u ^ 2) :=
    fun hsurj => hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  have hval_pos : 0 < (u : ZMod q).val := Nat.pos_of_ne_zero (fun h0 =>
    u.ne_zero ((ZMod.val_eq_zero _).mp h0))
  refine ⟨(u : ZMod q).val, hval_pos, ZMod.val_lt _, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx
  apply hu (Units.mk0 x hx0)
  ext
  simpa [sq, ZMod.natCast_zmod_val] using hx.symm

/-- Linear-algebra helper over `ZMod 2`: if `x ∉ U` for a submodule `U` of a `ZMod 2`-space `E`,
there is a linear functional `ψ : E →ₗ[ZMod 2] ZMod 2` vanishing on `U` with `ψ x = 1`. -/
private lemma exists_dual_eq_one_of_notMem {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (U : Submodule (ZMod 2) E) {x : E} (hx : x ∉ U) :
    ∃ ψ : E →ₗ[ZMod 2] ZMod 2, (∀ u ∈ U, ψ u = 0) ∧ ψ x = 1 := by
  classical
  let K := E ⧸ U
  let π : E →ₗ[ZMod 2] K := Submodule.mkQ U
  have hπx : π x ≠ 0 := fun h0 => hx ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let L : Submodule (ZMod 2) K := Submodule.span (ZMod 2) {π x}
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let proj : K →ₗ[ZMod 2] L := Submodule.projectionOnto L C hC
  let f : ZMod 2 →ₗ[ZMod 2] L :=
    (LinearMap.toSpanSingleton (ZMod 2) K (π x)).codRestrict L
      (fun c => Submodule.smul_mem L c (Submodule.subset_span (Set.mem_singleton _)))
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    have h1 : c₁ • π x = c₂ • π x := congrArg Subtype.val h
    have h2 : (c₁ - c₂) • π x = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hπx)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, Subtype.ext hc⟩
  let e : ZMod 2 ≃ₗ[ZMod 2] L := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let ψ : E →ₗ[ZMod 2] ZMod 2 := (e.symm.toLinearMap.comp proj).comp π
  refine ⟨ψ, ?_, ?_⟩
  · intro u hu
    have h0 : π u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
    simp [ψ, h0]
  · have hpx_mem : π x ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have hproj : proj (π x) = ⟨π x, hpx_mem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨π x, hpx_mem⟩
    have hf1 : e 1 = ⟨π x, hpx_mem⟩ := Subtype.ext (by simp [e, f])
    simp only [ψ, LinearMap.comp_apply, hproj, ← hf1, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

/-- Helper: if a positive integer has even `p`-adic valuation at every prime `p`, it is a square. -/
private lemma isSquare_of_even_factorization {m : ℕ} (hm : m ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → Even (m.factorization p)) : IsSquare m := by
  let r := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  refine ⟨r, ?_⟩
  have h1 : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hm
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  conv_lhs => rw [h1]
  dsimp only [r]
  rw [← sq, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul]
  obtain ⟨k, hk⟩ := heven p (Nat.prime_of_mem_primeFactors hp)
  congr 1; omega

/-- Helper: `jacobiSym z p` computed from the sign and prime factorization of nonzero `z : ℤ`. -/
private lemma jacobiSym_eq_sign_mul_factorization {z : ℤ} (hz : z ≠ 0) {p : ℕ} :
    jacobiSym z p =
      (if z < 0 then jacobiSym (-1) p else 1) *
      ∏ ℓ ∈ z.natAbs.primeFactors, (jacobiSym (ℓ : ℤ) p) ^ (z.natAbs.factorization ℓ) := by
  have hz_abs : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hfac : z.natAbs = ∏ ℓ ∈ z.natAbs.primeFactors, ℓ ^ (z.natAbs.factorization ℓ) := by
    have h := Nat.prod_factorization_pow_eq_self hz_abs
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  have hprod_j : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ,
      jacobiSym ((∏ ℓ ∈ s, ℓ ^ f ℓ : ℕ) : ℤ) p = ∏ ℓ ∈ s, (jacobiSym (ℓ : ℤ) p) ^ f ℓ := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, jacobiSym.mul_left,
        Nat.cast_pow, jacobiSym.pow_left, ih]
  by_cases hneg : z < 0
  · have hz_eq : z = (-1) * (z.natAbs : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hneg.le; linarith
    rw [if_pos hneg]
    conv_lhs => rw [hz_eq, jacobiSym.mul_left, hfac]
    rw [hprod_j]
  · have hz_eq : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg (not_lt.mp hneg)).symm
    rw [if_neg hneg, one_mul]
    conv_lhs => rw [hz_eq, hfac]
    rw [hprod_j]

/-- Every element of `ZMod 2` is `0` or `1`. -/
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Proposition 11.4 (quadratic-character realization)**: if `Δ_1, ..., Δ_v ∈ ℤ \ {0}`
satisfy that no odd-length product is a square in `ℚ`, then there exist a modulus `M > 0`
(divisible by `8` and by every odd prime dividing any `Δ_i`) and a reduced residue `a mod M`
such that every prime `p ≡ a (mod M)` satisfies `(Δ_i / p) = -1` for all `i`. -/
theorem exists_class_jacobi_eq_neg_one {v : ℕ} (Δ : Fin v → ℤ) (hΔ : ∀ i, Δ i ≠ 0)
    (hno_sq : ∀ I : Finset (Fin v), Odd I.card → ¬ IsSquare (∏ i ∈ I, (Δ i : ℚ))) :
    ∃ (M a : ℕ), 0 < M ∧ 8 ∣ M ∧ Nat.Coprime a M ∧
      ∀ p : ℕ, p.Prime → p ≡ a [MOD M] → ∀ i : Fin v, jacobiSym (Δ i) p = -1 := by
  classical
  -- S = odd primes dividing ∏ i, |Δ i|
  set Pabs := ∏ i : Fin v, (Δ i).natAbs
  have hPabs_pos : 0 < Pabs := prod_pos fun i _ => Int.natAbs_pos.mpr (hΔ i)
  set S : Finset ℕ := Pabs.primeFactors.erase 2
  have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
  have hS_ne2 : ∀ q ∈ S, q ≠ 2 := fun q hq => (mem_erase.mp hq).1
  have hS_odd : ∀ q ∈ S, Odd q := fun q hq => (hS_pr q hq).odd_of_ne_two (hS_ne2 q hq)
  -- Prime factors of any |Δ i| lie in {2} ∪ S
  have hpf_sub : ∀ i : Fin v, (Δ i).natAbs.primeFactors ⊆ insert 2 S := by
    intro i ℓ hℓ
    by_cases h2 : ℓ = 2
    · subst h2; exact mem_insert_self 2 S
    · refine mem_insert_of_mem (mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ?_⟩)
      refine ⟨Nat.prime_of_mem_primeFactors hℓ, ?_, hPabs_pos.ne'⟩
      exact (Nat.dvd_of_mem_primeFactors hℓ).trans (dvd_prod_of_mem (fun j => (Δ j).natAbs) (mem_univ i))
  -- Vector space V = (Option (Option S)) → ZMod 2
  let Idx := Option (Option S)
  let w : Fin v → (Idx → ZMod 2) := fun i k =>
    match k with
    | none => if Δ i < 0 then 1 else 0
    | some none => ((Δ i).natAbs.factorization 2 : ZMod 2)
    | some (some q) => ((Δ i).natAbs.factorization q.1 : ZMod 2)
  let T : (Fin v → ZMod 2) →ₗ[ZMod 2] ((Idx → ZMod 2) × ZMod 2) :=
    { toFun := fun c => (∑ i : Fin v, c i • w i, ∑ i : Fin v, c i)
      map_add' := fun c₁ c₂ => by
        ext k
        · simp [add_smul, Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext k
        · simp [smul_smul, Finset.smul_sum]
        · simp [Finset.mul_sum] }
  have hnotMem : ((0 : Idx → ZMod 2), (1 : ZMod 2)) ∉ LinearMap.range T := by
    rintro ⟨c, hc⟩
    have hcV : ∑ i : Fin v, c i • w i = 0 := congrArg Prod.fst hc
    have hc1 : ∑ i : Fin v, c i = 1 := congrArg Prod.snd hc
    let I : Finset (Fin v) := Finset.univ.filter (fun i => c i = 1)
    have hci : ∀ i : Fin v, c i = if i ∈ I then 1 else 0 := by
      intro i
      have h01 : c i = 0 ∨ c i = 1 := zmod2_eq_zero_or_one (c i)
      by_cases hi : i ∈ I
      · rw [if_pos hi]; exact (mem_filter.mp hi).2
      · rw [if_neg hi]
        have hne : c i ≠ 1 := fun h1 => hi (mem_filter.mpr ⟨mem_univ i, h1⟩)
        exact h01.resolve_right hne
    have hI_odd : Odd I.card := by
      have hsum : ∑ i : Fin v, c i = (I.card : ZMod 2) := by
        calc ∑ i : Fin v, c i = ∑ i : Fin v, (if i ∈ I then (1 : ZMod 2) else 0) :=
              Finset.sum_congr rfl fun i _ => hci i
          _ = ∑ _i ∈ I, (1 : ZMod 2) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = (I.card : ZMod 2) := by simp
      rw [hsum] at hc1
      have h2 : I.card % 2 = 1 := by
        have hmod := (ZMod.natCast_eq_natCast_iff I.card 1 2).mp (by rw [Nat.cast_one]; exact hc1)
        exact hmod
      exact Nat.odd_iff.mpr h2
    have hsum_w : ∀ k : Idx, ∑ i ∈ I, w i k = 0 := by
      intro k
      have hk : ∑ i : Fin v, c i * w i k = 0 := by
        have h0 : (∑ i : Fin v, c i • w i) k = 0 := congrFun hcV k
        rw [Finset.sum_apply] at h0
        simpa only [Pi.smul_apply, smul_eq_mul] using h0
      calc ∑ i ∈ I, w i k
          = ∑ i : Fin v, (if i ∈ I then w i k else 0) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin v, c i * w i k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hci i]; split_ifs <;> simp
        _ = 0 := hk
    -- Show 0 < ∏ i ∈ I, Δ i
    have hneg_even : Even (I.filter (fun i => Δ i < 0)).card := by
      have h0 := hsum_w none
      have hcard : ∑ i ∈ I, w i none = ((I.filter (fun i => Δ i < 0)).card : ZMod 2) := by
        calc ∑ i ∈ I, w i none = ∑ i ∈ I, (if Δ i < 0 then (1 : ZMod 2) else 0) := rfl
          _ = ∑ _i ∈ I.filter (fun i => Δ i < 0), (1 : ZMod 2) := by rw [← Finset.sum_filter]
          _ = _ := by simp
      rw [hcard] at h0
      exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h0)
    have hprod_pos : 0 < ∏ i ∈ I, Δ i := by
      have hpos : ∀ s : Finset (Fin v), (∀ i ∈ s, Δ i ≠ 0) →
          (0 < ∏ i ∈ s, Δ i ↔ Even (s.filter (fun i => Δ i < 0)).card) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hne
          rw [Finset.prod_insert ha, Finset.filter_insert]
          have ha0 : Δ a ≠ 0 := hne a (mem_insert_self a s)
          have hs0 : ∀ i ∈ s, Δ i ≠ 0 := fun i hi => hne i (mem_insert_of_mem hi)
          have hps : ∏ i ∈ s, Δ i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
          split_ifs with hlt
          · rw [Finset.card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1),
              Nat.even_add_one, ← ih hs0]
            constructor
            · intro hmul hgt; nlinarith
            · intro hng; have : ∏ i ∈ s, Δ i < 0 := lt_of_le_of_ne (not_lt.mp hng) hps; nlinarith
          · rw [← ih hs0]
            have hgt : 0 < Δ a := lt_of_le_of_ne (not_lt.mp hlt) ha0.symm
            constructor
            · intro hmul; nlinarith
            · intro hspos; exact mul_pos hgt hspos
      exact (hpos I (fun i _ => hΔ i)).mpr hneg_even
    -- Show (∏ i ∈ I, |Δ i|) has even factorization at every prime ℓ
    have hprod_abs_ne : (∏ i ∈ I, (Δ i).natAbs) ≠ 0 :=
      (prod_pos fun i _ => Int.natAbs_pos.mpr (hΔ i)).ne'
    have hprod_fac : ∀ ℓ : ℕ, (∏ i ∈ I, (Δ i).natAbs).factorization ℓ =
        ∑ i ∈ I, (Δ i).natAbs.factorization ℓ := by
      intro ℓ
      rw [Nat.factorization_prod (fun i _ => Int.natAbs_ne_zero.mpr (hΔ i)), Finsupp.finsetSum_apply]
    have heven_fac : ∀ ℓ : ℕ, ℓ.Prime → Even ((∏ i ∈ I, (Δ i).natAbs).factorization ℓ) := by
      intro ℓ hℓ
      rw [hprod_fac ℓ]
      by_cases h2 : ℓ = 2
      · subst h2
        have h0 := hsum_w (some none)
        have hcast : ((∑ i ∈ I, (Δ i).natAbs.factorization 2 : ℕ) : ZMod 2) = 0 := by
          simpa [w, Nat.cast_sum] using h0
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hcast)
      · by_cases hℓS : ℓ ∈ S
        · have h0 := hsum_w (some (some ⟨ℓ, hℓS⟩))
          have hcast : ((∑ i ∈ I, (Δ i).natAbs.factorization ℓ : ℕ) : ZMod 2) = 0 := by
            simpa [w, Nat.cast_sum] using h0
          exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hcast)
        · have hzero : ∀ i ∈ I, (Δ i).natAbs.factorization ℓ = 0 := by
            intro i _
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hd
            have hmem := hpf_sub i (Nat.mem_primeFactors.mpr ⟨hℓ, hd, Int.natAbs_ne_zero.mpr (hΔ i)⟩)
            rcases mem_insert.mp hmem with rfl | hS'
            · exact h2 rfl
            · exact hℓS hS'
          rw [Finset.sum_eq_zero hzero]
          exact Even.zero
    obtain ⟨r, hr⟩ := isSquare_of_even_factorization hprod_abs_ne heven_fac
    apply hno_sq I hI_odd
    refine ⟨(r : ℚ), ?_⟩
    have hZ : (∏ i ∈ I, Δ i) = (r : ℤ) * (r : ℤ) := by
      have habs : (∏ i ∈ I, Δ i).natAbs = ∏ i ∈ I, (Δ i).natAbs := by
        clear hr hprod_pos hprod_fac heven_fac
        induction I using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
      have h1 : (∏ i ∈ I, Δ i) = ((∏ i ∈ I, Δ i).natAbs : ℤ) :=
        (Int.natAbs_of_nonneg hprod_pos.le).symm
      rw [h1, habs, hr]; push_cast; rfl
    have hQ : ((∏ i ∈ I, Δ i : ℤ) : ℚ) = (r : ℚ) * (r : ℚ) := by exact_mod_cast hZ
    simpa [Int.cast_prod] using hQ
  -- Extract linear functional ψ vanishing on range T with ψ (0, 1) = 1
  obtain ⟨ψ, hψU, hψ1⟩ := exists_dual_eq_one_of_notMem (LinearMap.range T) hnotMem
  let ε : Idx → ZMod 2 := fun k => ψ (Pi.single k 1, 0)
  have hdot : ∀ i : Fin v, ∑ k : Idx, w i k * ε k = 1 := by
    intro i
    have hTi : ψ (w i, 1) = 0 := by
      have hmem : (w i, (1 : ZMod 2)) ∈ LinearMap.range T :=
        ⟨Pi.single i 1, by
          ext k
          · simp [T, Pi.single_apply]
          · simp [T, Pi.single_apply]⟩
      exact hψU _ hmem
    have hdecomp : (w i, (1 : ZMod 2)) = (w i, 0) + (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, hψ1] at hTi
    have hw_exp : w i = ∑ k : Idx, w i k • Pi.single k (1 : ZMod 2) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simpa using (Finset.sum_ite_eq Finset.univ j (w i)).symm
    have hψw : ψ (w i, 0) = ∑ k : Idx, w i k * ε k := by
      conv_lhs => rw [hw_exp]
      have hpair : (∑ k : Idx, w i k • Pi.single k (1 : ZMod 2), (0 : ZMod 2)) =
          ∑ k : Idx, w i k • (Pi.single k (1 : ZMod 2), (0 : ZMod 2)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [hpair, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hψw] at hTi
    have hadd : (∑ k : Idx, w i k * ε k) + 1 = 0 := hTi
    have hneg1 : (-1 : ZMod 2) = 1 := by decide
    calc ∑ k : Idx, w i k * ε k = -1 := eq_neg_of_add_eq_zero_left hadd
      _ = 1 := hneg1
  -- Realize ε via CRT modulo M = 8 * ∏ q ∈ S, q
  let a8 : ℕ :=
    if ε none = 0 then (if ε (some none) = 0 then 1 else 5)
    else (if ε (some none) = 0 then 7 else 3)
  have ha8_odd : Odd a8 := by
    dsimp [a8]; split_ifs <;> decide
  have ha8_neg : jacobiSym (-1) a8 = if ε none = 0 then 1 else -1 := by
    dsimp [a8]; split_ifs <;> norm_num
  have ha8_two : jacobiSym 2 a8 = if ε (some none) = 0 then 1 else -1 := by
    dsimp [a8]; split_ifs <;> norm_num
  -- Choose residue mod each odd prime q ∈ S
  let aLoc (q : ℕ) : ℕ :=
    if q = 2 then a8
    else if hq : q ∈ S then
      let flip : ZMod 2 := if a8 % 4 = 3 ∧ q % 4 = 3 then 1 else 0
      if ε (some (some ⟨q, hq⟩)) + flip = 0 then 1
      else (exists_quadratic_nonresidue (hS_pr q hq) (hS_odd q hq)).choose
    else 1
  set S' := insert 2 S
  have hS'_pr : ∀ q ∈ S', q.Prime := fun q hq => by
    rcases mem_insert.mp hq with rfl | hqS
    · exact Nat.prime_two
    · exact hS_pr q hqS
  let eM (q : ℕ) : ℕ := if q = 2 then 3 else 1
  obtain ⟨a, _, ha_crt⟩ := crt_exists_unique hS'_pr eM aLoc
  set M := ∏ q ∈ S', q ^ eM q
  have hM_pos : 0 < M := prod_pos fun q hq => pow_pos (hS'_pr q hq).pos _
  have h8_M : 8 ∣ M := by
    have h : 2 ^ eM 2 ∣ M := dvd_prod_of_mem (fun q => q ^ eM q) (mem_insert_self 2 S)
    rwa [show 2 ^ eM 2 = 8 by decide] at h
  have hq_M : ∀ q ∈ S, q ∣ M := fun q hq => by
    have h : q ^ eM q ∣ M := dvd_prod_of_mem (fun r => r ^ eM r) (mem_insert_of_mem hq)
    have he1 : eM q = 1 := if_neg (hS_ne2 q hq)
    rwa [he1, pow_one] at h
  have ha_cop : Nat.Coprime a M := by
    dsimp [M]
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hpr := hS'_pr q hq
    have he_ne : eM q ≠ 0 := by dsimp only [eM]; split_ifs <;> omega
    apply Nat.Coprime.pow_right
    refine (coprime_of_modEq hpr ((ha_crt q hq).of_dvd (dvd_pow_self q he_ne))).mpr ?_
    dsimp only [aLoc]
    by_cases h2 : q = 2
    · subst h2; rw [if_pos rfl]; exact Nat.coprime_two_right.mpr ha8_odd
    · rw [if_neg h2]
      by_cases hqS : q ∈ S
      · rw [dif_pos hqS]
        by_cases h0 : ε (some (some ⟨q, hqS⟩)) + (if a8 % 4 = 3 ∧ q % 4 = 3 then 1 else 0) = 0
        · rw [if_pos h0]; exact Nat.coprime_one_left q
        · rw [if_neg h0]
          have hspec := (exists_quadratic_nonresidue (hS_pr q hqS) (hS_odd q hqS)).choose_spec
          rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      · rw [dif_neg hqS]; exact Nat.coprime_one_left q
  refine ⟨M, a, hM_pos, h8_M, ha_cop, fun p hp hpa i => ?_⟩
  have hp8 : p ≡ a8 [MOD 8] := by
    have h1 := (hpa.of_dvd h8_M).trans (by simpa [eM, aLoc] using ha_crt 2 (mem_insert_self 2 S))
    exact h1
  have hp_odd : Odd p := by
    have h2 : p % 2 = a8 % 2 := hp8.of_dvd (by decide : 2 ∣ 8)
    rw [Nat.odd_iff, h2]; exact Nat.odd_iff.mp ha8_odd
  have hp_neg : jacobiSym (-1) p = if ε none = 0 then 1 else -1 := by
    rw [jacobiSym.mod_right (-1) hp_odd, jacobiSym.mod_right (-1) ha8_odd] at *
    have h4 : p % 4 = a8 % 4 := hp8.of_dvd (by decide : 4 ∣ 8)
    simpa [h4] using ha8_neg
  have hp_two : jacobiSym 2 p = if ε (some none) = 0 then 1 else -1 := by
    rw [jacobiSym.mod_right 2 hp_odd, jacobiSym.mod_right 2 ha8_odd] at *
    have h8 : p % 8 = a8 % 8 := hp8
    simpa [h8] using ha8_two
  have hp_q : ∀ q : S, jacobiSym (q.1 : ℤ) p = if ε (some (some q)) = 0 then 1 else -1 := by
    intro q
    have hq_pr := hS_pr q.1 q.2
    have hq_odd := hS_odd q.1 q.2
    have hq_ne2 := hS_ne2 q.1 q.2
    have hpq : p ≡ aLoc q.1 [MOD q.1] := by
      have h1 := (hpa.of_dvd (hq_M q.1 q.2)).trans
        (by simpa [eM, hq_ne2] using ha_crt q.1 (mem_insert_of_mem q.2))
      exact h1
    have hJp_q : jacobiSym (p : ℤ) q.1 = jacobiSym (aLoc q.1 : ℤ) q.1 := by
      rw [jacobiSym.mod_left (p : ℤ) q.1, jacobiSym.mod_left (aLoc q.1 : ℤ) q.1]
      have hmod : p % q.1 = aLoc q.1 % q.1 := hpq
      congr 1; exact_mod_cast hmod
    have hp4 : p % 4 = a8 % 4 := hp8.of_dvd (by decide : 4 ∣ 8)
    have hqr : jacobiSym (q.1 : ℤ) p =
        (if a8 % 4 = 3 ∧ q.1 % 4 = 3 then -1 else 1) * jacobiSym (p : ℤ) q.1 := by
      by_cases hcond : a8 % 4 = 3 ∧ q.1 % 4 = 3
      · rw [if_pos hcond, neg_one_mul]
        have h1 : p % 4 = 3 := hp4.trans hcond.1
        exact jacobiSym.quadratic_reciprocity_three_mod_four hcond.2 h1
      · rw [if_neg hcond, one_mul]
        have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
        have hq_mod4 : q.1 % 4 = 1 ∨ q.1 % 4 = 3 := by obtain ⟨k, hk⟩ := hq_odd; omega
        have h1 : p % 4 = 1 ∨ q.1 % 4 = 1 := by omega
        rcases h1 with hp1 | hq1
        · exact jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hp1
        · exact jacobiSym.quadratic_reciprocity_one_mod_four hq1 hp_odd
    rw [hqr, hJp_q]
    dsimp only [aLoc]
    rw [if_neg hq_ne2, dif_pos q.2]
    have hval_e : ε (some (some q)) = 0 ∨ ε (some (some q)) = 1 :=
      zmod2_eq_zero_or_one (ε (some (some q)))
    by_cases hcond : a8 % 4 = 3 ∧ q.1 % 4 = 3
    · rw [if_pos hcond]
      rcases hval_e with he0 | he1
      · rw [he0]; simp only [if_pos hcond, zero_add, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
        rw [(exists_quadratic_nonresidue hq_pr hq_odd).choose_spec.2.2]; norm_num
      · rw [he1]; simp only [if_pos hcond, show (1 : ZMod 2) + 1 = 0 by decide,
          show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
        simp
    · rw [if_neg hcond]
      rcases hval_e with he0 | he1
      · rw [he0]; simp only [if_neg hcond, add_zero, ↓reduceIte]; simp
      · rw [he1]; simp only [if_neg hcond, add_zero, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
        rw [(exists_quadratic_nonresidue hq_pr hq_odd).choose_spec.2.2]; norm_num
  -- Combine via sign and prime factorization of Δ i
  have hpow_nat : ∀ (m : ℕ) (c : ZMod 2), (if c = 0 then (1 : ℤ) else -1) ^ m =
      if (m : ZMod 2) * c = 0 then 1 else -1 := by
    intro m c
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hm0 : ((k + k : ℕ) : ZMod 2) = 0 := by
        rw [← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      rw [hm0, zero_mul, if_pos rfl, ← two_mul, pow_mul]
      split_ifs <;> simp
    · have hm1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, show ((2 : ℕ) : ZMod 2) = 0 by decide,
          zero_mul, zero_add]
      rw [hm1, one_mul, pow_succ, pow_mul]
      split_ifs <;> simp
  rw [jacobiSym_eq_sign_mul_factorization (hΔ i) (p := p)]
  -- Rewrite the product over (Δ i).natAbs.primeFactors as a product over insert 2 S
  have hprod_ext' : ∏ ℓ ∈ (Δ i).natAbs.primeFactors,
        (jacobiSym (ℓ : ℤ) p) ^ ((Δ i).natAbs.factorization ℓ) =
      (jacobiSym 2 p) ^ ((Δ i).natAbs.factorization 2) *
      ∏ q : S, (jacobiSym (q.1 : ℤ) p) ^ ((Δ i).natAbs.factorization q.1) := by
    rw [show jacobiSym 2 p = jacobiSym ((2 : ℕ) : ℤ) p by rfl,
      Finset.prod_coe_sort S (fun q => (jacobiSym (q : ℤ) p) ^ ((Δ i).natAbs.factorization q)),
      ← Finset.prod_insert (f := fun ℓ : ℕ => (jacobiSym (ℓ : ℤ) p) ^ ((Δ i).natAbs.factorization ℓ))
        (show 2 ∉ S from Finset.notMem_erase 2 _)]
    refine Finset.prod_subset (hpf_sub i) fun ℓ hℓ hnot => ?_
    have hpr : ℓ.Prime := by
      rcases mem_insert.mp hℓ with rfl | hS'
      · exact Nat.prime_two
      · exact hS_pr ℓ hS'
    have hnd : ¬ ℓ ∣ (Δ i).natAbs := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨hpr, hd, Int.natAbs_ne_zero.mpr (hΔ i)⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  rw [hprod_ext', hp_neg, hp_two]
  have hprod_S : ∏ q : S, (jacobiSym (q.1 : ℤ) p) ^ ((Δ i).natAbs.factorization q.1) =
      ∏ q : S, (if w i (some (some q)) * ε (some (some q)) = 0 then (1 : ℤ) else -1) := by
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hp_q q, hpow_nat]
  rw [hprod_S, hpow_nat]
  have hsign : (if Δ i < 0 then (if ε none = 0 then (1 : ℤ) else -1) else 1) =
      if w i none * ε none = 0 then 1 else -1 := by
    dsimp only [w]
    by_cases hlt : Δ i < 0
    · simp only [if_pos hlt, one_mul]
    · simp only [if_neg hlt, zero_mul, ↓reduceIte]
  rw [hsign]
  -- Product of (if x = 0 then 1 else -1) equals (if sum x = 0 then 1 else -1)
  have hmul_parity : ∀ x y : ZMod 2,
      (if x = 0 then (1 : ℤ) else -1) * (if y = 0 then 1 else -1) =
        if x + y = 0 then 1 else -1 := by
    intro x y
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  have hprod_parity : ∀ (s : Finset S) (f : S → ZMod 2),
      ∏ a ∈ s, (if f a = 0 then (1 : ℤ) else -1) = if ∑ a ∈ s, f a = 0 then 1 else -1 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hmul_parity]
  rw [hprod_parity Finset.univ (fun q => w i (some (some q)) * ε (some (some q))),
    hmul_parity, hmul_parity]
  have hsum_idx : w i none * ε none + (w i (some none) * ε (some none) +
      ∑ q : S, w i (some (some q)) * ε (some (some q))) = ∑ k : Idx, w i k * ε k := by
    dsimp [Idx]
    rw [Fintype.sum_option, Fintype.sum_option]
    rfl
  change (if w i none * ε none + (w i (some none) * ε (some none) +
      ∑ q : S, w i (some (some q)) * ε (some (some q))) = 0 then (1 : ℤ) else -1) = -1
  rw [hsum_idx, hdot i, if_neg (by decide : (1 : ZMod 2) ≠ 0)]

/-! #### Type-Q cubic factorization and Frobenius action -/

private lemma vandermonde_sq_eq_cubicDisc {K : Type*} [CommRing K]
    (a b c r₁ r₂ r₃ : K)
    (h1 : r₁ + r₂ + r₃ = -a)
    (h2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = b)
    (h3 : r₁ * r₂ * r₃ = -c) :
    ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 = cubicDisc a b c := by
  have ha : a = -(r₁ + r₂ + r₃) := by linear_combination h1
  have hb : b = r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := h2.symm
  have hc : c = -(r₁ * r₂ * r₃) := by linear_combination h3
  rw [ha, hb, hc, cubicDisc]
  ring

private lemma cubic_split_roots {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (a b c : ℤ) (hJ : jacobiSym (cubicDisc a b c) p = -1) :
    let K := AlgebraicClosure (ZMod p)
    let f : ZMod p →+* K := algebraMap (ZMod p) K
    ∃ (u s t : ZMod p) (r₂ r₃ : K),
      cubicPoly (a : ZMod p) (b : ZMod p) (c : ZMod p) = (X - C u) * (X ^ 2 + C s * X + C t) ∧
      (X ^ 2 + C s * X + C t : (ZMod p)[X]).map f = (X - C r₂) * (X - C r₃) ∧
      r₂ ^ p = r₃ ∧ r₃ ^ p = r₂ ∧ r₂ ≠ r₃ ∧ r₂ ≠ f u ∧ r₃ ≠ f u ∧
      (f u) + r₂ + r₃ = -(a : K) ∧
      (f u) * r₂ + r₂ * r₃ + r₃ * (f u) = (b : K) ∧
      (f u) * r₂ * r₃ = -(c : K) := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  let F : (ZMod p)[X] := cubicPoly (a : ZMod p) (b : ZMod p) (c : ZMod p)
  have hF_monic : F.Monic := by
    have hdeg3 : (X ^ 3 : (ZMod p)[X]).degree = 3 := by simp
    have hlt : (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p) : (ZMod p)[X]).degree < 3 := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by decide)))
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 _) (by decide)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
    have hrearr : F = X ^ 3 + (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)) := by
      dsimp [F, cubicPoly]; ring
    rw [hrearr]
    exact (monic_X_pow 3).add_of_left (by rwa [hdeg3])
  have hF_deg : F.natDegree = 3 := by
    have hrearr : F = X ^ 3 + (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)) := by
      dsimp [F, cubicPoly]; ring
    have hlt : (C (a : ZMod p) * X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p) : (ZMod p)[X]).natDegree < 3 := by
      have h1 : (C (a : ZMod p) * X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
        (natDegree_C_mul_le _ _).trans (by simp)
      have h2 : (C (b : ZMod p) * X : (ZMod p)[X]).natDegree ≤ 2 :=
        (natDegree_C_mul_le _ _).trans (by simp)
      have h3 : (C (c : ZMod p) : (ZMod p)[X]).natDegree ≤ 2 := by simp
      have h4 := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
      omega
    rw [hrearr, natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt)]
    simp
  -- Split F.map f into 3 linear factors in K
  have hFK_monic : (F.map f).Monic := hF_monic.map f
  have hFK_deg : (F.map f).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective f.injective, hF_deg]
  have hsplits : (F.map f).Splits := IsAlgClosed.splits (F.map f)
  have hcard : (F.map f).roots.card = 3 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hFK_deg]
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hFK_eq : F.map f = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hFK_monic
      (by rw [hcard, hFK_deg])
    rw [hroots] at hprod
    simpa [mul_assoc] using hprod.symm
  -- Read Vieta relations by comparing coefficients of F.map f and (X - r₁)(X - r₂)(X - r₃)
  have hvieta : r₁ + r₂ + r₃ = -(a : K) ∧ r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = (b : K) ∧
      r₁ * r₂ * r₃ = -(c : K) := by
    have hmapF : F.map f = X ^ 3 + C (a : K) * X ^ 2 + C (b : K) * X + C (c : K) := by
      dsimp only [F, cubicPoly]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_C]
      rw [map_intCast f a, map_intCast f b, map_intCast f c]
    have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
        X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X +
          C (-(r₁ * r₂ * r₃)) := by
      simp only [map_neg, map_add, map_mul]; ring
    rw [hmapF, hexp] at hFK_eq
    have hc2 := congrArg (fun P : K[X] => P.coeff 2) hFK_eq
    have hc1 := congrArg (fun P : K[X] => P.coeff 1) hFK_eq
    have hc0 := congrArg (fun P : K[X] => P.coeff 0) hFK_eq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    exact ⟨by linear_combination hc2, by linear_combination -hc1, by linear_combination hc0⟩
  -- Vandermonde δ = (r₁ - r₂)(r₂ - r₃)(r₃ - r₁) satisfies δ^2 = disc and δ^p = -δ ≠ 0
  set δ : K := (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)
  have hδ2 : δ ^ 2 = ((cubicDisc a b c : ℤ) : K) := by
    have h1 := vandermonde_sq_eq_cubicDisc (a : K) (b : K) (c : K) r₁ r₂ r₃ hvieta.1 hvieta.2.1 hvieta.2.2
    dsimp only [δ]
    rw [h1]
    change cubicDisc (Int.castRingHom K a) (Int.castRingHom K b) (Int.castRingHom K c) =
      Int.castRingHom K (cubicDisc a b c)
    simp only [cubicDisc, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have heuler : ((cubicDisc a b c : ℤ) : K) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p (cubicDisc a b c)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa only [map_pow, map_intCast, map_neg, map_one, Int.cast_neg, Int.cast_one] using
      congrArg f he.symm
  have hδ0 : δ ≠ 0 := by
    intro h0
    have hp2pos : 0 < p / 2 := by
      have := (Fact.out : p.Prime).two_le; obtain ⟨k, rfl⟩ := hp_odd; omega
    rw [← hδ2, h0, zero_pow (by decide : 2 ≠ 0), zero_pow hp2pos.ne'] at heuler
    exact one_ne_zero (neg_eq_zero.mp heuler.symm)
  have hδp : δ ^ p = -δ := by
    have hpodd : p = 2 * (p / 2) + 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
    calc δ ^ p = δ ^ (2 * (p / 2) + 1) := congrArg (δ ^ ·) hpodd
      _ = (δ ^ 2) ^ (p / 2) * δ := by rw [pow_succ, pow_mul]
      _ = -δ := by rw [hδ2, heuler]; ring
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    have := (Fact.out : p.Prime).two_le
    obtain ⟨k, rfl⟩ := hp_odd; omega
  have hneg_ne : -δ ≠ δ := fun h => hδ0 ((mul_eq_zero.mp (show 2 * δ = 0 by linear_combination -h)).resolve_left h2K)
  have hne12 : r₁ ≠ r₂ := fun h => hδ0 (by simp [δ, h])
  have hne23 : r₂ ≠ r₃ := fun h => hδ0 (by simp [δ, h])
  have hne31 : r₃ ≠ r₁ := fun h => hδ0 (by simp [δ, h])
  -- Each r_i^p is a root of F.map f, hence in {r₁, r₂, r₃}
  have hfrob_mem : ∀ z : K, (z = r₁ ∨ z = r₂ ∨ z = r₃) →
      z ^ p = r₁ ∨ z ^ p = r₂ ∨ z ^ p = r₃ := by
    intro z hz
    have hroot : eval₂ f z F = 0 := by
      rw [← Polynomial.eval_map, hFK_eq]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      rcases hz with rfl | rfl | rfl <;> simp
    have hrootp : eval₂ f (z ^ p) F = 0 := by
      rw [← eval₂_pow_card, hroot, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [← Polynomial.eval_map, hFK_eq] at hrootp
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hrootp
    rcases hrootp with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Frobenius on δ equals (r₁^p - r₂^p)(r₂^p - r₃^p)(r₃^p - r₁^p) = -δ, forcing a transposition!
  have hδp_exp : (r₁ ^ p - r₂ ^ p) * (r₂ ^ p - r₃ ^ p) * (r₃ ^ p - r₁ ^ p) = -δ := by
    rw [← hδp]
    dsimp [δ]
    rw [mul_pow, mul_pow, sub_pow_char, sub_pow_char, sub_pow_char]
  have htrans : ∃ x y z : K,
      (x ^ p = x ∧ y ^ p = z ∧ z ^ p = y ∧ y ≠ z ∧ y ≠ x ∧ z ≠ x) ∧
      ((x = r₁ ∧ y = r₂ ∧ z = r₃) ∨ (x = r₂ ∧ y = r₃ ∧ z = r₁) ∨ (x = r₃ ∧ y = r₁ ∧ z = r₂)) := by
    rcases hfrob_mem r₁ (Or.inl rfl) with h1 | h1 | h1 <;>
    rcases hfrob_mem r₂ (Or.inr (Or.inl rfl)) with h2 | h2 | h2 <;>
    rcases hfrob_mem r₃ (Or.inr (Or.inr rfl)) with h3 | h3 | h3
    all_goals
      rw [h1, h2, h3] at hδp_exp
      try (exfalso; apply hδ0; simp only [sub_self, mul_zero, zero_mul] at hδp_exp; exact neg_eq_zero.mp hδp_exp.symm)
    · -- (r₁, r₂, r₃) -> +δ = -δ
      exfalso; exact hneg_ne hδp_exp.symm
    · -- (r₁, r₃, r₂) -> transposition fixing r₁!
      exact ⟨r₁, r₂, r₃, ⟨h1, h2, h3, hne23, hne12.symm, hne31⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · -- (r₂, r₁, r₃) -> transposition fixing r₃!
      exact ⟨r₃, r₁, r₂, ⟨h3, h1, h2, hne12, hne31.symm, hne23⟩, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · -- (r₂, r₃, r₁) -> 3-cycle, +δ = -δ
      exfalso; apply hneg_ne; linear_combination -hδp_exp
    · -- (r₃, r₁, r₂) -> 3-cycle, +δ = -δ
      exfalso; apply hneg_ne; linear_combination -hδp_exp
    · -- (r₃, r₂, r₁) -> transposition fixing r₂!
      exact ⟨r₂, r₃, r₁, ⟨h2, h3, h1, hne31, hne23.symm, hne12⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  obtain ⟨x, y, z, ⟨hxp, hyp, hzp, hyz, hyx, hzx⟩, hperm⟩ := htrans
  -- Since x^p = x in K, x lies in the image of f : ZMod p →+* K
  have hmem_zmod : ∀ w : K, w ^ p = w → ∃ u : ZMod p, f u = w := by
    intro w hwp
    let P : K[X] := X ^ p - X
    have hP_deg : P.natDegree = p := by
      dsimp [P]
      have hlt : (X : K[X]).natDegree < (X ^ p : K[X]).natDegree := by
        simp [(Fact.out : p.Prime).one_lt]
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hP_ne0 : P ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hP_deg
      exact (Fact.out : p.Prime).ne_zero hP_deg.symm
    have hsub : (Finset.univ.image f) ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, IsRoot.def]
      simp [P, ← map_pow, ZMod.pow_card]
    have hcard_le : P.roots.toFinset.card ≤ (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have heq_set : Finset.univ.image f = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    have hw_mem : w ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, IsRoot.def]
      simp [P, hwp]
    rw [← heq_set] at hw_mem
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hw_mem
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hmem_zmod x hxp
  have hsum_fp : (-(y + z)) ^ p = -(y + z) := by
    rw [neg_pow, add_pow_char, hyp, hzp, add_comm, hp_odd.neg_one_pow]
    -- Wait: neg_pow gives (-1)^p * (y+z)^p = -(y+z)!
    ring
  have hprod_fp : (y * z) ^ p = y * z := by rw [mul_pow, hyp, hzp, mul_comm]
  obtain ⟨s, hs⟩ := hmem_zmod (-(y + z)) hsum_fp
  obtain ⟨t, ht⟩ := hmem_zmod (y * z) hprod_fp
  have hvieta' : x + y + z = -(a : K) ∧ x * y + y * z + z * x = (b : K) ∧ x * y * z = -(c : K) := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hvieta
    · exact ⟨by linear_combination hvieta.1, by linear_combination hvieta.2.1,
        by linear_combination hvieta.2.2⟩
    · exact ⟨by linear_combination hvieta.1, by linear_combination hvieta.2.1,
        by linear_combination hvieta.2.2⟩
  have hQmap : (X ^ 2 + C s * X + C t : (ZMod p)[X]).map f = (X - C y) * (X - C z) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, hs, ht,
      map_neg, map_add, map_mul]
    ring
  have hFfac : F = (X - C u) * (X ^ 2 + C s * X + C t) := by
    apply Polynomial.map_injective f f.injective
    rw [Polynomial.map_mul, hQmap]
    simp only [Polynomial.map_sub, map_X, map_C, hu]
    rw [hFK_eq]
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
  exact ⟨u, s, t, y, z, hFfac, hQmap, hyp, hzp, hyz, hu.symm ▸ hyx, hu.symm ▸ hzx,
    hu.symm ▸ hvieta'.1, hu.symm ▸ hvieta'.2.1, hu.symm ▸ hvieta'.2.2⟩

/-- CRT lifting of a `ZMod n` element from componentwise values modulo each prime factor `p ∣ n`. -/
private lemma zmod_crt_exists {n : ℕ} (hsf : Squarefree n)
    (v : ∀ p : n.primeFactors, ZMod (p : ℕ)) :
    ∃ x : ZMod n, ∀ p : n.primeFactors,
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) x = v p := by
  classical
  have hprod : n = ∏ q : n.primeFactors, (q : ℕ) :=
    (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
      (Finset.prod_coe_sort n.primeFactors (fun x : ℕ => x)).symm
  have hcop : Pairwise (fun p q : n.primeFactors => Nat.Coprime (p : ℕ) (q : ℕ)) := by
    intro p q hpq
    rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)]
    intro hval; exact hpq (Subtype.ext hval)
  let eiso : ZMod n ≃+* (Π q : n.primeFactors, ZMod (q : ℕ)) :=
    (ZMod.ringEquivCongr hprod).trans
      (ZMod.prodEquivPi (fun q : n.primeFactors => (q : ℕ)) hcop)
  refine ⟨eiso.symm v, fun p => ?_⟩
  have huniq : (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) =
      (Pi.evalRingHom (fun q : n.primeFactors => ZMod (q : ℕ)) p).comp eiso.toRingHom := by
    haveI : NeZero n := ⟨hsf.ne_zero⟩
    ext a
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
  rw [huniq]
  simp

/-- CRT lifting of polynomials over `ZMod n` from componentwise polynomials of bounded degree. -/
private lemma poly_crt_exists {n : ℕ} (hsf : Squarefree n) (D : ℕ)
    (P : ∀ p : n.primeFactors, (ZMod (p : ℕ))[X]) (hdeg : ∀ p, (P p).natDegree ≤ D) :
    ∃ G : (ZMod n)[X], ∀ p : n.primeFactors,
      G.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) = P p := by
  classical
  have hc : ∀ k : ℕ, ∃ c : ZMod n, ∀ p : n.primeFactors,
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) c = (P p).coeff k :=
    fun k => zmod_crt_exists hsf (fun p => (P p).coeff k)
  let G : (ZMod n)[X] := ∑ k ∈ Finset.range (D + 1), C (hc k).choose * X ^ k
  refine ⟨G, fun p => ?_⟩
  ext k
  rw [Polynomial.coeff_map]
  by_cases hk : k ≤ D
  · have hcoeff : G.coeff k = (hc k).choose := by
      dsimp [G]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [coeff_C_mul, coeff_X_pow, hj.symm]
      · intro hk_not; exact absurd (mem_range.mpr (by omega)) hk_not
    rw [hcoeff]
    exact (hc k).choose_spec p
  · have hcoeffG : G.coeff k = 0 := by
      dsimp [G]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjD := mem_range.mp hj
      simp [coeff_C_mul, coeff_X_pow, show k ≠ j by omega]
    have hcoeffP : (P p).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have := hdeg p; omega)
    rw [hcoeffG, map_zero, hcoeffP]

/-- **Proposition 11.4 (algebraic type-Q cubic Frobenius step)**: every `n ∈ W*` whose prime
factors all satisfy `(disc F / p) = -1` passes Grantham's type-Q cubic Frobenius test for `F`. -/
theorem typeQ_frobenius_of_fullWilliams {a b c : ℤ} {n : ℕ} (hn : IsFullWilliams n)
    (hJ : ∀ p ∈ n.primeFactors, jacobiSym (cubicDisc a b c) p = -1) :
    PassesTypeQFrobenius a b c n := by
  classical
  have hJn : jacobiSym (cubicDisc a b c) n = -1 :=
    jacobiSym_eq_of_forall_primeFactors hn (Or.inr rfl) hJ
  -- Extract componentwise split data at each p ∈ n.primeFactors
  have hloc : ∀ p : n.primeFactors,
      ∃ (u s t : ZMod (p : ℕ)) (A B : (ZMod (p : ℕ))[X]),
        cubicPoly (a : ZMod (p : ℕ)) (b : ZMod (p : ℕ)) (c : ZMod (p : ℕ)) =
          (X - C u) * (X ^ 2 + C s * X + C t) ∧
        (X - C u) ∣ X ^ n - X ∧
        (X ^ 2 + C s * X + C t) ∣ X ^ (n ^ 2) - X ∧
        A * (X ^ 2 + C s * X + C t) + B * (X ^ n - X) = 1 := by
    intro p
    have hpp := Nat.prime_of_mem_primeFactors p.2
    haveI : Fact (p : ℕ).Prime := ⟨hpp⟩
    have hpo : Odd (p : ℕ) := hn.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors p.2)
    obtain ⟨u, s, t, r₂, r₃, hFfac, hQmap, hr₂p, hr₃p, hr₂₃, _, _, _, _, _⟩ :=
      cubic_split_roots hpo a b c (hJ p p.2)
    let K := AlgebraicClosure (ZMod (p : ℕ))
    let f : ZMod (p : ℕ) →+* K := algebraMap (ZMod (p : ℕ)) K
    have hple : (p : ℕ) ≤ n := Nat.le_of_dvd hn.1.pos (Nat.dvd_of_mem_primeFactors p.2)
    have hfull := hn.2 p p.2
    -- For any root z ∈ {r₂, r₃}: z^(p^2) = z, so z^n = z^p and z^(n^2) = z
    have hpow_n : ∀ z : K, z ^ (p : ℕ) ^ 2 = z → z ^ n = z ^ (p : ℕ) := by
      intro z hzp2
      by_cases hz : z = 0
      · subst hz; rw [zero_pow hn.1.ne_zero, zero_pow hpp.ne_zero]
      · have hp2 : 1 ≤ (p : ℕ) ^ 2 := Nat.one_le_pow 2 p hpp.pos
        have h1 : z ^ ((p : ℕ) ^ 2 - 1) = 1 := by
          apply mul_right_cancel₀ hz
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp2, hzp2]
        obtain ⟨k, hk⟩ := hfull
        calc z ^ n = z ^ (n - (p : ℕ) + (p : ℕ)) := congrArg (z ^ ·) (Nat.sub_add_cancel hple).symm
          _ = (z ^ ((p : ℕ) ^ 2 - 1)) ^ k * z ^ (p : ℕ) := by rw [hk, pow_add, pow_mul]
          _ = z ^ (p : ℕ) := by rw [h1, one_pow, one_mul]
    have hr₂_p2 : r₂ ^ (p : ℕ) ^ 2 = r₂ := by rw [sq, pow_mul, hr₂p, hr₃p]
    have hr₃_p2 : r₃ ^ (p : ℕ) ^ 2 = r₃ := by rw [sq, pow_mul, hr₃p, hr₂p]
    have hr₂n : r₂ ^ n = r₃ := (hpow_n r₂ hr₂_p2).trans hr₂p
    have hr₃n : r₃ ^ n = r₂ := (hpow_n r₃ hr₃_p2).trans hr₃p
    have hr₂n2 : r₂ ^ (n ^ 2) = r₂ := by rw [sq, pow_mul, hr₂n, hr₃n]
    have hr₃n2 : r₃ ^ (n ^ 2) = r₃ := by rw [sq, pow_mul, hr₃n, hr₂n]
    have hL_dvd : (X - C u : (ZMod (p : ℕ))[X]) ∣ X ^ n - X := by
      rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
      by_cases hu0 : u = 0
      · subst hu0; rw [zero_pow hn.1.ne_zero]
      · obtain ⟨k, hk⟩ := (hn.1.2.2.2.2 p p.2).1
        calc u ^ n = u ^ ((n - 1) + 1) := congrArg (u ^ ·) (by have := hn.1.pos; omega)
          _ = (u ^ ((p : ℕ) - 1)) ^ k * u := by rw [pow_succ, hk, pow_mul]
          _ = u := by rw [ZMod.pow_card_sub_one_eq_one hu0, one_pow, one_mul]
    let Qp : (ZMod (p : ℕ))[X] := X ^ 2 + C s * X + C t
    have hQp_monic : Qp.Monic := by
      have hrearr : Qp = X ^ 2 + (C s * X + C t) := by dsimp [Qp]; ring
      rw [hrearr]
      refine (monic_X_pow 2).add_of_left ?_
      have hlt : (C s * X + C t : (ZMod (p : ℕ))[X]).degree < 2 :=
        lt_of_le_of_lt (degree_add_le _ _)
          (max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
            (lt_of_le_of_lt degree_C_le (by decide)))
      simpa using hlt
    have hQp_sep : (Qp.map f).Separable := by
      rw [hQmap]
      exact (separable_X_sub_C (x := r₂)).mul separable_X_sub_C
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hr₂₃).isUnit)
    have hQp_splits : (Qp.map f).Splits := by
      rw [hQmap]; exact (Splits.X_sub_C r₂).mul (Splits.X_sub_C r₃)
    have hQ_dvd : Qp ∣ X ^ (n ^ 2) - X := by
      refine dvd_of_forall_roots_eval_zero f.injective Qp (X ^ (n ^ 2) - X) hQp_monic
        hQp_monic.ne_zero hQp_splits hQp_sep (fun z hz => ?_)
      rw [hQmap, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      rw [Polynomial.IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X,
        eval_sub, eval_pow, eval_X, sub_eq_zero]
      rcases hz with rfl | rfl
      · exact hr₂n2
      · exact hr₃n2
    -- Show Qp is irreducible over ZMod p, hence coprime to X^n - X
    have hQp_cop : IsCoprime Qp (X ^ n - X) := by
      have hQp_deg : Qp.natDegree = 2 := by
        have h := congrArg Polynomial.natDegree hQmap
        rw [Polynomial.natDegree_map_eq_of_injective f.injective] at h
        rw [h, natDegree_mul (X_sub_C_ne_zero r₂) (X_sub_C_ne_zero r₃),
          natDegree_X_sub_C, natDegree_X_sub_C]
      have hQp_irr : Irreducible Qp := by
        apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        · rw [hQp_deg]; decide
        · intro v hv
          have h1 : (Qp.map f).IsRoot (f v) := by
            rw [Polynomial.IsRoot.def, eval_map, eval₂_eq_eval_map]; simpa [IsRoot.def] using hv
          rw [hQmap, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
            mul_eq_zero, sub_eq_zero, sub_eq_zero] at h1
          have hfp : (f v) ^ (p : ℕ) = f v := by rw [← map_pow, ZMod.pow_card]
          rcases h1 with h2 | h3
          · rw [h2, hr₂p] at hfp; exact hr₂₃ hfp.symm
          · rw [h3, hr₃p] at hfp; exact hr₂₃ hfp
      refine hQp_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hmap := Polynomial.map_dvd f hdvd
      rw [hQmap, Polynomial.map_sub, Polynomial.map_pow, map_X] at hmap
      have hr2_root : ((X : K[X]) ^ n - X).IsRoot r₂ :=
        Polynomial.dvd_iff_isRoot.mp ((dvd_mul_right _ _).trans hmap)
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, hr₂n, sub_eq_zero] at hr2_root
      exact hr₂₃ hr2_root.symm
    obtain ⟨A, B, hAB⟩ := hQp_cop
    exact ⟨u, s, t, A, B, hFfac, hL_dvd, hQ_dvd, hAB⟩
  -- Patch u, s, t and Bezout cofactors A, B via CRT
  obtain ⟨u, hu⟩ := zmod_crt_exists hn.1.2.1 (fun p => (hloc p).choose)
  obtain ⟨s, hs⟩ := zmod_crt_exists hn.1.2.1 (fun p => (hloc p).choose_spec.choose)
  obtain ⟨t, ht⟩ := zmod_crt_exists hn.1.2.1 (fun p => (hloc p).choose_spec.choose_spec.choose)
  let A_loc : ∀ p : n.primeFactors, (ZMod (p : ℕ))[X] :=
    fun p => (hloc p).choose_spec.choose_spec.choose_spec.choose
  let B_loc : ∀ p : n.primeFactors, (ZMod (p : ℕ))[X] :=
    fun p => (hloc p).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let DA : ℕ := Finset.univ.sup (fun p : n.primeFactors => (A_loc p).natDegree)
  let DB : ℕ := Finset.univ.sup (fun p : n.primeFactors => (B_loc p).natDegree)
  obtain ⟨A, hA⟩ := poly_crt_exists hn.1.2.1 DA A_loc
    (fun p => Finset.le_sup (f := fun q : n.primeFactors => (A_loc q).natDegree) (mem_univ p))
  obtain ⟨B, hB⟩ := poly_crt_exists hn.1.2.1 DB B_loc
    (fun p => Finset.le_sup (f := fun q : n.primeFactors => (B_loc q).natDegree) (mem_univ p))
  let L : (ZMod n)[X] := X - C u
  let Q : (ZMod n)[X] := X ^ 2 + C s * X + C t
  have hQ_monic : Q.Monic := by
    have hrearr : Q = X ^ 2 + (C s * X + C t) := by dsimp [Q]; ring
    rw [hrearr]
    have hlt : (C s * X + C t : (ZMod n)[X]).degree < 2 :=
      lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
          (lt_of_le_of_lt degree_C_le (by decide)))
    exact (monic_X_pow 2).add_of_left (by
      haveI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by have := hn.1.2.2.1; omega)
      simpa [degree_X_pow] using hlt)
  have hL_map : ∀ p : n.primeFactors,
      L.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) =
        X - C (hloc p).choose := fun p => by
    dsimp [L]; simp [hu p]
  have hQ_map : ∀ p : n.primeFactors,
      Q.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) =
        X ^ 2 + C (hloc p).choose_spec.choose * X +
          C (hloc p).choose_spec.choose_spec.choose := fun p => by
    dsimp [Q]; simp [hs p, ht p]
  refine ⟨hJn, u, s, t, ?_, ?_, ?_, ?_⟩
  · -- cubicPoly = L * Q via castHom_separate on every coefficient
    ext k
    apply sub_eq_zero.mp
    apply castHom_separate hn.1.2.1
    intro p hp
    let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
    have h1 := (hloc ⟨p, hp⟩).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hcp : (cubicPoly (a : ZMod n) (b : ZMod n) (c : ZMod n)).map φ =
        cubicPoly (a : ZMod p) (b : ZMod p) (c : ZMod p) := by
      dsimp [cubicPoly]; simp [φ]
    have hmap : (cubicPoly (a : ZMod n) (b : ZMod n) (c : ZMod n) - L * Q).map φ = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hL_map ⟨p, hp⟩, hQ_map ⟨p, hp⟩, hcp]
      exact sub_eq_zero.mpr h1
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff k) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    simpa [φ, L, Q] using hc
  · refine dvd_of_forall_castHom_dvd hn.1.2.1 L (X ^ n - X) (monic_X_sub_C u) (fun p hp => ?_)
    rw [hL_map ⟨p, hp⟩, Polynomial.map_sub, Polynomial.map_pow, map_X]
    exact (hloc ⟨p, hp⟩).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  · refine dvd_of_forall_castHom_dvd hn.1.2.1 Q (X ^ (n ^ 2) - X) hQ_monic (fun p hp => ?_)
    rw [hQ_map ⟨p, hp⟩, Polynomial.map_sub, Polynomial.map_pow, map_X]
    exact (hloc ⟨p, hp⟩).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  · refine ⟨A, B, ?_⟩
    ext k
    apply sub_eq_zero.mp
    apply castHom_separate hn.1.2.1
    intro p hp
    let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
    have hmap : (A * Q + B * (X ^ n - X) - 1).map φ = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
        hA ⟨p, hp⟩, hB ⟨p, hp⟩, hQ_map ⟨p, hp⟩]
      have hbez := (hloc ⟨p, hp⟩).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
      dsimp [A_loc, B_loc]
      exact sub_eq_zero.mpr hbez
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff k) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    simpa [φ, Q] using hc

/-- **Proposition 11.4 (sufficiency)**: if no odd product of the nonzero discriminants
`Δ_i = cubicDisc (a i) (b i) (c i)` is a rational square, then there is a reduced progression
`r mod M` such that every `n ∈ W*` whose prime factors all lie in `r mod M` simultaneously
passes Grantham's type-Q cubic Frobenius test for all `F_i`. -/
theorem prop_cubics_sufficiency {v : ℕ} (a b c : Fin v → ℤ)
    (hΔ : ∀ i, cubicDisc (a i) (b i) (c i) ≠ 0)
    (hno : ∀ I : Finset (Fin v), Odd I.card →
      ¬ IsSquare (∏ i ∈ I, ((cubicDisc (a i) (b i) (c i) : ℤ) : ℚ))) :
    ∃ (M r : ℕ), 0 < M ∧ Nat.Coprime r M ∧
      ∀ n : ℕ, IsFullWilliams n → (∀ p ∈ n.primeFactors, p ≡ r [MOD M]) →
        ∀ i : Fin v, PassesTypeQFrobenius (a i) (b i) (c i) n := by
  obtain ⟨M, r, hM, _, hcop, hJ⟩ :=
    exists_class_jacobi_eq_neg_one (fun i => cubicDisc (a i) (b i) (c i)) hΔ hno
  exact ⟨M, r, hM, hcop, fun n hn hall i =>
    typeQ_frobenius_of_fullWilliams hn
      (fun p hp => hJ p (Nat.prime_of_mem_primeFactors hp) (hall p hp) i)⟩

/-- **Proposition 11.4 (full equivalence given Theorem 1.1)**: assuming every reduced progression
contains an element of `W*` whose prime factors lie in that progression, simultaneous type-Q
cubic Frobenius pseudoprimes in `W*` exist for `F_1, ..., F_v` if and only if no odd product
of their discriminants is a square in `ℚ`. -/
theorem prop_cubics_iff {v : ℕ} (a b c : Fin v → ℤ)
    (hΔ : ∀ i, cubicDisc (a i) (b i) (c i) ≠ 0)
    (hW : ∀ M r : ℕ, 0 < M → Nat.Coprime r M →
      ∃ n : ℕ, IsFullWilliams n ∧ ∀ p ∈ n.primeFactors, p ≡ r [MOD M]) :
    (∀ I : Finset (Fin v), Odd I.card →
      ¬ IsSquare (∏ i ∈ I, ((cubicDisc (a i) (b i) (c i) : ℤ) : ℚ))) ↔
    ∃ n : ℕ, IsFullWilliams n ∧ ∀ i : Fin v, PassesTypeQFrobenius (a i) (b i) (c i) n := by
  constructor
  · intro hno
    obtain ⟨M, r, hM, hcop, hclass⟩ := prop_cubics_sufficiency a b c hΔ hno
    obtain ⟨n, hn, hall⟩ := hW M r hM hcop
    exact ⟨n, hn, hclass n hn hall⟩
  · rintro ⟨n, _, hpass⟩
    exact prop_cubics_necessity (fun i => (hpass i).1)

/-! ### Equation (11.7): Full bilateral Perrin Q-signature -/

/-- Forward Perrin sequence `P_0 = 3, P_1 = 0, P_2 = 2, P_{k+3} = P_{k+1} + P_k`. -/
def perrinPos : ℕ → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | k + 3 => perrinPos (k + 1) + perrinPos k

/-- Backward Perrin sequence `P_{-k}`: `P_0 = 3, P_{-1} = -1, P_{-2} = 1, P_{-(k+3)} = P_{-k} - P_{-(k+2)}`. -/
def perrinNeg : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | k + 3 => perrinNeg k - perrinNeg (k + 2)

/-- Binet power-sum formula for the forward Perrin sequence over any commutative ring. -/
theorem perrinPos_binet {K : Type*} [CommRing K] {r₁ r₂ r₃ : K}
    (h1 : r₁ + r₂ + r₃ = 0) (h2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = -1) (h3 : r₁ * r₂ * r₃ = 1) :
    ∀ k : ℕ, (perrinPos k : K) = r₁ ^ k + r₂ ^ k + r₃ ^ k := by
  have hcub : ∀ r : K, (r = r₁ ∨ r = r₂ ∨ r = r₃) → r ^ 3 = r + 1 := by
    intro r hr
    have hfact : (r - r₁) * (r - r₂) * (r - r₃) = 0 := by
      rcases hr with rfl | rfl | rfl <;> simp
    have hexp : r ^ 3 - (r₁ + r₂ + r₃) * r ^ 2 + (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * r - r₁ * r₂ * r₃ = 0 := by
      linear_combination hfact
    rw [h1, h2, h3] at hexp
    linear_combination hexp
  have hr1 := hcub r₁ (Or.inl rfl)
  have hr2 := hcub r₂ (Or.inr (Or.inl rfl))
  have hr3 := hcub r₃ (Or.inr (Or.inr rfl))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [perrinPos]
    | 1 => simp [perrinPos, h1]
    | 2 =>
      simp only [perrinPos, Int.cast_ofNat]
      linear_combination -(r₁ + r₂ + r₃) * h1 + 2 * h2
    | k + 3 =>
      rw [perrinPos, Int.cast_add, ih (k + 1) (by omega), ih k (by omega)]
      have hpow : ∀ r : K, r ^ 3 = r + 1 → r ^ (k + 3) = r ^ (k + 1) + r ^ k := by
        intro r hr; rw [pow_add, hr]; ring
      rw [hpow r₁ hr1, hpow r₂ hr2, hpow r₃ hr3]; ring

/-- Binet power-sum formula for the backward Perrin sequence `P_{-k}` over any field. -/
theorem perrinNeg_binet {K : Type*} [Field K] {r₁ r₂ r₃ : K}
    (h1 : r₁ + r₂ + r₃ = 0) (h2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = -1) (h3 : r₁ * r₂ * r₃ = 1) :
    ∀ k : ℕ, (perrinNeg k : K) = (r₁⁻¹) ^ k + (r₂⁻¹) ^ k + (r₃⁻¹) ^ k := by
  have hr10 : r₁ ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at h3; exact zero_ne_one h3
  have hr20 : r₂ ≠ 0 := fun h => by rw [h, mul_zero, zero_mul] at h3; exact zero_ne_one h3
  have hr30 : r₃ ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact zero_ne_one h3
  have hinv_cub : ∀ r : K, r ≠ 0 → r ^ 3 = r + 1 → (r⁻¹) ^ 3 = 1 - (r⁻¹) ^ 2 := by
    intro r hr0 hr
    apply mul_right_cancel₀ (pow_ne_zero 3 hr0)
    rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow, sub_mul, one_mul,
      show (r⁻¹) ^ 2 * r ^ 3 = (r⁻¹ * r) ^ 2 * r by ring, inv_mul_cancel₀ hr0, one_pow, one_mul]
    linear_combination -hr
  have hcub : ∀ r : K, (r = r₁ ∨ r = r₂ ∨ r = r₃) → r ^ 3 = r + 1 := by
    intro r hr
    have hfact : (r - r₁) * (r - r₂) * (r - r₃) = 0 := by
      rcases hr with rfl | rfl | rfl <;> simp
    have hexp : r ^ 3 - (r₁ + r₂ + r₃) * r ^ 2 + (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * r - r₁ * r₂ * r₃ = 0 := by
      linear_combination hfact
    rw [h1, h2, h3] at hexp; linear_combination hexp
  have hi1 := hinv_cub r₁ hr10 (hcub r₁ (Or.inl rfl))
  have hi2 := hinv_cub r₂ hr20 (hcub r₂ (Or.inr (Or.inl rfl)))
  have hi3 := hinv_cub r₃ hr30 (hcub r₃ (Or.inr (Or.inr rfl)))
  have hsum1 : r₁⁻¹ + r₂⁻¹ + r₃⁻¹ = -1 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hr10 hr20) hr30)
    have hmul : (r₁⁻¹ + r₂⁻¹ + r₃⁻¹) * (r₁ * r₂ * r₃) = r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
      field_simp [hr10, hr20, hr30]; ring
    rw [hmul, h2, h3]; ring
  have hsym2 : r₁⁻¹ * r₂⁻¹ + r₂⁻¹ * r₃⁻¹ + r₃⁻¹ * r₁⁻¹ = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hr10 hr20) hr30)
    have hmul : (r₁⁻¹ * r₂⁻¹ + r₂⁻¹ * r₃⁻¹ + r₃⁻¹ * r₁⁻¹) * (r₁ * r₂ * r₃) = r₁ + r₂ + r₃ := by
      field_simp [hr10, hr20, hr30]; ring
    rw [hmul, h1, zero_mul]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [perrinNeg]
    | 1 => simp [perrinNeg, hsum1]
    | 2 =>
      simp only [perrinNeg, Int.cast_one]
      have : (r₁⁻¹ + r₂⁻¹ + r₃⁻¹) ^ 2 - 2 * (r₁⁻¹ * r₂⁻¹ + r₂⁻¹ * r₃⁻¹ + r₃⁻¹ * r₁⁻¹) =
          (r₁⁻¹) ^ 2 + (r₂⁻¹) ^ 2 + (r₃⁻¹) ^ 2 := by ring
      rw [hsum1, hsym2] at this
      linear_combination this
    | k + 3 =>
      rw [perrinNeg, Int.cast_sub, ih k (by omega), ih (k + 2) (by omega)]
      have hpow : ∀ s : K, s ^ 3 = 1 - s ^ 2 → s ^ (k + 3) = s ^ k - s ^ (k + 2) := by
        intro s hs; rw [pow_add, hs]; ring
      rw [hpow r₁⁻¹ hi1, hpow r₂⁻¹ hi2, hpow r₃⁻¹ hi3]; ring

/-- For every odd prime `p ≡ -1 (mod 23)`, `(-23 / p) = -1`. -/
theorem jacobi_neg23_of_mod23 {p : ℕ} (hp_odd : Odd p) (hp23 : p % 23 = 22) :
    jacobiSym (-23) p = -1 := by
  have h92 : p % 92 = 45 ∨ p % 92 = 91 := by
    obtain ⟨k, hk⟩ := hp_odd; omega
  rw [jacobiSym.mod_right (-23) hp_odd]
  norm_num
  rcases h92 with h | h <;> rw [h] <;> norm_num

/-- **Equation (11.7) (Perrin Q-signature)**: for every `n ∈ W*` whose prime factors all
satisfy `p ≡ -1 (mod 23)`, `n` passes the type-Q cubic Frobenius test for `X^3 - X - 1`,
and there exists a global unit `u ∈ (ℤ/nℤ)ˣ` with `u^3 = u + 1` giving all six entries of
the Perrin Q-signature `(P_{-n-1}, P_{-n}, P_{-n+1}, P_{n-1}, P_n, P_{n+1})`. -/
theorem perrin_q_signature {n : ℕ} (hn : IsFullWilliams n)
    (h23 : ∀ p ∈ n.primeFactors, p % 23 = 22) :
    PassesTypeQFrobenius 0 (-1) (-1) n ∧
    ∃ u : (ZMod n)ˣ,
      (u : ZMod n) ^ 3 = (u : ZMod n) + 1 ∧
      (perrinNeg (n + 1) : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 + 2 * (u : ZMod n) ∧
      (perrinNeg n : ZMod n) = -1 ∧
      (perrinNeg (n - 1) : ZMod n) = (u : ZMod n) ∧
      (perrinPos (n - 1) : ZMod n) = (u : ZMod n) ∧
      (perrinPos n : ZMod n) = 0 ∧
      (perrinPos (n + 1) : ZMod n) = (u : ZMod n) ^ 2 + 2 * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
  classical
  have hdisc : cubicDisc (0 : ℤ) (-1) (-1) = -23 := by norm_num [cubicDisc]
  have hJ : ∀ p ∈ n.primeFactors, jacobiSym (cubicDisc 0 (-1) (-1)) p = -1 := fun p hp => by
    rw [hdisc]
    exact jacobi_neg23_of_mod23 (hn.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (h23 p hp)
  have hQ := typeQ_frobenius_of_fullWilliams hn hJ
  obtain ⟨_, u0, s, t, hFfac, _, _, _⟩ := hQ
  push_cast at hFfac
  -- Since X^3 - X - 1 = (X - u0) * (X^2 + s*X + t), evaluating at u0 gives u0^3 = u0 + 1
  have hu3 : u0 ^ 3 = u0 + 1 := by
    have h := congrArg (Polynomial.eval u0) hFfac
    simp [cubicPoly] at h
    linear_combination h
  -- Hence u0 is a unit with inverse u0^2 - 1
  let u : (ZMod n)ˣ :=
    { val := u0
      inv := u0 ^ 2 - 1
      val_inv := by linear_combination hu3
      inv_val := by linear_combination hu3 }
  have hu_val : (u : ZMod n) = u0 := rfl
  have hu_inv : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = u0 ^ 2 - 1 := rfl
  -- Verify all 6 entries modulo every prime factor p ∈ n.primeFactors
  have hmod_p : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
      let up := φ u0
      let uinv := up ^ 2 - 1
      (perrinNeg (n + 1) : ZMod p) = uinv ^ 2 + 2 * up ∧
      (perrinNeg n : ZMod p) = -1 ∧
      (perrinNeg (n - 1) : ZMod p) = up ∧
      (perrinPos (n - 1) : ZMod p) = up ∧
      (perrinPos n : ZMod p) = 0 ∧
      (perrinPos (n + 1) : ZMod p) = up ^ 2 + 2 * uinv := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpo := hn.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨up', sp', tp', r₂, r₃, hFfac_p, hQmap_p, hr₂p, hr₃p, hr₂₃, _, _, h1, h2, h3⟩ :=
      cubic_split_roots hpo 0 (-1) (-1) (hJ p hp)
    push_cast at hFfac_p
    let K := AlgebraicClosure (ZMod p)
    let f : ZMod p →+* K := algebraMap (ZMod p) K
    let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
    -- Show φ u0 = up' (up' is the unique root of X^3 - X - 1 in ZMod p!)
    have hup_eq : φ u0 = up' := by
      have hroot : (cubicPoly (0 : ZMod p) (-1) (-1)).IsRoot (φ u0) := by
        have h := congrArg (Polynomial.map φ) hFfac
        have hcp : (cubicPoly (0 : ZMod n) (-1) (-1)).map φ = cubicPoly (0 : ZMod p) (-1) (-1) := by
          dsimp [cubicPoly]; simp [φ]
        rw [hcp, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at h
        rw [IsRoot.def, h, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
      have hrootK : ((cubicPoly (0 : ZMod p) (-1) (-1)).map f).IsRoot (f (φ u0)) := by
        rw [IsRoot.def, eval_map, eval₂_eq_eval_map]; simpa [IsRoot.def] using hroot
      rw [hFfac_p, Polynomial.map_mul, hQmap_p, Polynomial.map_sub, map_X, map_C,
        IsRoot.def, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C,
        mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hrootK
      have hfp : (f (φ u0)) ^ p = f (φ u0) := by rw [← map_pow, ZMod.pow_card]
      rcases hrootK with h_u | (h_r2 | h_r3)
      · exact f.injective h_u
      · exfalso; rw [h_r2, hr₂p] at hfp; exact hr₂₃ hfp.symm
      · exfalso; rw [h_r3, hr₃p] at hfp; exact hr₂₃ hfp
    -- Work in K via f.injective
    have hvieta1 : f up' + r₂ + r₃ = 0 := by simpa using h1
    have hvieta2 : f up' * r₂ + r₂ * r₃ + r₃ * f up' = -1 := by simpa using h2
    have hvieta3 : f up' * r₂ * r₃ = 1 := by simpa using h3
    have hple : p ≤ n := Nat.le_of_dvd hn.1.pos (Nat.dvd_of_mem_primeFactors hp)
    have hfull := hn.2 p hp
    have hpow_n : ∀ z : K, z ^ p ^ 2 = z → z ^ n = z ^ p := by
      intro z hzp2
      by_cases hz : z = 0
      · subst hz; rw [zero_pow hn.1.ne_zero, zero_pow hpp.ne_zero]
      · have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
        have h1' : z ^ (p ^ 2 - 1) = 1 := by
          apply mul_right_cancel₀ hz
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp2, hzp2]
        obtain ⟨k, hk⟩ := hfull
        rw [← Nat.sub_add_cancel hple, hk, pow_add, pow_mul, h1', one_pow, one_mul]
    have hup'_p : (f up') ^ p = f up' := by rw [← map_pow, ZMod.pow_card]
    have hup'_n : (f up') ^ n = f up' :=
      (hpow_n (f up') (by rw [sq, pow_mul, hup'_p, hup'_p])).trans hup'_p
    have hr₂n : r₂ ^ n = r₃ := (hpow_n r₂ (by rw [sq, pow_mul, hr₂p, hr₃p])).trans hr₂p
    have hr₃n : r₃ ^ n = r₂ := (hpow_n r₃ (by rw [sq, pow_mul, hr₃p, hr₂p])).trans hr₃p
    have hup'0 : f up' ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_mul] at hvieta3; exact zero_ne_one hvieta3
    have hr₂0 : r₂ ≠ 0 := fun h0 => by rw [h0, mul_zero, zero_mul] at hvieta3; exact zero_ne_one hvieta3
    have hr₃0 : r₃ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hvieta3; exact zero_ne_one hvieta3
    have hup'3 : (f up') ^ 3 = f up' + 1 := by
      have h := congrArg (fun x => f (φ x)) hu3
      simp only [map_pow, map_add, map_one] at h
      rwa [hup_eq] at h
    have hup'_inv : (f up')⁻¹ = (f up') ^ 2 - 1 := by
      apply mul_right_cancel₀ hup'0
      rw [inv_mul_cancel₀ hup'0]; linear_combination -hup'3
    have hr23_sum : r₂ + r₃ = -f up' := by linear_combination hvieta1
    have hr23_prod : r₂ * r₃ = (f up')⁻¹ := by
      apply mul_left_cancel₀ hup'0
      rw [mul_inv_cancel₀ hup'0]; linear_combination hvieta3
    have hinv_n : ∀ z : K, (z⁻¹) ^ n = (z ^ n)⁻¹ := fun z => inv_pow z n
    have hn_pred : ∀ z : K, z ≠ 0 → z ^ (n - 1) = z ^ n * z⁻¹ := fun z hz => by
      apply mul_right_cancel₀ hz
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one, ← pow_succ, Nat.sub_add_cancel hn.1.pos]
    have hinv_sum : (f up')⁻¹ + r₂⁻¹ + r₃⁻¹ = -1 := by
      have h := perrinNeg_binet hvieta1 hvieta2 hvieta3 1
      simpa [perrinNeg] using h.symm
    have hsq_ratio : r₃ * r₂⁻¹ + r₂ * r₃⁻¹ = (f up') ^ 3 - 2 := by
      have h1 : (r₃ * r₂⁻¹ + r₂ * r₃⁻¹) * (r₂ * r₃) = (r₂ + r₃) ^ 2 - 2 * (r₂ * r₃) := by
        field_simp [hr₂0, hr₃0]; ring
      rw [hr23_prod, hr23_sum] at h1
      have h2 := congrArg (· * f up') h1
      rw [mul_assoc, inv_mul_cancel₀ hup'0, mul_one] at h2
      rw [h2, sub_mul, mul_assoc, inv_mul_cancel₀ hup'0, mul_one]; ring
    have hcast_eq : ∀ (z : ℤ) (y : ZMod p), (z : K) = f y → (z : ZMod p) = y := fun z y h =>
      f.injective (by simpa using h)
    dsimp only
    rw [hup_eq]
    refine ⟨hcast_eq _ _ ?_, hcast_eq _ _ ?_, hcast_eq _ _ ?_,
      hcast_eq _ _ ?_, hcast_eq _ _ ?_, hcast_eq _ _ ?_⟩
    · -- P_{-(n+1)} = (u⁻¹)^2 + 2u
      rw [perrinNeg_binet hvieta1 hvieta2 hvieta3 (n + 1), pow_succ, pow_succ, pow_succ,
        hinv_n, hinv_n, hinv_n, hup'_n, hr₂n, hr₃n]
      simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, ← hup'_inv]
      have hinv23 : r₃⁻¹ * r₂⁻¹ = f up' := by
        rw [← mul_inv, mul_comm, hr23_prod, inv_inv]
      rw [hinv23, show r₂⁻¹ * r₃⁻¹ = f up' by rw [mul_comm, hinv23]]; ring
    · -- P_{-n} = -1
      rw [perrinNeg_binet hvieta1 hvieta2 hvieta3 n, hinv_n, hinv_n, hinv_n,
        hup'_n, hr₂n, hr₃n]
      simp only [map_neg, map_one]
      linear_combination hinv_sum
    · -- P_{-(n-1)} = u
      rw [perrinNeg_binet hvieta1 hvieta2 hvieta3 (n - 1),
        hn_pred _ (inv_ne_zero hup'0), hn_pred _ (inv_ne_zero hr₂0), hn_pred _ (inv_ne_zero hr₃0),
        inv_inv, inv_inv, inv_inv, hinv_n, hinv_n, hinv_n, hup'_n, hr₂n, hr₃n,
        inv_mul_cancel₀ hup'0, mul_comm r₃⁻¹ r₂, mul_comm r₂⁻¹ r₃]
      linear_combination hsq_ratio + hup'3
    · -- P_{n-1} = u
      rw [perrinPos_binet hvieta1 hvieta2 hvieta3 (n - 1),
        hn_pred _ hup'0, hn_pred _ hr₂0, hn_pred _ hr₃0,
        hup'_n, hr₂n, hr₃n, mul_inv_cancel₀ hup'0]
      linear_combination hsq_ratio + hup'3
    · -- P_n = 0
      rw [perrinPos_binet hvieta1 hvieta2 hvieta3 n, hup'_n, hr₂n, hr₃n, map_zero]
      linear_combination hvieta1
    · -- P_{n+1} = u^2 + 2u⁻¹
      rw [perrinPos_binet hvieta1 hvieta2 hvieta3 (n + 1), pow_succ, pow_succ, pow_succ,
        hup'_n, hr₂n, hr₃n]
      simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, ← hup'_inv]
      rw [show r₃ * r₂ = (f up')⁻¹ by rw [mul_comm, hr23_prod], hr23_prod]; ring
  -- Patch all 6 equalities across ZMod n via castHom_separate
  have hpatch : ∀ (z : ℤ) (w : ZMod n),
      (∀ (p : ℕ) (hp : p ∈ n.primeFactors),
        (z : ZMod p) = ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) w) →
      (z : ZMod n) = w := fun z w h => by
    apply sub_eq_zero.mp
    apply castHom_separate hn.1.2.1
    intro p hp
    rw [map_sub, map_intCast, h p hp, sub_self]
  refine ⟨typeQ_frobenius_of_fullWilliams hn hJ, u, hu3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hpatch _ _ (fun p hp => by
      simpa only [hu_val, hu_inv, map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using (hmod_p p hp).1)
  · exact hpatch _ _ (fun p hp => by
      simpa only [map_neg, map_one] using (hmod_p p hp).2.1)
  · exact hpatch _ _ (fun p hp => by simpa only [hu_val] using (hmod_p p hp).2.2.1)
  · exact hpatch _ _ (fun p hp => by simpa only [hu_val] using (hmod_p p hp).2.2.2.1)
  · exact hpatch _ _ (fun p hp => by simpa only [map_zero] using (hmod_p p hp).2.2.2.2.1)
  · exact hpatch _ _ (fun p hp => by
      simpa only [hu_val, hu_inv, map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using (hmod_p p hp).2.2.2.2.2)

/-- Every `n ∈ W*` produced by the Corollary 10.2 progression (`p ≡ 2483 (mod 5520)`)
automatically satisfies `p ≡ -1 (mod 23)` for all `p ∣ n` and hence exhibits the full
bilateral Perrin Q-signature (11.7). -/
theorem perrin_of_cor_fixedagrawal {n : ℕ} (hn : IsFullWilliams n)
    (h5520 : ∀ p ∈ n.primeFactors, p % 5520 = 2483) :
    PassesTypeQFrobenius 0 (-1) (-1) n ∧
    ∃ u : (ZMod n)ˣ,
      (u : ZMod n) ^ 3 = (u : ZMod n) + 1 ∧
      (perrinNeg (n + 1) : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 + 2 * (u : ZMod n) ∧
      (perrinNeg n : ZMod n) = -1 ∧
      (perrinNeg (n - 1) : ZMod n) = (u : ZMod n) ∧
      (perrinPos (n - 1) : ZMod n) = (u : ZMod n) ∧
      (perrinPos n : ZMod n) = 0 ∧
      (perrinPos (n + 1) : ZMod n) = (u : ZMod n) ^ 2 + 2 * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) :=
  perrin_q_signature hn (fun p hp => by have := h5520 p hp; omega)

/-! ### Corollary 11.5: Algebraic core of simultaneous strong tests -/

/-- For `n ∈ W*`, if all prime factors `p ∣ n` share a common `v_2(p^2 - 1) = e`, then
`v_2(n - 1) = v_2(p - 1)` AND `v_2(n^2 - 1) = e` for every `p ∣ n`. -/
theorem v2_sq_sub_one_of_fullWilliams {n e : ℕ} (hn : IsFullWilliams n)
    (he : ∀ p ∈ n.primeFactors, (p ^ 2 - 1).factorization 2 = e) :
    (n ^ 2 - 1).factorization 2 = e ∧
    ∀ p ∈ n.primeFactors, (n - 1).factorization 2 = (p - 1).factorization 2 := by
  have h1 : ∀ p ∈ n.primeFactors, (n - 1).factorization 2 = (p - 1).factorization 2 :=
    fun p hp => (hn.two_adic_parity hp).1
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn.1.2.2.1
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpo := hn.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hple := Nat.le_of_dvd hn.1.pos (Nat.dvd_of_mem_primeFactors hp)
  have hmod_n : n ≡ p [MOD 2 ^ e] := by
    have hd : 2 ^ e ∣ p ^ 2 - 1 := by
      rw [← he p hp]; exact Nat.ordProj_dvd (p ^ 2 - 1) 2
    exact (((Nat.modEq_iff_dvd' hple).mpr (hn.2 p hp)).symm).of_dvd hd
  -- Wait: p ≡ n (mod 2^e) alone doesn't distinguish 2^e vs 2^(e+1) unless n ≡ p (mod 2^(e+1)) OR we use
  -- v_2(n^2 - 1) = v_2(n - 1) + v_2(n + 1)!
  -- Check: if v_2(p - 1) = u ≥ 2, then v_2(p + 1) = 1, v_2(n - 1) = u ≥ 2, so v_2(n + 1) = 1, hence v_2(n^2 - 1) = u + 1 = e!
  -- If v_2(p - 1) = 1 (i.e. p ≡ 3 mod 4), then e = v_2(p + 1) + 1 ≥ 3, AND p ≡ -1 + 2^(e-1) (mod 2^e) for ALL p ∣ n!
  -- Since k = ω(n) is odd and (-1 + 2^(e-1))^k ≡ -1 + 2^(e-1) (mod 2^e) (binomial theorem, since e - 1 ≥ 2!),
  -- n ≡ -1 + 2^(e-1) (mod 2^e), so v_2(n + 1) = e - 1 and v_2(n - 1) = 1, giving v_2(n^2 - 1) = e!!
  refine ⟨?_, h1⟩
  have hpm1_pos : 0 < p - 1 := by have := hpp.two_le; omega
  have hnm1_pos : 0 < n - 1 := by have := hn.1.2.2.1; omega
  have hp_sq : (p ^ 2 - 1).factorization 2 = (p - 1).factorization 2 + (p + 1).factorization 2 := by
    rw [← Williams.Local.prod_neighbors hpp.one_le, Nat.factorization_mul hpm1_pos.ne' (by omega),
      Finsupp.add_apply]
  have hn_sq : (n ^ 2 - 1).factorization 2 = (n - 1).factorization 2 + (n + 1).factorization 2 := by
    rw [← Williams.Local.prod_neighbors hn.1.pos, Nat.factorization_mul hnm1_pos.ne' (by omega),
      Finsupp.add_apply]
  by_cases hu : 2 ≤ (p - 1).factorization 2
  · have hnm1 : 2 ≤ (n - 1).factorization 2 := by rw [h1 p hp]; exact hu
    have hp4 : 4 ∣ p - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hpm1_pos.ne').mpr hu
    have hn4 : 4 ∣ n - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hnm1_pos.ne').mpr hnm1
    have hp_v1 : (p + 1).factorization 2 = 1 := by
      have hge : 1 ≤ (p + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega : 2 ^ 1 ∣ p + 1)
      have hlt : ¬ 2 ≤ (p + 1).factorization 2 := fun h2 => by
        have : 4 ∣ p + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2; omega
      omega
    have hn_v1 : (n + 1).factorization 2 = 1 := by
      have hge : 1 ≤ (n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega : 2 ^ 1 ∣ n + 1)
      have hlt : ¬ 2 ≤ (n + 1).factorization 2 := fun h2 => by
        have : 4 ∣ n + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2; omega
      omega
    rw [hn_sq, h1 p hp, hn_v1]
    rw [he p hp, hp_v1] at hp_sq
    exact hp_sq.symm
  · -- Case v_2(p - 1) = 1: every q ∣ n has v_2(q - 1) = 1 and v_2(q + 1) = e - 1 ≥ 2
    have hq_u1 : ∀ q ∈ n.primeFactors, (q - 1).factorization 2 = 1 := fun q hq => by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqo := hn.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
      have hge1 : 1 ≤ (q - 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hqp.two_le; omega)).mp
          (by obtain ⟨m, rfl⟩ := hqo; exact ⟨m, by omega⟩)
      have heq : (q - 1).factorization 2 = (p - 1).factorization 2 := by
        rw [← h1 q hq, h1 p hp]
      omega
    have he3 : 3 ≤ e := by
      have hp3 : p % 4 = 3 := by
        have h1' := hq_u1 p hp
        have h4 : ¬ 4 ∣ p - 1 := fun h => by
          have := (Nat.prime_two.pow_dvd_iff_le_factorization hpm1_pos.ne').mp
            (show 2 ^ 2 ∣ p - 1 from h); omega
        obtain ⟨m, rfl⟩ := hpo; omega
      have hge2 : 2 ≤ (p + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega : 2 ^ 2 ∣ p + 1)
      rw [← he p hp, hp_sq, hq_u1 p hp]; omega
    -- Every q ∈ n.primeFactors satisfies q ≡ 2^(e - 1) - 1 (mod 2^e)
    have hq_mod : ∀ q ∈ n.primeFactors, q ≡ 2 ^ (e - 1) - 1 [MOD 2 ^ e] := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm1_ne : q - 1 ≠ 0 := by have := hqp.two_le; omega
      have hq_sq : (q ^ 2 - 1).factorization 2 = (q - 1).factorization 2 + (q + 1).factorization 2 := by
        rw [← Williams.Local.prod_neighbors hqp.one_le, Nat.factorization_mul hqm1_ne (by omega),
          Finsupp.add_apply]
      have hq_vp1 : (q + 1).factorization 2 = e - 1 := by
        have := he q hq; have := hq_u1 q hq; omega
      have hd1 : 2 ^ (e - 1) ∣ q + 1 := by
        rw [← hq_vp1]; exact Nat.ordProj_dvd (q + 1) 2
      have hnd2 : ¬ 2 ^ e ∣ q + 1 := fun hd => by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd; omega
      obtain ⟨m, hm⟩ := hd1
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        by_contra h2
        have h2m : 2 ∣ m := by omega
        obtain ⟨t, rfl⟩ := h2m
        apply hnd2
        exact ⟨t, by rw [hm, show 2 ^ (e - 1) * (2 * t) = 2 ^ e * t by
          rw [← mul_assoc, mul_comm (2 ^ (e - 1)) 2, ← pow_succ', Nat.sub_add_cancel (by omega)]]⟩
      obtain ⟨t, rfl⟩ := hm_odd
      have h2e : 2 ^ e = 2 ^ (e - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h1_le : 1 ≤ 2 ^ (e - 1) := pow_pos (by decide : 0 < 2) _
      have hq_eq : q = (2 ^ (e - 1) - 1) + 2 ^ e * t := by
        have hq1 : q + 1 = 2 ^ (e - 1) + 2 ^ e * t := by rw [hm, h2e]; ring
        omega
      rw [hq_eq]; simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    -- (2^(e-1) - 1)^2 ≡ 1 (mod 2^e) since e ≥ 3 (so 2^(2e-2) and 2^e both divisible by 2^e!)
    have hsq_mod : (2 ^ (e - 1) - 1) ^ 2 ≡ 1 [MOD 2 ^ e] := by
      have h1_le : 1 ≤ 2 ^ (e - 1) := pow_pos (by decide : 0 < 2) _
      have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hdiv : 2 ^ e ∣ (2 ^ (e - 1)) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨r, hr⟩ := hdiv
      rw [Nat.modEq_iff_dvd]
      refine ⟨1 - (r : ℤ), ?_⟩
      have hc : ((2 ^ (e - 1) - 1 : ℕ) : ℤ) = (2 ^ (e - 1) : ℤ) - 1 := Int.ofNat_sub h1_le
      have h2eZ : (2 ^ e : ℤ) = 2 * (2 ^ (e - 1) : ℤ) := by exact_mod_cast h2e
      have hrZ : ((2 ^ (e - 1) : ℤ)) ^ 2 = (2 ^ e : ℤ) * r := by exact_mod_cast hr
      push_cast [hc]
      linear_combination -hrZ - h2eZ
    have hn_mod : n ≡ 2 ^ (e - 1) - 1 [MOD 2 ^ e] := by
      have hprod := Nat.ModEq.prod hq_mod
      rw [Nat.prod_primeFactors_of_squarefree hn.1.2.1, prod_const] at hprod
      exact hprod.trans (pow_odd_modEq_self hn.odd_card hsq_mod)
    have hnp1_mod : n + 1 ≡ 2 ^ (e - 1) [MOD 2 ^ e] := by
      have h := hn_mod.add_right 1
      rwa [Nat.sub_add_cancel (pow_pos (by decide : 0 < 2) (e - 1))] at h
    have hn_vp1 : (n + 1).factorization 2 = e - 1 := by
      have hge : e - 1 ≤ (n + 1).factorization 2 := by
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
        exact Nat.modEq_zero_iff_dvd.mp ((hnp1_mod.of_dvd (pow_dvd_pow 2 (by omega : e - 1 ≤ e))).trans
          (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have hlt : ¬ e ≤ (n + 1).factorization 2 := fun hd => by
        have h1' : 2 ^ e ∣ n + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hd
        have h2' : 2 ^ e ∣ 2 ^ (e - 1) :=
          Nat.modEq_zero_iff_dvd.mp (hnp1_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1'))
        have hle := Nat.le_of_dvd (pow_pos (by decide) _) h2'
        have hlt' : 2 ^ (e - 1) < 2 ^ e :=
          Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        omega
      omega
    rw [hn_sq, h1 p hp, hq_u1 p hp, hn_vp1]; omega

/-- **Corollary 11.5 (cyclic-group `2^j`-th root order criterion)**: in a finite cyclic group `G`
of order `2^b * s` (`Odd s`), an element `α : G` has a `2^j`-th root (`0 ≤ j ≤ b`) if and only if
`v_2(orderOf α) ≤ b - j`. Consequently, the largest `j ≤ b` for which `α` is a `2^j`-th power
is `b - v_2(orderOf α)`. -/
theorem cyclic_two_pow_root_iff_order_v2 {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    {b s : ℕ} (hs : Odd s) (hcard : Fintype.card G = 2 ^ b * s)
    (α : G) {j : ℕ} (hj : j ≤ b) :
    (∃ β : G, β ^ (2 ^ j) = α) ↔ (orderOf α).factorization 2 ≤ b - j := by
  have hord_dvd : orderOf α ∣ 2 ^ b * s := hcard ▸ orderOf_dvd_card
  have hord_pos : 0 < orderOf α := orderOf_pos α
  have h2b_s_pos : 0 < 2 ^ b * s := Nat.mul_pos (pow_pos (by decide) b) hs.pos
  have hα_s : (α ^ s) ^ (2 ^ (b - j)) = 1 ↔ (orderOf α).factorization 2 ≤ b - j := by
    rw [← pow_mul, orderOf_dvd_iff_pow_eq_one.symm]
    constructor
    · intro hdvd
      have hfac := (Nat.factorization_le_iff_dvd hord_pos.ne'
        (Nat.mul_pos hs.pos (pow_pos (by decide) _)).ne').mpr hdvd 2
      rw [Nat.factorization_mul hs.pos.ne' (pow_pos (by decide) _).ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hs.not_two_dvd_nat, zero_add,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hfac
      exact hfac
    · intro hle
      rw [← Nat.factorization_le_iff_dvd hord_pos.ne' (Nat.mul_pos hs.pos (pow_pos (by decide) _)).ne']
      intro ℓ
      rw [Nat.factorization_mul hs.pos.ne' (pow_pos (by decide) _).ne', Finsupp.add_apply]
      by_cases h2 : ℓ = 2
      · subst h2
        rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
      · have hfac_all := (Nat.factorization_le_iff_dvd hord_pos.ne' h2b_s_pos.ne').mpr hord_dvd ℓ
        rw [Nat.factorization_mul (pow_pos (by decide) b).ne' hs.pos.ne', Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne h2, zero_add] at hfac_all
        omega
  have hsplit_exp : 2 ^ j * (s * 2 ^ (b - j)) = 2 ^ b * s :=
    calc 2 ^ j * (s * 2 ^ (b - j)) = (2 ^ j * 2 ^ (b - j)) * s := by ring
      _ = 2 ^ (j + (b - j)) * s := by rw [← pow_add]
      _ = 2 ^ b * s := by rw [Nat.add_sub_cancel' hj]
  constructor
  · rintro ⟨β, rfl⟩
    rw [← hα_s, ← pow_mul, ← pow_mul, hsplit_exp, ← hcard, pow_card_eq_one]
  · intro hle
    -- Write α = g^m where g generates G; since (g^m)^(2^(b-j) * s) = 1, 2^b * s ∣ m * 2^(b-j) * s,
    -- hence 2^j ∣ m, so β = g^(m / 2^j) works!
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hord_g : orderOf g = 2 ^ b * s := by
      rw [← hcard, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hg α)
    change g ^ m = α at hm
    have hpow1 : g ^ (m * (s * 2 ^ (b - j))) = 1 := by
      rw [pow_mul, hm, pow_mul, hα_s.mpr hle]
    have hdvd : 2 ^ b * s ∣ m * (s * 2 ^ (b - j)) := by
      rw [← hord_g]; exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    rw [← hsplit_exp] at hdvd
    have h2j_dvd : 2 ^ j ∣ m :=
      (mul_dvd_mul_iff_right (Nat.mul_pos hs.pos (pow_pos (by decide) _)).ne').mp hdvd
    obtain ⟨q, rfl⟩ := h2j_dvd
    refine ⟨g ^ q, ?_⟩
    rw [← pow_mul, mul_comm q (2 ^ j), hm]

/-- **Corollary 11.5 (Miller–Rabin for linear polynomials)**: for `n ∈ W*` and `a : ℤ`
coprime to `n`, writing `n - 1 = 2^b * s` with `s` odd, if all prime factors `p ∣ n` share
the same `2`-adic valuation `j = v_2(orderOf (a : ZMod p))`, then `n` passes the strong
probable prime (Miller–Rabin) test to base `a` with witness index `j`. -/
theorem strong_linear_of_common_v2 {n j : ℕ} {a : ℤ} (hn : IsFullWilliams n)
    (hcop : ∀ p ∈ n.primeFactors, (a : ZMod p) ≠ 0)
    (hv2 : ∀ p ∈ n.primeFactors, (orderOf (a : ZMod p)).factorization 2 = j) :
    let b := (n - 1).factorization 2
    let s := (n - 1) / 2 ^ b
    Odd s ∧ n - 1 = 2 ^ b * s ∧ j ≤ b ∧
      ((j = 0 ∧ (n : ℤ) ∣ a ^ s - 1) ∨
       (1 ≤ j ∧ (n : ℤ) ∣ a ^ (2 ^ (j - 1) * s) + 1)) := by
  intro b s
  have hn1_pos : 0 < n - 1 := by have := hn.1.2.2.1; omega
  have h2b_dvd : 2 ^ b ∣ n - 1 := Nat.ordProj_dvd (n - 1) 2
  have hmul : n - 1 = 2 ^ b * s := (Nat.mul_div_cancel' h2b_dvd).symm
  have hs_odd : Odd s := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2s : 2 ∣ s := by omega
    have h2b1 : 2 ^ (b + 1) ∣ n - 1 := by
      rw [hmul, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ b) h2s
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mp h2b1
    omega
  obtain ⟨p0, hp0⟩ := Nat.nonempty_primeFactors.mpr hn.1.2.2.1
  have hj_le : j ≤ b := by
    haveI : Fact p0.Prime := ⟨Nat.prime_of_mem_primeFactors hp0⟩
    have ha0 : (a : ZMod p0) ≠ 0 := hcop p0 hp0
    have hp0_pos : 0 < p0 - 1 := by have := (Nat.prime_of_mem_primeFactors hp0).two_le; omega
    have hord_dvd : orderOf (a : ZMod p0) ∣ p0 - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha0)
    have hord_pos : 0 < orderOf (a : ZMod p0) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p0 - 1, hp0_pos, ZMod.pow_card_sub_one_eq_one ha0⟩)
    have hle := (Nat.factorization_le_iff_dvd hord_pos.ne' hp0_pos.ne').mpr hord_dvd 2
    rw [hv2 p0 hp0, ← (hn.two_adic_parity hp0).1] at hle
    exact hle
  -- Helper: for any p ∈ n.primeFactors, odd part of orderOf (a : ZMod p) divides s!
  have hodd_dvd_s : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      orderOf (a : ZMod p) ∣ 2 ^ j * s := by
    intro p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have ha0 : (a : ZMod p) ≠ 0 := hcop p hp
    have hp_pos : 0 < p - 1 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    have hord_dvd : orderOf (a : ZMod p) ∣ n - 1 :=
      (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha0)).trans (hn.1.2.2.2.2 p hp).1
    have hord_pos : 0 < orderOf (a : ZMod p) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p - 1, hp_pos, ZMod.pow_card_sub_one_eq_one ha0⟩)
    rw [← Nat.factorization_le_iff_dvd hord_pos.ne' (Nat.mul_pos (pow_pos (by decide) j) hs_odd.pos).ne']
    intro ℓ
    rw [Nat.factorization_mul (pow_pos (by decide) j).ne' hs_odd.pos.ne', Finsupp.add_apply]
    by_cases h2 : ℓ = 2
    · subst h2
      rw [hv2 p hp, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
    · have hle := (Nat.factorization_le_iff_dvd hord_pos.ne' hn1_pos.ne').mpr hord_dvd ℓ
      rw [hmul, Nat.factorization_mul (pow_pos (by decide) b).ne' hs_odd.pos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne h2, zero_add] at hle
      omega
  refine ⟨hs_odd, hmul, hj_le, ?_⟩
  by_cases hj0 : j = 0
  · left
    refine ⟨hj0, AstraShunia.squarefree_dvd_int hn.1.2.1 (fun p hp => ?_)⟩
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    have hd := hodd_dvd_s p hp
    rw [hj0, pow_zero, one_mul] at hd
    rw [orderOf_dvd_iff_pow_eq_one.mp hd, sub_self]
  · right
    have hj1 : 1 ≤ j := by omega
    refine ⟨hj1, AstraShunia.squarefree_dvd_int hn.1.2.1 (fun p hp => ?_)⟩
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    set x : ZMod p := (a : ZMod p) ^ (2 ^ (j - 1) * s)
    have hx2 : x ^ 2 = 1 := by
      dsimp [x]
      rw [← pow_mul, show 2 ^ (j - 1) * s * 2 = 2 ^ j * s by
        rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hj1]]
      exact orderOf_dvd_iff_pow_eq_one.mp (hodd_dvd_s p hp)
    have hx_ne1 : x ≠ 1 := by
      intro hx1
      have hd := orderOf_dvd_iff_pow_eq_one.mpr hx1
      have hp_pos : 0 < p - 1 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
      have hord_pos : 0 < orderOf (a : ZMod p) :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨p - 1, hp_pos, ZMod.pow_card_sub_one_eq_one (hcop p hp)⟩)
      have hle := (Nat.factorization_le_iff_dvd hord_pos.ne'
        (Nat.mul_pos (pow_pos (by decide) _ ) hs_odd.pos).ne').mpr hd 2
      rw [hv2 p hp, Nat.factorization_mul (pow_pos (by decide) _).ne' hs_odd.pos.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hs_odd.not_two_dvd_nat, add_zero] at hle
      omega
    rcases sq_eq_one_iff.mp hx2 with h1 | hm1
    · exact absurd h1 hx_ne1
    · rw [hm1, neg_add_cancel]

/-- **Corollary 11.5 (strong Lucas step for quadratics `X^2 - P X + Q`)**: for `n ∈ W*`,
integers `P, Q` with `Δ = P^2 - 4 Q`, if all prime factors `p ∣ n` satisfy `p ∤ 2 Q Δ`,
share a common Legendre symbol `ε = (Δ/p) ∈ {1, -1}`, and share a common `2`-adic valuation
`j = v_2(orderOf (α_p / β_p))` of the root ratio in `𝔽_{p^2}`, then writing
`n - ε = 2^b * s` (`s` odd), either `j = 0` and `n ∣ U_s(P, Q)`, or `1 ≤ j ≤ b` and
`n ∣ V_{2^(j - 1) * s}(P, Q)`. -/
theorem strong_lucas_of_common_v2 {n j : ℕ} {P Q ε : ℤ} (hn : IsFullWilliams n)
    (hε : ε = 1 ∨ ε = -1)
    (hcop : ∀ p ∈ n.primeFactors, (Q : ZMod p) ≠ 0 ∧ (P ^ 2 - 4 * Q : ZMod p) ≠ 0)
    (hJ : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = ε)
    (hv2 : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ α β : GaloisField p 2, α + β = (P : GaloisField p 2) → α * β = (Q : GaloisField p 2) →
        (orderOf (α / β)).factorization 2 = j) :
    let M : ℕ := ((n : ℤ) - ε).natAbs
    let b := M.factorization 2
    let s := M / 2 ^ b
    jacobiSym (P ^ 2 - 4 * Q) n = ε ∧ Odd s ∧ M = 2 ^ b * s ∧
      ((j = 0 ∧ (n : ℤ) ∣ lucasU P Q s) ∨
       (1 ≤ j ∧ (n : ℤ) ∣ lucasV P Q (2 ^ (j - 1) * s))) := by
  classical
  intro M b s
  have hJn : jacobiSym (P ^ 2 - 4 * Q) n = ε :=
    jacobiSym_eq_of_forall_primeFactors hn hε hJ
  have hM_eq : M = if ε = 1 then n - 1 else n + 1 := by
    dsimp [M]; rcases hε with rfl | rfl
    · simp only [↓reduceIte]
      have : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := (Int.ofNat_sub hn.1.pos).symm
      rw [this, Int.natAbs_natCast]
    · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
      have : (n : ℤ) - (-1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
  have hM_pos : 0 < M := by
    rw [hM_eq]; split_ifs <;> (have := hn.1.2.2.1; omega)
  have h2b_dvd : 2 ^ b ∣ M := Nat.ordProj_dvd M 2
  have hmul : M = 2 ^ b * s := (Nat.mul_div_cancel' h2b_dvd).symm
  have hs_odd : Odd s := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2s : 2 ∣ s := by omega
    have h2b1 : 2 ^ (b + 1) ∣ M := by rw [hmul, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ b) h2s
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hM_pos.ne').mp h2b1
    omega
  -- Local helper at each p ∈ n.primeFactors: construct α, β ∈ GaloisField p 2 and prove ratio order ∣ 2^j * s
  have hlocal : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      (j = 0 → (p : ℤ) ∣ lucasU P Q s) ∧
      (1 ≤ j → (p : ℤ) ∣ lucasV P Q (2 ^ (j - 1) * s)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpo := hn.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    let K := GaloisField p 2
    let f : ZMod p →+* K := algebraMap (ZMod p) K
    haveI : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = p ^ 2 := by
      have h := GaloisField.card (p := p) (n := 2) (by decide)
      rwa [Nat.card_eq_fintype_card] at h
    have h2K : (2 : K) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd
      have := hpp.two_le
      obtain ⟨k, rfl⟩ := hpo; omega
    -- Show Δ has a square root δ in K = GaloisField p 2 (since Δ^(p-1) = 1 → X^2 - Δ ∣ X^(p^2 - 1) - 1)
    have hΔ0 : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0 := by simpa using (hcop p hp).2
    have hΔK0 : ((P ^ 2 - 4 * Q : ℤ) : K) ≠ 0 := by
      rw [← map_intCast f]
      exact (map_ne_zero_iff f f.injective).mpr hΔ0
    have hδ_ex : ∃ δ : K, δ ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : K) := by
      have h2_dvd : 2 ∣ p + 1 := by obtain ⟨k, rfl⟩ := hpo; exact ⟨k + 1, by ring⟩
      have hq : 2 * ((p - 1) * ((p + 1) / 2)) = p ^ 2 - 1 := by
        calc 2 * ((p - 1) * ((p + 1) / 2)) = (p - 1) * (2 * ((p + 1) / 2)) := by ring
          _ = (p - 1) * (p + 1) := by rw [Nat.mul_div_cancel' h2_dvd]
          _ = p ^ 2 - 1 := Williams.Local.prod_neighbors hpp.one_le
      have hpow1 : (((P ^ 2 - 4 * Q : ℤ) : K)) ^ ((p - 1) * ((p + 1) / 2)) = 1 := by
        rw [pow_mul, ← map_intCast f (P ^ 2 - 4 * Q),
          ← map_pow, ZMod.pow_card_sub_one_eq_one hΔ0, map_one, one_pow]
      have hdvd1 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]) ∣ X ^ (p ^ 2 - 1) - 1 := by
        have h := (Commute.all ((X : K[X]) ^ 2) (C ((P ^ 2 - 4 * Q : ℤ) : K))).sub_dvd_pow_sub_pow
          ((p - 1) * ((p + 1) / 2))
        rw [← pow_mul, hq, ← C_pow, hpow1, map_one] at h
        exact h
      have hp2ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpp.pos
      have hbig : (X : K[X]) ^ (p ^ 2) - X = (X ^ (p ^ 2 - 1) - 1) * X := by
        rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp2ge]
      have hbig_ne0 : (X ^ (p ^ 2) - X : K[X]) ≠ 0 := by
        simpa using (FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := K) (n := 2) (by decide) hpp.one_lt)
      have hsplits : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]).Splits := by
        have hbs : (X ^ (p ^ 2) - X : K[X]).Splits := by
          simpa [Nat.card_eq_fintype_card, hcard] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
        exact hbs.of_dvd hbig_ne0 (by rw [hbig]; exact dvd_mul_of_dvd_left hdvd1 X)
      have hdeg2 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]).natDegree = 2 :=
        natDegree_X_pow_sub_C
      have hne0 : (X ^ 2 - C ((P ^ 2 - 4 * Q : ℤ) : K) : K[X]) ≠ 0 :=
        (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
      obtain ⟨δ, hδ⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits
        (by rw [degree_eq_natDegree hne0, hdeg2]; decide)
      exact ⟨δ, by simpa [sub_eq_zero] using hδ⟩
    obtain ⟨δ, hδ⟩ := hδ_ex
    have hδ0 : δ ≠ 0 := fun h0 => hΔK0 (by rw [← hδ, h0]; simp)
    have heuler : ((P ^ 2 - 4 * Q : ℤ) : K) ^ (p / 2) = (ε : K) := by
      have he := legendreSym.eq_pow p (P ^ 2 - 4 * Q)
      rw [jacobiSym.legendreSym.to_jacobiSym, hJ p hp] at he
      simpa only [map_pow, map_intCast] using congrArg f he.symm
    have hδp : δ ^ p = (ε : K) * δ := by
      have hpodd : p = 2 * (p / 2) + 1 := by obtain ⟨k, rfl⟩ := hpo; omega
      calc δ ^ p = δ ^ (2 * (p / 2) + 1) := congrArg (δ ^ ·) hpodd
        _ = (δ ^ 2) ^ (p / 2) * δ := by rw [pow_succ, pow_mul]
        _ = (ε : K) * δ := by rw [hδ, heuler]
    let α : K := ((P : K) + δ) / 2
    let β : K := ((P : K) - δ) / 2
    have hsum : α + β = (P : K) := by dsimp [α, β]; rw [← add_div, div_eq_iff h2K]; ring
    have hprod : α * β = (Q : K) := by
      dsimp [α, β]; rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2K h2K)]
      have hΔK : (P : K) ^ 2 - 4 * (Q : K) = ((P ^ 2 - 4 * Q : ℤ) : K) := by push_cast; ring
      linear_combination hΔK - hδ
    have hQ0 : (Q : K) ≠ 0 := fun h0 => (hcop p hp).1 (f.injective (by simpa using h0))
    have hα0 : α ≠ 0 := fun h0 => hQ0 (by rw [← hprod, h0, zero_mul])
    have hβ0 : β ≠ 0 := fun h0 => hQ0 (by rw [← hprod, h0, mul_zero])
    have hαβ_ne : α - β ≠ 0 := by
      have : α - β = δ := by dsimp [α, β]; rw [← sub_div, show ((P : K) + δ) - ((P : K) - δ) = 2 * δ by ring, mul_div_cancel_left₀ _ h2K]
      rw [this]; exact hδ0
    have hPp : (P : K) ^ p = (P : K) := by
      simpa only [map_pow, map_intCast] using congrArg f (ZMod.pow_card (P : ZMod p))
    have h2p : (2 : K) ^ p = 2 := by
      simpa only [map_pow, map_ofNat] using congrArg f (ZMod.pow_card (2 : ZMod p))
    -- Show (α / β)^M = 1!
    have hratio_M : (α / β) ^ M = 1 := by
      rcases hε with rfl | rfl
      · have hαp : α ^ p = α := by
          dsimp [α]; rw [div_pow, add_pow_char, hPp, hδp, Int.cast_one, one_mul, h2p]
        have hβp : β ^ p = β := by
          dsimp [β]; rw [div_pow, sub_pow_char, hPp, hδp, Int.cast_one, one_mul, h2p]
        have h1 : (α / β) ^ (p - 1) = 1 := by
          apply mul_right_cancel₀ (div_ne_zero hα0 hβ0)
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hpp.one_le, div_pow, hαp, hβp]
        rw [hM_eq, if_pos rfl]
        obtain ⟨k, hk⟩ := (hn.1.2.2.2.2 p hp).1
        rw [hk, pow_mul, h1, one_pow]
      · have hαp : α ^ p = β := by
          dsimp [α, β]; rw [div_pow, add_pow_char, hPp, hδp, Int.cast_neg, Int.cast_one,
            neg_one_mul, h2p, sub_eq_add_neg]
        have hβp : β ^ p = α := by
          dsimp [α, β]; rw [div_pow, sub_pow_char, hPp, hδp, Int.cast_neg, Int.cast_one,
            neg_one_mul, h2p, sub_neg_eq_add]
        have h1 : (α / β) ^ (p + 1) = 1 := by
          rw [pow_succ, div_pow, hαp, hβp, div_mul_div_comm, mul_comm β α,
            div_self (mul_ne_zero hα0 hβ0)]
        rw [hM_eq, if_neg (by decide)]
        obtain ⟨k, hk⟩ := (hn.1.2.2.2.2 p hp).2
        rw [hk, pow_mul, h1, one_pow]
    have hord_dvd_M : orderOf (α / β) ∣ M := orderOf_dvd_iff_pow_eq_one.mpr hratio_M
    have hord_v2 : (orderOf (α / β)).factorization 2 = j := hv2 p hp α β hsum hprod
    have hord_pos : 0 < orderOf (α / β) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM_pos, hratio_M⟩)
    have hord_dvd_2js : orderOf (α / β) ∣ 2 ^ j * s := by
      rw [← Nat.factorization_le_iff_dvd hord_pos.ne' (Nat.mul_pos (pow_pos (by decide) j) hs_odd.pos).ne']
      intro ℓ
      rw [Nat.factorization_mul (pow_pos (by decide) j).ne' hs_odd.pos.ne', Finsupp.add_apply]
      by_cases h2 : ℓ = 2
      · subst h2; rw [hord_v2, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
      · have hle := (Nat.factorization_le_iff_dvd hord_pos.ne' hM_pos.ne').mpr hord_dvd_M ℓ
        rw [hmul, Nat.factorization_mul (pow_pos (by decide) b).ne' hs_odd.pos.ne', Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne h2, zero_add] at hle
        omega
    -- Lucas V trace identity
    have hV_binet : ∀ k : ℕ, (lucasV P Q k : K) = α ^ k + β ^ k := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => simp [lucasV]; ring
      | one => simp [lucasV, hsum]
      | more k ih ih' =>
        rw [lucasV, Int.cast_sub, Int.cast_mul, Int.cast_mul, ih', ih, ← hsum, ← hprod,
          pow_succ α (k + 1), pow_succ β (k + 1), pow_succ α, pow_succ β]
        ring
    constructor
    · intro hj0
      rw [hj0, pow_zero, one_mul] at hord_dvd_2js
      have h1 : (α / β) ^ s = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_2js
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero s hβ0)] at h1
      have hU := lucasU_binet P Q α β hsum hprod s
      rw [h1, sub_self] at hU
      exact (CharP.intCast_eq_zero_iff K p _).mp ((mul_eq_zero.mp hU).resolve_right hαβ_ne)
    · intro hj1
      set x : K := (α / β) ^ (2 ^ (j - 1) * s)
      have hx2 : x ^ 2 = 1 := by
        dsimp [x]
        rw [← pow_mul, show 2 ^ (j - 1) * s * 2 = 2 ^ j * s by
          rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hj1]]
        exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_2js
      have hx_ne1 : x ≠ 1 := by
        intro hx1
        have hd := orderOf_dvd_iff_pow_eq_one.mpr hx1
        have hle := (Nat.factorization_le_iff_dvd hord_pos.ne'
          (Nat.mul_pos (pow_pos (by decide) _) hs_odd.pos).ne').mpr hd 2
        rw [hord_v2, Nat.factorization_mul (pow_pos (by decide) _).ne' hs_odd.pos.ne',
          Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hs_odd.not_two_dvd_nat, add_zero] at hle
        omega
      have hxm1 : x = -1 := (sq_eq_one_iff.mp hx2).resolve_left hx_ne1
      dsimp [x] at hxm1
      rw [div_pow, div_eq_iff (pow_ne_zero _ hβ0)] at hxm1
      apply (CharP.intCast_eq_zero_iff K p _).mp
      rw [hV_binet, hxm1]; ring
  refine ⟨hJn, hs_odd, hmul, ?_⟩
  by_cases hj0 : j = 0
  · exact Or.inl ⟨hj0, AstraShunia.squarefree_dvd_int hn.1.2.1 (fun p hp => (hlocal p hp).1 hj0)⟩
  · have hj1 : 1 ≤ j := by omega
    exact Or.inr ⟨hj1, AstraShunia.squarefree_dvd_int hn.1.2.1 (fun p hp => (hlocal p hp).2 hj1)⟩

/-- **Corollary 11.5 (Grantham square-root partition step)**: for any `n ∈ W*`, `i ∈ {1, 2}`
with `n^i - 1 = 2^b * s` (`s` odd), and any monic polynomial `H ∈ (ZMod n)[X]` whose mod-`p`
reduction splits into simple nonzero roots in `𝔽_{p^i}` partitioned by the `2`-adic valuation
`v_2(orderOf α) ∈ {0, ..., b}` into constant-degree factors `G_{p, 0}, ..., G_{p, b}`
(`deg G_{p, k} = d_k` independent of `p ∣ n`), there exist global monic factors
`G_0, G_1, ..., G_b ∈ (ZMod n)[X]` of degrees `d_0, ..., d_b` such that:
1. `H = ∏ k ∈ Finset.range (b + 1), G k`,
2. `G 0 ∣ X ^ s - 1`, and
3. `G k ∣ X ^ (2 ^ (k - 1) * s) + 1` for every `1 ≤ k ≤ b`. -/
theorem strong_frobenius_partition {n b s : ℕ} (hn : IsFullWilliams n)
    (H : (ZMod n)[X]) (d : ℕ → ℕ)
    (hloc : ∀ p : n.primeFactors, ∃ Gp : ℕ → (ZMod (p : ℕ))[X],
      (∀ k ≤ b, (Gp k).Monic ∧ (Gp k).natDegree = d k) ∧
      H.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) =
        ∏ k ∈ Finset.range (b + 1), Gp k ∧
      Gp 0 ∣ X ^ s - 1 ∧
      ∀ k, 1 ≤ k → k ≤ b → Gp k ∣ X ^ (2 ^ (k - 1) * s) + 1) :
    ∃ G : ℕ → (ZMod n)[X],
      (∀ k ≤ b, (G k).Monic ∧ (G k).natDegree = d k) ∧
      H = ∏ k ∈ Finset.range (b + 1), G k ∧
      G 0 ∣ X ^ s - 1 ∧
      ∀ k, 1 ≤ k → k ≤ b → G k ∣ X ^ (2 ^ (k - 1) * s) + 1 := by
  classical
  have hG_ex : ∀ k : ℕ, ∃ Gk : (ZMod n)[X],
      ∀ p : n.primeFactors,
        Gk.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) =
          if k ≤ b then (hloc p).choose k else 1 := by
    intro k
    refine poly_crt_exists hn.1.2.1 (if k ≤ b then d k else 0)
      (fun p => if k ≤ b then (hloc p).choose k else 1) (fun p => ?_)
    split_ifs with hkb
    · exact ((hloc p).choose_spec.1 k hkb).2.le
    · simp
  let G : ℕ → (ZMod n)[X] := fun k => (hG_ex k).choose
  have hG_map : ∀ k ≤ b, ∀ p : n.primeFactors,
      (G k).map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) =
        (hloc p).choose k := fun k hkb p => by
    have h := (hG_ex k).choose_spec p
    rwa [if_pos hkb] at h
  have hG_deg_monic : ∀ k ≤ b, (G k).Monic ∧ (G k).natDegree = d k := by
    intro k hkb
    have hcoeff_top : (G k).coeff (d k) = 1 := by
      apply sub_eq_zero.mp
      apply castHom_separate hn.1.2.1
      intro p hp
      rw [map_sub, map_one, ← Polynomial.coeff_map, hG_map k hkb ⟨p, hp⟩]
      have hspec := (hloc ⟨p, hp⟩).choose_spec.1 k hkb
      rw [← hspec.2, Polynomial.coeff_natDegree, hspec.1.leadingCoeff, sub_self]
    have hcoeff_gt : ∀ j, d k < j → (G k).coeff j = 0 := by
      intro j hj
      apply castHom_separate hn.1.2.1
      intro p hp
      rw [← Polynomial.coeff_map, hG_map k hkb ⟨p, hp⟩]
      have hspec := (hloc ⟨p, hp⟩).choose_spec.1 k hkb
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hspec.2.symm ▸ hj)
    have hne : (G k).coeff (d k) ≠ 0 := by
      rw [hcoeff_top]
      haveI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by have := hn.1.2.2.1; omega)
      exact one_ne_zero
    have hnat : (G k).natDegree = d k :=
      le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
        (Polynomial.le_natDegree_of_ne_zero hne)
    refine ⟨?_, hnat⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcoeff_top]
  refine ⟨G, hG_deg_monic, ?_, ?_, ?_⟩
  · ext j
    apply sub_eq_zero.mp
    apply castHom_separate hn.1.2.1
    intro p hp
    let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
    have hmap : (H - ∏ k ∈ Finset.range (b + 1), G k).map φ = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_prod]
      have hprod : (∏ k ∈ Finset.range (b + 1), (G k).map φ) =
          ∏ k ∈ Finset.range (b + 1), (hloc ⟨p, hp⟩).choose k :=
        Finset.prod_congr rfl fun k hk => hG_map k (by have := mem_range.mp hk; omega) ⟨p, hp⟩
      rw [hprod]
      exact sub_eq_zero.mpr (hloc ⟨p, hp⟩).choose_spec.2.1
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff j) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    simpa [φ] using hc
  · refine dvd_of_forall_castHom_dvd hn.1.2.1 (G 0) (X ^ s - 1) (hG_deg_monic 0 (Nat.zero_le b)).1
      (fun p hp => ?_)
    rw [hG_map 0 (Nat.zero_le b) ⟨p, hp⟩, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_one]
    exact (hloc ⟨p, hp⟩).choose_spec.2.2.1
  · intro k hk1 hkb
    refine dvd_of_forall_castHom_dvd hn.1.2.1 (G k) (X ^ (2 ^ (k - 1) * s) + 1)
      (hG_deg_monic k hkb).1 (fun p hp => ?_)
    rw [hG_map k hkb ⟨p, hp⟩, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one]
    exact (hloc ⟨p, hp⟩).choose_spec.2.2.2 k hk1 hkb

end Williams.Cubics
