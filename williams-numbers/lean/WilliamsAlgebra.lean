/-
Copyright (c) 2026 Joseph M. Shunia. All rights reserved.
Portions of the idempotent prime-component decomposition in `howe_criterion_order_two`
are adapted from V. Mele's Apache-2.0 Prove2Me formalization
(`ShuniaWilliams.howe_criterion_order_two`, December 2026).
-/
import WilliamsLocal
import WilliamsTests
import Prove2Me.Goals

/-!
# Algebraic consequences of the Williams and full Williams conditions

This module defines the general families `W` (`IsWilliams`), `W*` (`IsFullWilliams`),
and `W_ν` (`InW`) from Sections 1–2 of *Infinitely many Williams numbers*, and proves:

* Equivalence of `W` with `(p^2 - 1) / 2 ∣ n - p` and bridge lemmas to `Williams.Local.Ordinary`
  and `AstraShunia.Condition12`.
* Odd length and the `2`-adic parity identity `(1.3)` for every `n ∈ W*`.
* Korselt's Carmichael property for every `n ∈ W`.
* **Corollary 1.2** (`corollary_1_2`): Williams's Lucas property for discriminant `Δ = -4`
  (and the general Lucas divisibility `n ∣ U_{n+1}(P, Q)` whenever `(Δ/p) = -1` for all `p ∣ n`).
* **Corollary 1.3** (`isFullWilliams_carmichael_order_two`, `frobenius_on_prime_component`,
  `isFullWilliams_component_frobenius`, and `howe_criterion_order_two`):
  every `n ∈ W*` acts as Frobenius `x ↦ x^p` on each prime component of every commutative
  `ℤ/nℤ`-algebra generated as a module by at most two elements (including nilpotents),
  making every `n ∈ W*` a Carmichael number of order two in the sense of Howe.
-/

namespace Williams.Algebra

open Finset Polynomial

/-- `m_ν(p) = (p^2 - 1) / ν` for `ν ∈ {1, 2}` (Section 2). -/
def mNu (ν p : ℕ) : ℕ := (p ^ 2 - 1) / ν

/-- An ordinary Williams number `n ∈ W` (Section 1, eq. (1.1)). -/
def IsWilliams (n : ℕ) : Prop :=
  Odd n ∧ Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 ∧ p + 1 ∣ n + 1

/-- A full Williams number `n ∈ W*` (Section 1, eq. (1.2)). -/
def IsFullWilliams (n : ℕ) : Prop :=
  IsWilliams n ∧ ∀ p ∈ n.primeFactors, p ^ 2 - 1 ∣ n - p

/-- Unified family `W_ν`, with `W_1 = W*` and `W_2 = W` (Section 2). -/
def InW (ν n : ℕ) : Prop :=
  if ν = 1 then IsFullWilliams n else IsWilliams n

theorem isWilliams_iff_prove2me (n : ℕ) :
    IsWilliams n ↔ AstraShunia.Prove2Me.WilliamsNumber n :=
  Iff.rfl

theorem IsWilliams.pos {n : ℕ} (h : IsWilliams n) : 0 < n := by
  have := h.2.2.1; omega

theorem IsWilliams.ne_zero {n : ℕ} (h : IsWilliams n) : n ≠ 0 :=
  h.pos.ne'

theorem IsWilliams.two_le_card {n : ℕ} (h : IsWilliams n) : 2 ≤ n.primeFactors.card := by
  by_contra! hlt
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h.2.2.1
  have h1 : n.primeFactors.card = 1 := by
    have := card_pos.mpr hne
    omega
  obtain ⟨p, hp⟩ := card_eq_one.mp h1
  have hpm : p ∈ n.primeFactors := hp.symm ▸ mem_singleton_self p
  have hprod := Nat.prod_primeFactors_of_squarefree h.2.1
  rw [hp, prod_singleton] at hprod
  exact h.2.2.2.1 (hprod ▸ Nat.prime_of_mem_primeFactors hpm)

theorem IsWilliams.toOrdinary {n : ℕ} (h : IsWilliams n) :
    Williams.Local.Ordinary n.primeFactors n where
  product := (Nat.prod_primeFactors_of_squarefree h.2.1).symm
  many := by have := h.two_le_card; omega
  prime p hp := Nat.prime_of_mem_primeFactors hp
  odd p hp := h.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  minus p hp := (h.2.2.2.2 p hp).1
  plus p hp := (h.2.2.2.2 p hp).2

lemma half_sq_sub_one_eq_lcm {p : ℕ} (hp : Odd p) (hp1 : 1 ≤ p) :
    (p ^ 2 - 1) / 2 = Nat.lcm (p - 1) (p + 1) := by
  have hgcd : Nat.gcd (p - 1) (p + 1) = 2 := by
    obtain ⟨k, rfl⟩ := hp
    have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h1, h2, Nat.gcd_mul_left]
    have hcop : Nat.gcd k (k + 1) = 1 := by simp
    rw [hcop, mul_one]
  have hprod : (p - 1) * (p + 1) = p ^ 2 - 1 := Williams.Local.prod_neighbors hp1
  have hgl := Nat.gcd_mul_lcm (p - 1) (p + 1)
  rw [hgcd, hprod] at hgl
  omega

theorem isWilliams_iff_mNu (n : ℕ) :
    IsWilliams n ↔ Odd n ∧ Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
      ∀ p ∈ n.primeFactors, mNu 2 p ∣ n - p := by
  constructor
  · rintro ⟨ho, hsf, h1, hnp, h⟩
    refine ⟨ho, hsf, h1, hnp, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hpd
    have hpo : Odd p := ho.of_dvd_nat hpd
    rw [mNu, half_sq_sub_one_eq_lcm hpo hpp.one_le, Nat.lcm_dvd_iff]
    obtain ⟨hm, hp'⟩ := h p hp
    constructor
    · have he : n - 1 = (n - p) + (p - 1) := by have := hpp.one_le; omega
      rw [he] at hm
      exact (Nat.dvd_add_left dvd_rfl).mp hm
    · have he : n + 1 = (n - p) + (p + 1) := by omega
      rw [he] at hp'
      exact (Nat.dvd_add_left dvd_rfl).mp hp'
  · rintro ⟨ho, hsf, h1, hnp, h⟩
    refine ⟨ho, hsf, h1, hnp, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hpd
    have hpo : Odd p := ho.of_dvd_nat hpd
    have hdiv := h p hp
    rw [mNu, half_sq_sub_one_eq_lcm hpo hpp.one_le, Nat.lcm_dvd_iff] at hdiv
    constructor
    · have he : n - 1 = (n - p) + (p - 1) := by have := hpp.one_le; omega
      rw [he]
      exact dvd_add hdiv.1 dvd_rfl
    · have he : n + 1 = (n - p) + (p + 1) := by omega
      rw [he]
      exact dvd_add hdiv.2 dvd_rfl

theorem isFullWilliams_iff (n : ℕ) :
    IsFullWilliams n ↔ Odd n ∧ Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
      ∀ p ∈ n.primeFactors, p ^ 2 - 1 ∣ n - p := by
  constructor
  · rintro ⟨⟨ho, hsf, h1, hnp, _⟩, hf⟩
    exact ⟨ho, hsf, h1, hnp, hf⟩
  · rintro ⟨ho, hsf, h1, hnp, hf⟩
    refine ⟨(isWilliams_iff_mNu n).mpr ⟨ho, hsf, h1, hnp, fun p hp => ?_⟩, hf⟩
    have hpo : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have h2 : 2 ∣ p ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ := hpo
      refine ⟨2 * k ^ 2 + 2 * k, ?_⟩
      ring_nf; omega
    exact (Nat.div_dvd_of_dvd h2).trans (hf p hp)

theorem isFullWilliams_of_condition12 {n : ℕ} (h : AstraShunia.Condition12 n) :
    IsFullWilliams n := by
  obtain ⟨hn, hnp, ho, hsf, _, _, hf⟩ := (AstraShunia.condition12_iff_full n).mp h
  refine (isFullWilliams_iff n).mpr ⟨ho, hsf, hn, hnp, fun p hp => ?_⟩
  exact (hf p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).2.1

theorem IsFullWilliams.odd_card {n : ℕ} (h : IsFullWilliams n) :
    Odd n.primeFactors.card := by
  apply Williams.Local.full_odd (Nat.nonempty_primeFactors.mpr h.1.2.2.1)
    (Nat.prod_primeFactors_of_squarefree h.1.2.1).symm
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).one_lt
  · intro p hp
    exact h.1.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  · intro p hp
    have hle := Nat.le_of_dvd h.1.pos (Nat.dvd_of_mem_primeFactors hp)
    exact ((Nat.modEq_iff_dvd' hle).mpr (h.2 p hp)).symm

/-- Equation (1.3): for `n ∈ W*`, `u = v_2(p - 1)` is shared by every `p ∣ n` and
equals `v_2(n - 1)`, with `n ≡ p ≡ 1 + 2^u (mod 2^(u+1))`. -/
theorem IsFullWilliams.two_adic_parity {n : ℕ} (h : IsFullWilliams n)
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    let u := (p - 1).factorization 2
    (n - 1).factorization 2 = u ∧
    n ≡ p [MOD 2 ^ (u + 1)] ∧
    p ≡ 1 + 2 ^ u [MOD 2 ^ (u + 1)] := by
  intro u
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpo : Odd p := h.1.1.of_dvd_nat hpd
  have hp1_pos : 0 < p - 1 := by have := hpp.two_le; omega
  have hn1_pos : 0 < n - 1 := by have := h.1.2.2.1; omega
  have hle : p ≤ n := Nat.le_of_dvd h.1.pos hpd
  have h2_pm1 : 2 ^ u ∣ p - 1 := Nat.ordProj_dvd (p - 1) 2
  have h2_pp1 : 2 ∣ p + 1 := by obtain ⟨k, rfl⟩ := hpo; exact ⟨k + 1, by ring⟩
  have hpow_dvd : 2 ^ (u + 1) ∣ p ^ 2 - 1 := by
    rw [pow_succ, ← Williams.Local.prod_neighbors hpp.one_le]
    exact Nat.mul_dvd_mul h2_pm1 h2_pp1
  have hmod : n ≡ p [MOD 2 ^ (u + 1)] :=
    (((Nat.modEq_iff_dvd' hle).mpr (h.2 p hp)).symm).of_dvd hpow_dvd
  have hnot : ¬ 2 ^ (u + 1) ∣ p - 1 := by
    intro hd
    have hle' := (Nat.prime_two.pow_dvd_iff_le_factorization hp1_pos.ne').mp hd
    omega
  obtain ⟨q, hq⟩ := h2_pm1
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra he
    have h2q : 2 ∣ q := by omega
    obtain ⟨r, rfl⟩ := h2q
    apply hnot
    refine ⟨r, ?_⟩
    rw [hq, pow_succ]; ring
  obtain ⟨r, rfl⟩ := hq_odd
  have hp_mod : p ≡ 1 + 2 ^ u [MOD 2 ^ (u + 1)] := by
    have heq : p = 1 + 2 ^ u + 2 ^ (u + 1) * r := by
      have hsub := Nat.sub_add_cancel hpp.one_le
      rw [hq] at hsub
      rw [pow_succ]
      linarith
    rw [heq]
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  have hnp_sub : 2 ^ (u + 1) ∣ n - p := hpow_dvd.trans (h.2 p hp)
  have hn_dvd : 2 ^ u ∣ n - 1 := by
    have he : n - 1 = (n - p) + (p - 1) := by have := hpp.one_le; omega
    rw [he]
    exact dvd_add ((pow_dvd_pow 2 (Nat.le_succ u)).trans hnp_sub) ⟨2 * r + 1, hq⟩
  have hn_not : ¬ 2 ^ (u + 1) ∣ n - 1 := by
    intro hd
    have he : n - 1 = (n - p) + (p - 1) := by have := hpp.one_le; omega
    rw [he] at hd
    exact hnot ((Nat.dvd_add_right hnp_sub).mp hd)
  have hfac_eq : (n - 1).factorization 2 = u := by
    have hge : u ≤ (n - 1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mp hn_dvd
    have hlt : ¬ u + 1 ≤ (n - 1).factorization 2 := fun hc =>
      hn_not ((Nat.prime_two.pow_dvd_iff_le_factorization hn1_pos.ne').mpr hc)
    omega
  exact ⟨hfac_eq, hmod, hp_mod⟩

/-- Every Williams number is a Carmichael number (Korselt's criterion). -/
theorem IsWilliams.carmichael {n : ℕ} (h : IsWilliams n) (a : ℤ) :
    (n : ℤ) ∣ a ^ n - a := by
  apply AstraShunia.squarefree_dvd_int h.2.1
  intro p hp
  haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, zero_pow h.ne_zero, sub_self]
  · obtain ⟨k, hk⟩ := (h.2.2.2.2 p hp).1
    have hn1 : n = (n - 1) + 1 := by have := h.pos; omega
    rw [hn1, pow_succ, hk, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul, sub_self]

/-! ### Corollary 1.2: Williams's Lucas property -/

/-- Integer Lucas sequence of the first kind `U_k(P, Q)`. -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => P * lucasU P Q (k + 1) - Q * lucasU P Q k

/-- Binet's formula for `lucasU` over any commutative ring. -/
theorem lucasU_binet {K : Type*} [CommRing K] (P Q : ℤ) (α β : K)
    (hs : α + β = P) (hp : α * β = Q) :
    ∀ k, (lucasU P Q k : K) * (α - β) = α ^ k - β ^ k
  | 0 => by simp [lucasU]
  | 1 => by simp [lucasU]
  | k + 2 => by
    have h1 := lucasU_binet P Q α β hs hp (k + 1)
    have h0 := lucasU_binet P Q α β hs hp k
    rw [lucasU]
    push_cast
    rw [sub_mul, mul_assoc, mul_assoc, h1, h0, ← hs, ← hp]
    ring

private lemma local_lucasU_dvd {p n : ℕ} [Fact p.Prime] (hpo : Odd p)
    (hplus : p + 1 ∣ n + 1) (P Q : ℤ) (hJ : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    (p : ℤ) ∣ lucasU P Q (n + 1) := by
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  have hp2 : p ≠ 2 := by obtain ⟨k, rfl⟩ := hpo; omega
  have h2 : (2 : K) ≠ 0 := by
    have : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    simpa using mt (CharP.cast_eq_zero_iff K p 2).mp this
  set Δ : ℤ := P ^ 2 - 4 * Q
  have heuler : (Δ : K) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p Δ
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa only [map_pow, map_intCast, map_neg, map_one, Int.cast_neg, Int.cast_one] using
      congrArg f he.symm
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (Δ : K) (by decide : 0 < 2)
  have hδ0 : δ ≠ 0 := by
    intro h0
    have hp2pos : 0 < p / 2 := by
      have := (Fact.out : p.Prime).two_le
      omega
    rw [← hδ, h0, zero_pow (by decide : 2 ≠ 0), zero_pow hp2pos.ne'] at heuler
    exact one_ne_zero (neg_eq_zero.mp heuler.symm)
  have hδp : δ ^ p = -δ := by
    have hpodd : p = 2 * (p / 2) + 1 := by obtain ⟨k, rfl⟩ := hpo; omega
    calc
      δ ^ p = δ ^ (2 * (p / 2) + 1) := congrArg (δ ^ ·) hpodd
      _ = (δ ^ 2) ^ (p / 2) * δ := by rw [pow_succ, pow_mul]
      _ = -δ := by rw [hδ, heuler]; ring
  let α : K := ((P : K) + δ) / 2
  let β : K := ((P : K) - δ) / 2
  have hsum : α + β = P := by
    unfold α β
    rw [← add_div, div_eq_iff h2]
    ring
  have hprod : α * β = Q := by
    have hΔK : (P : K) ^ 2 - 4 * (Q : K) = (Δ : K) := by
      dsimp [Δ]; push_cast; ring
    unfold α β
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination hΔK - hδ
  have hPp : (P : K) ^ p = P := by
    simpa only [map_pow, map_intCast] using congrArg f (ZMod.pow_card (P : ZMod p))
  have h2p : (2 : K) ^ p = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg f (ZMod.pow_card (2 : ZMod p))
  have hαp : α ^ p = β := by
    unfold α β
    rw [div_pow, add_pow_char, hPp, hδp, h2p, sub_eq_add_neg]
  have hβp : β ^ p = α := by
    unfold α β
    rw [div_pow, sub_pow_char, hPp, hδp, h2p, sub_neg_eq_add]
  have hαp1 : α ^ (p + 1) = Q := by rw [pow_succ, hαp, mul_comm, hprod]
  have hβp1 : β ^ (p + 1) = Q := by rw [pow_succ, hβp, hprod]
  obtain ⟨m, hm⟩ := hplus
  have hB := lucasU_binet P Q α β hsum hprod (n + 1)
  have hzero : α ^ (n + 1) - β ^ (n + 1) = 0 := by
    rw [hm, pow_mul, pow_mul, hαp1, hβp1, sub_self]
  rw [hzero] at hB
  have hαβ : α - β ≠ 0 := by
    have hdiff : α - β = δ := by
      unfold α β
      rw [← sub_div, show ((P : K) + δ) - ((P : K) - δ) = 2 * δ by ring,
        mul_div_cancel_left₀ _ h2]
    rw [hdiff]
    exact hδ0
  exact (CharP.intCast_eq_zero_iff K p _).mp ((mul_eq_zero.mp hB).resolve_right hαβ)

/-- General Williams–Lucas property: for any `n ∈ W`, if `(Δ/p) = -1` for every `p ∣ n`,
then `n ∣ U_{n+1}(P, Q)`. -/
theorem IsWilliams.lucasU_dvd {n : ℕ} (h : IsWilliams n) (P Q : ℤ)
    (hJ : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    (n : ℤ) ∣ lucasU P Q (n + 1) := by
  apply AstraShunia.squarefree_dvd_int h.2.1
  intro p hp
  haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact local_lucasU_dvd (h.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    (h.2.2.2.2 p hp).2 P Q (hJ p hp)

private lemma jacobi_neg_four_of_mod24 {p : ℕ} (hp : p % 24 = 11) :
    jacobiSym (-4) p = -1 := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by decide, jacobiSym.mul_left, jacobiSym.pow_left]
  have h1 : jacobiSym (-1) p = -1 := by
    rw [jacobiSym.mod_right (-1) ho]
    norm_num
    rw [show p % 4 = 3 by omega]
    norm_num
  have h2 : jacobiSym 2 p = -1 := by
    rw [jacobiSym.mod_right 2 ho]
    norm_num
    rw [show p % 8 = 3 by omega]
    norm_num
  rw [h1, h2]
  norm_num

/-- **Corollary 1.2**: every `n ∈ W*` with all prime factors `11 mod 24` answers Williams's
question for the fixed discriminant `Δ = -4`. -/
theorem corollary_1_2 {n : ℕ} (h : IsFullWilliams n)
    (h24 : ∀ p ∈ n.primeFactors, p % 24 = 11) :
    Odd n.primeFactors.card ∧
    (∀ a : ℤ, (n : ℤ) ∣ a ^ n - a) ∧
    (∀ p ∈ n.primeFactors, jacobiSym (-4) p = -1) ∧
    jacobiSym (-4) n = -1 ∧
    ∀ P Q : ℤ, IsCoprime P Q → P ^ 2 - 4 * Q = -4 → Int.gcd (n : ℤ) (Q * (-4)) = 1 →
      (n : ℤ) ∣ lucasU P Q (n + 1) := by
  have hodd := h.odd_card
  have hJp : ∀ p ∈ n.primeFactors, jacobiSym (-4) p = -1 :=
    fun p hp => jacobi_neg_four_of_mod24 (h24 p hp)
  have hJn : jacobiSym (-4) n = -1 := by
    have hprod : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
        jacobiSym (-4) (∏ p ∈ s, p) = (-1) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        intro hs
        have hm := hs (mem_insert_self p s)
        have hs' := (subset_insert p s).trans hs
        rw [prod_insert hp, card_insert_of_notMem hp, pow_succ',
          jacobiSym.mul_right' (-4) (Nat.prime_of_mem_primeFactors hm).ne_zero
            (prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors (hs' hq)).ne_zero),
          hJp p hm, ih hs']
    simpa only [Nat.prod_primeFactors_of_squarefree h.1.2.1, hodd.neg_one_pow] using
      hprod _ Subset.rfl
  refine ⟨hodd, h.1.carmichael, hJp, hJn, fun P Q _ hdisc _ => ?_⟩
  exact h.1.lucasU_dvd P Q (fun p hp => by rw [hdisc]; exact hJp p hp)

/-! ### Corollary 1.3: Carmichael numbers of order two (Howe) -/

/-- A Carmichael number of order `m` in the sense of Howe (2000): a composite integer `n > 1`
such that `x ↦ x^n` is an endomorphism of every commutative unital `ℤ/nℤ`-algebra generated
as a `ℤ/nℤ`-module by at most `m` elements. -/
def IsCarmichaelOfOrder (m n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧
    ∀ (R : Type) [CommRing R] [Algebra (ZMod n) R],
      (∃ s : Finset R, s.card ≤ m ∧ Submodule.span (ZMod n) (s : Set R) = ⊤) →
        ∀ x y : R, (x + y) ^ n = x ^ n + y ^ n

private lemma monic_deg_one_dvd_X_pow_p2_sub_X {p : ℕ} [Fact p.Prime]
    {q : (ZMod p)[X]} (hq : q.Monic) (hdeg : q.natDegree = 1) :
    q ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]) := by
  rw [hq.eq_X_add_C hdeg]
  have hroot : (X ^ (p ^ 2) - X : (ZMod p)[X]).IsRoot (-q.coeff 0) := by
    simp [IsRoot.def, ZMod.pow_card_pow]
  convert Polynomial.dvd_iff_isRoot.mpr hroot using 2
  simp [sub_eq_add_neg]

private lemma monic_deg_le_two_dvd_sq {p : ℕ} [Fact p.Prime]
    {q : (ZMod p)[X]} (hq : q.Monic) (hdeg : q.natDegree ≤ 2) :
    q ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]) ^ 2 := by
  have hcases : q.natDegree = 0 ∨ q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hq h0]
    exact one_dvd _
  · exact (monic_deg_one_dvd_X_pow_p2_sub_X hq h1).trans (dvd_pow_self _ (by decide))
  · by_cases hroot : ∃ a : ZMod p, q.IsRoot a
    · obtain ⟨a, ha⟩ := hroot
      let d : (ZMod p)[X] := X - C a
      let q₂ : (ZMod p)[X] := q /ₘ d
      have hdmon : d.Monic := monic_X_sub_C a
      have hqeq : d * q₂ = q := by
        simpa [q₂, d] using (mul_divByMonic_eq_iff_isRoot (p := q) (a := a)).2 ha
      have hq₂mon : q₂.Monic := Monic.of_mul_monic_left hdmon (hqeq.symm ▸ hq)
      have hq₂deg : q₂.natDegree = 1 := by
        have hnd := natDegree_divByMonic q hdmon
        dsimp only [q₂, d] at hnd ⊢
        rw [natDegree_X_sub_C, h2] at hnd
        exact hnd
      have hddiv : d ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [IsRoot.def, ZMod.pow_card_pow])
      rw [pow_two, ← hqeq]
      exact mul_dvd_mul hddiv (monic_deg_one_dvd_X_pow_p2_sub_X hq₂mon hq₂deg)
    · have hirr : Irreducible q := by
        apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        · rw [Finset.mem_Icc]; constructor <;> omega
        · intro a ha; exact hroot ⟨a, ha⟩
      have hdiv : q ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]) := by
        haveI : Fact (Irreducible q) := ⟨hirr⟩
        let L := AdjoinRoot q
        let pb := AdjoinRoot.powerBasis hirr.ne_zero
        have hfin : Module.finrank (ZMod p) L = 2 := by
          rw [pb.finrank, AdjoinRoot.powerBasis_dim, h2]
        haveI : Module.Finite (ZMod p) L := pb.finite
        haveI : Finite L := Module.finite_of_finite (ZMod p)
        haveI : Fintype L := Fintype.ofFinite L
        have hcard : Fintype.card L = p ^ 2 := by
          rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card, hfin]
        have hpow : (AdjoinRoot.root q) ^ (p ^ 2) = AdjoinRoot.root q := by
          rw [← hcard]
          exact FiniteField.pow_card (AdjoinRoot.root q)
        have hmk : AdjoinRoot.mk q (X ^ (p ^ 2) - X : (ZMod p)[X]) = 0 := by
          rw [map_sub, map_pow, AdjoinRoot.mk_X, hpow, sub_self]
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
      exact hdiv.trans (dvd_pow_self _ (by decide))

private lemma X_pow_p2_sub_X_dvd_X_pow_sub_X {p k : ℕ} [Fact p.Prime]
    (hk1 : 1 ≤ k) (hd : p ^ 2 - 1 ∣ k - 1) :
    (X ^ (p ^ 2) - X : (ZMod p)[X]) ∣ (X ^ k - X) := by
  obtain ⟨t, ht⟩ := hd
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
  have hf1 : (X ^ (p ^ 2) - X : (ZMod p)[X]) = X * (X ^ (p ^ 2 - 1) - 1) := by
    rw [mul_sub, mul_one, mul_comm, ← pow_succ, Nat.sub_add_cancel hp2]
  have hf2 : (X ^ k - X : (ZMod p)[X]) = X * (X ^ (k - 1) - 1) := by
    rw [mul_sub, mul_one, mul_comm, ← pow_succ, Nat.sub_add_cancel hk1]
  rw [hf1, hf2]
  apply mul_dvd_mul_left X
  rw [ht, pow_mul]
  simpa using sub_dvd_pow_sub_pow ((X ^ (p ^ 2 - 1)) : (ZMod p)[X]) 1 t

private lemma X_pow_p2_sub_X_dvd_X_pow_sub_X_pow {p k : ℕ} [Fact p.Prime]
    (hkp : p ≤ k) (hd : p ^ 2 - 1 ∣ k - p) :
    (X ^ (p ^ 2) - X : (ZMod p)[X]) ∣ (X ^ k - X ^ p) := by
  obtain ⟨t, ht⟩ := hd
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
  have hf1 : (X ^ (p ^ 2) - X : (ZMod p)[X]) = X * (X ^ (p ^ 2 - 1) - 1) := by
    rw [mul_sub, mul_one, mul_comm, ← pow_succ, Nat.sub_add_cancel hp2]
  have hf2 : (X ^ k - X ^ p : (ZMod p)[X]) = X ^ p * (X ^ (k - p) - 1) := by
    rw [mul_sub, mul_one, mul_comm, ← pow_add, Nat.sub_add_cancel hkp]
  rw [hf1, hf2]
  apply mul_dvd_mul (dvd_pow_self X (Fact.out : p.Prime).ne_zero)
  rw [ht, pow_mul]
  simpa using sub_dvd_pow_sub_pow ((X ^ (p ^ 2 - 1)) : (ZMod p)[X]) 1 t

private lemma coprime_p_sq_sub_one {p : ℕ} (hp : p.Prime) : Nat.Coprime p (p ^ 2 - 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  have h1 : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub hp2 hd
  have hge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  rw [show p ^ 2 - (p ^ 2 - 1) = 1 by omega] at h1
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma dvd_quot_sub_one_of_full {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpdiv : p ∣ n) (hfull : p ^ 2 - 1 ∣ n - p) :
    1 ≤ n / p ∧ p ^ 2 - 1 ∣ n / p - 1 := by
  have hle : p ≤ n := Nat.le_of_dvd hn hpdiv
  have hk1 : 1 ≤ n / p := Nat.div_pos hle hp.pos
  refine ⟨hk1, ?_⟩
  have hsub : n - p = (n / p - 1) * p := by
    have hmul := Nat.div_mul_cancel hpdiv
    rw [Nat.sub_mul, one_mul, hmul]
  rw [hsub] at hfull
  exact (coprime_p_sq_sub_one hp).symm.dvd_of_dvd_mul_right hfull

private lemma sq_dvd_pow_of_dvd {R : Type*} [CommSemiring R] {a b : R} (h : a ∣ b)
    {p : ℕ} (hp : 2 ≤ p) : a ^ 2 ∣ b ^ p := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_pow]
  exact (pow_dvd_pow a hp).trans (dvd_mul_right _ _)

private lemma minpoly_natDegree_le_two_of_gen {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [Algebra (ZMod p) A] [Nontrivial A]
    (hgen : ∃ s : Finset A, s.card ≤ 2 ∧ Submodule.span (ZMod p) (s : Set A) = ⊤) (x : A) :
    IsIntegral (ZMod p) x ∧ (minpoly (ZMod p) x).natDegree ≤ 2 := by
  obtain ⟨s, hcard, hspan⟩ := hgen
  haveI : Module.Finite (ZMod p) A := Module.finite_def.mpr ⟨s, hspan⟩
  have hfr : Module.finrank (ZMod p) A ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ZMod p) s
    rw [Set.finrank, hspan, finrank_top] at h
    omega
  have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite (ZMod p) x
  have hdeg := minpoly.natDegree_le (A := ZMod p) (B := A) (x := x)
  exact ⟨hint, by omega⟩

/-- Local Frobenius action for `n ∈ W*`: on every commutative `𝔽_p`-algebra `A` generated
as a module by at most `2` elements (including algebras with nilpotents / double roots),
`x^n = x^p` for all `x ∈ A`. -/
theorem frobenius_on_prime_component {n p : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hpdiv : p ∣ n) (hfull : p ^ 2 - 1 ∣ n - p)
    (A : Type*) [CommRing A] [Algebra (ZMod p) A] [Nontrivial A]
    (hgen : ∃ s : Finset A, s.card ≤ 2 ∧ Submodule.span (ZMod p) (s : Set A) = ⊤) :
    ∀ x : A, x ^ n = x ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨hk1, hq⟩ := dvd_quot_sub_one_of_full hn hp hpdiv hfull
  intro x
  obtain ⟨hint, hdeg⟩ := minpoly_natDegree_le_two_of_gen hgen x
  have hqdiv := monic_deg_le_two_dvd_sq (minpoly.monic hint) hdeg
  have hfdiv := X_pow_p2_sub_X_dvd_X_pow_sub_X (p := p) (k := n / p) hk1 hq
  have hpow : (X ^ (n / p) - X : (ZMod p)[X]) ^ p = X ^ n - X ^ p := by
    rw [sub_pow_char, ← pow_mul, Nat.div_mul_cancel hpdiv]
  have hdvd : minpoly (ZMod p) x ∣ (X ^ n - X ^ p : (ZMod p)[X]) := by
    rw [← hpow]
    exact hqdiv.trans (sq_dvd_pow_of_dvd hfdiv hp.two_le)
  obtain ⟨r, hr⟩ := hdvd
  have hzero : Polynomial.aeval x (X ^ n - X ^ p : (ZMod p)[X]) = 0 := by
    rw [hr]; simp [minpoly.aeval]
  simpa [sub_eq_zero] using hzero

private lemma pow_eq_pow_p2_on_component {n p : ℕ} [Fact p.Prime]
    (hpdiv : p ∣ n) (hkp : p ≤ n / p) (hd : p ^ 2 - 1 ∣ n / p - p)
    (A : Type*) [CommRing A] [Algebra (ZMod p) A] [Nontrivial A]
    (hgen : ∃ s : Finset A, s.card ≤ 2 ∧ Submodule.span (ZMod p) (s : Set A) = ⊤) :
    ∀ x : A, x ^ n = x ^ (p ^ 2) := by
  have hp : p.Prime := Fact.out
  intro x
  obtain ⟨hint, hdeg⟩ := minpoly_natDegree_le_two_of_gen hgen x
  have hqdiv := monic_deg_le_two_dvd_sq (minpoly.monic hint) hdeg
  have hfdiv := X_pow_p2_sub_X_dvd_X_pow_sub_X_pow (p := p) (k := n / p) hkp hd
  have hpow : (X ^ (n / p) - X ^ p : (ZMod p)[X]) ^ p = X ^ n - X ^ (p ^ 2) := by
    rw [sub_pow_char, ← pow_mul, Nat.div_mul_cancel hpdiv, ← pow_mul, ← sq]
  have hdvd : minpoly (ZMod p) x ∣ (X ^ n - X ^ (p ^ 2) : (ZMod p)[X]) := by
    rw [← hpow]
    exact hqdiv.trans (sq_dvd_pow_of_dvd hfdiv hp.two_le)
  obtain ⟨r, hr⟩ := hdvd
  have hzero : Polynomial.aeval x (X ^ n - X ^ (p ^ 2) : (ZMod p)[X]) = 0 := by
    rw [hr]; simp [minpoly.aeval]
  simpa [sub_eq_zero] using hzero

private lemma exists_idem_zmod (n : ℕ) (hsf : Squarefree n) :
    ∃ e : n.primeFactors → ZMod n,
      CompleteOrthogonalIdempotents e ∧
      ∀ p : n.primeFactors, ((p : ℕ) : ZMod n) * e p = 0 := by
  classical
  have hprod : n = ∏ q : n.primeFactors, (q : ℕ) :=
    (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
      (Finset.prod_coe_sort n.primeFactors (fun x : ℕ => x)).symm
  have hcop : Pairwise (fun p q : n.primeFactors => Nat.Coprime (p : ℕ) (q : ℕ)) := by
    intro p q hpq
    rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)]
    intro hval
    exact hpq (Subtype.ext hval)
  let eiso : ZMod n ≃+* (Π q : n.primeFactors, ZMod (q : ℕ)) :=
    (ZMod.ringEquivCongr hprod).trans
      (ZMod.prodEquivPi (fun q : n.primeFactors => (q : ℕ)) hcop)
  let e : n.primeFactors → ZMod n := fun p => eiso.symm (Pi.single p 1)
  refine ⟨e, ?_, ?_⟩
  · have hsingle : CompleteOrthogonalIdempotents
        (fun p : n.primeFactors => Pi.single p (1 : ZMod (p : ℕ))) :=
      CompleteOrthogonalIdempotents.single (fun q : n.primeFactors => ZMod (q : ℕ))
    simpa [e, Function.comp_def] using hsingle.map eiso.symm.toRingHom
  · intro p
    apply eiso.injective
    rw [map_mul, map_zero, map_natCast]
    have heapply : eiso (e p) = Pi.single p (1 : ZMod (p : ℕ)) := by simp [e]
    rw [heapply]
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [Pi.single, hq]

private lemma zmod_ringHom_unique {n : ℕ} [NeZero n] {A : Type*} [CommRing A]
    (f g : ZMod n →+* A) : f = g := by
  ext a
  rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]

private lemma corner_subsingleton_of_eq_zero {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (hzero : e = 0) : Subsingleton he.Corner := by
  subst e
  constructor
  intro a b
  have ha0 : a.1 = 0 := by simpa using (((Subsemigroup.mem_corner_iff he).mp a.2).1).symm
  have hb0 : b.1 = 0 := by simpa using (((Subsemigroup.mem_corner_iff he).mp b.2).1).symm
  exact Subtype.ext (ha0.trans hb0.symm)

private lemma corner_natCast_val {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (k : ℕ) : ((k : he.Corner).1 : R) = (k : R) * e := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact (zero_mul e).symm
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    change ((k : he.Corner).1 : R) + ((1 : he.Corner).1 : R) = ((k : R) + 1) * e
    rw [ih, show ((1 : he.Corner).1 : R) = e from rfl, add_mul, one_mul]

private lemma corner_nontrivial {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (hne : e ≠ 0) : Nontrivial he.Corner := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  apply hne
  have hv := congrArg (fun x : he.Corner => (x.1 : R)) h
  simpa [show ((1 : he.Corner).1 : R) = e from rfl,
         show ((0 : he.Corner).1 : R) = 0 from rfl] using hv

/-- Given a commutative `ℤ/nℤ`-algebra `R` generated as a module by at most `2` elements,
every prime corner `Cp` equipped with its `𝔽_p`-algebra structure is generated as an
`𝔽_p`-module by at most `2` elements. -/
private lemma corner_is_gen_le_two {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [Algebra (ZMod n) R]
    {E : n.primeFactors → R} (hE : CompleteOrthogonalIdempotents E)
    (hgen : ∃ s : Finset R, s.card ≤ 2 ∧ Submodule.span (ZMod n) (s : Set R) = ⊤)
    (p : n.primeFactors)
    [Algebra (ZMod (p : ℕ)) (hE.idem p).Corner] :
    ∃ sp : Finset (hE.idem p).Corner, sp.card ≤ 2 ∧
      Submodule.span (ZMod (p : ℕ)) (sp : Set (hE.idem p).Corner) = ⊤ := by
  classical
  let Cp := (hE.idem p).Corner
  let P : ℕ := (p : ℕ)
  have hpdiv : P ∣ n := Nat.dvd_of_mem_primeFactors p.2
  let equiv : R ≃+* (Π q : n.primeFactors, (hE.idem q).Corner) := hE.ringEquivOfComm
  let proj : R →+* Cp :=
    { toFun := fun x => equiv x p
      map_one' := by simp [equiv]
      map_mul' := fun _ _ => by simp [equiv]
      map_zero' := by simp [equiv]
      map_add' := fun _ _ => by simp [equiv] }
  have huniq : proj.comp (algebraMap (ZMod n) R) =
      (algebraMap (ZMod P) Cp).comp (ZMod.castHom hpdiv (ZMod P)) :=
    zmod_ringHom_unique _ _
  have hscalar : ∀ (a : ZMod n) (x : R),
      proj (a • x) = (ZMod.castHom hpdiv (ZMod P) a) • proj x := by
    intro a x
    have h := RingHom.congr_fun huniq a
    simp only [RingHom.comp_apply] at h
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, h]
  obtain ⟨s, hscard, hspan_n⟩ := hgen
  have hsurj : Function.Surjective proj := fun y =>
    ⟨equiv.symm (Pi.single p y), by simp [proj, equiv]⟩
  refine ⟨s.image proj, Finset.card_image_le.trans hscard, ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨y, rfl⟩ := hsurj z
  have hy_mem : y ∈ Submodule.span (ZMod n) (s : Set R) := by rw [hspan_n]; trivial
  refine Submodule.span_induction
    (p := fun w _ => proj w ∈ Submodule.span (ZMod P) ((s.image proj : Finset Cp) : Set Cp))
    ?_ ?_ ?_ ?_ hy_mem
  · intro w hw
    exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨w, hw, rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ ih₁ ih₂; rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  · intro a w _ ih; rw [hscalar a w]; exact Submodule.smul_mem _ _ ih

/-- **Corollary 1.3 (componentwise Frobenius form)**: for every `n ∈ W*` and every commutative
unital `ℤ/nℤ`-algebra `R` generated as a module by at most `2` elements, the CRT decomposition
into prime components satisfies `z^n = z^p` on every prime component `R_p` (including nilpotents),
and consequently `(x + y)^n = x^n + y^n` globally in `R`. -/
theorem isFullWilliams_component_frobenius {n : ℕ} (h : IsFullWilliams n)
    (R : Type) [CommRing R] [Algebra (ZMod n) R]
    (hgen : ∃ s : Finset R, s.card ≤ 2 ∧ Submodule.span (ZMod n) (s : Set R) = ⊤) :
    ∃ (E : n.primeFactors → R) (hE : CompleteOrthogonalIdempotents E),
      (∀ p : n.primeFactors, ∀ z : (hE.idem p).Corner, z ^ n = z ^ (p : ℕ)) ∧
      (∀ x y : R, (x + y) ^ n = x ^ n + y ^ n) := by
  classical
  haveI : NeZero n := ⟨h.1.ne_zero⟩
  obtain ⟨e0, he0, hp_e0⟩ := exists_idem_zmod n h.1.2.1
  let E : n.primeFactors → R := fun p => algebraMap (ZMod n) R (e0 p)
  have hE : CompleteOrthogonalIdempotents E := by
    simpa [E, Function.comp_def] using he0.map (algebraMap (ZMod n) R)
  have hfrob : ∀ p : n.primeFactors, ∀ z : (hE.idem p).Corner, z ^ n = z ^ (p : ℕ) := by
    intro p z
    let Cp := (hE.idem p).Corner
    let P : ℕ := (p : ℕ)
    by_cases hE0 : E p = 0
    · haveI : Subsingleton Cp := corner_subsingleton_of_eq_zero (hE.idem p) hE0
      exact Subsingleton.elim _ _
    · haveI : Nontrivial Cp := corner_nontrivial (hE.idem p) hE0
      have hpP : P.Prime := Nat.prime_of_mem_primeFactors p.2
      haveI : Fact P.Prime := ⟨hpP⟩
      have hPE : (P : R) * E p = 0 := by
        have h1 : algebraMap (ZMod n) R ((P : ZMod n) * e0 p) = 0 := by
          rw [hp_e0 p, map_zero]
        simpa [E, P, map_mul, map_natCast] using h1
      have hP0 : (P : Cp) = 0 := by
        apply Subtype.ext
        rw [corner_natCast_val (hE.idem p) P, hPE]
        rfl
      letI : CharP Cp P := (CharP.charP_iff_prime_eq_zero hpP).2 hP0
      letI : Algebra (ZMod P) Cp := ZMod.algebra Cp P
      have hgenCp := corner_is_gen_le_two hE hgen p
      exact frobenius_on_prime_component h.1.pos (Nat.dvd_of_mem_primeFactors p.2)
        (h.2 p p.2) Cp hgenCp z
  refine ⟨E, hE, hfrob, ?_⟩
  let equiv := hE.ringEquivOfComm
  intro x y
  apply equiv.injective
  ext p
  simp only [map_pow, map_add, Pi.pow_apply, Pi.add_apply]
  have hpP : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  haveI : Fact (p : ℕ).Prime := ⟨hpP⟩
  by_cases hE0 : E p = 0
  · haveI : Subsingleton (hE.idem p).Corner := corner_subsingleton_of_eq_zero (hE.idem p) hE0
    exact Subsingleton.elim _ _
  · haveI : Nontrivial (hE.idem p).Corner := corner_nontrivial (hE.idem p) hE0
    have hPE : ((p : ℕ) : R) * E p = 0 := by
      have h1 : algebraMap (ZMod n) R (((p : ℕ) : ZMod n) * e0 p) = 0 := by
        rw [hp_e0 p, map_zero]
      simpa [E, map_mul, map_natCast] using h1
    have hP0 : ((p : ℕ) : (hE.idem p).Corner) = 0 := by
      apply Subtype.ext
      rw [corner_natCast_val (hE.idem p) (p : ℕ), hPE]
      rfl
    letI : CharP (hE.idem p).Corner (p : ℕ) := (CharP.charP_iff_prime_eq_zero hpP).2 hP0
    rw [hfrob p (equiv x p + equiv y p), add_pow_char, ← hfrob p (equiv x p),
      ← hfrob p (equiv y p)]

/-- **Corollary 1.3**: every `n ∈ W*` is a Carmichael number of order two in the sense of Howe. -/
theorem isFullWilliams_carmichael_order_two {n : ℕ} (h : IsFullWilliams n) :
    IsCarmichaelOfOrder 2 n :=
  ⟨h.1.2.2.1, h.1.2.2.2.1, fun R _ _ hgen => by
    obtain ⟨_, _, _, hadd⟩ := isFullWilliams_component_frobenius h R hgen
    exact hadd⟩

private lemma squarefree_of_carmichael_order_two {n : ℕ} (hn : 1 < n)
    (hc : IsCarmichaelOfOrder 2 n) : Squarefree n := by
  haveI : NeZero n := ⟨by omega⟩
  have hadd : ∀ x y : ZMod n, (x + y) ^ n = x ^ n + y ^ n := by
    apply hc.2.2 (ZMod n)
    refine ⟨{1}, by simp, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = x • (1 : ZMod n) := by simp
    rw [hx]
    exact Submodule.smul_mem _ x (Submodule.subset_span (by simp))
  let f : ZMod n →+* ZMod n :=
    { toFun := fun x => x ^ n
      map_one' := one_pow n
      map_mul' := fun x y => mul_pow x y n
      map_zero' := zero_pow (by omega)
      map_add' := hadd }
  have hpow : ∀ x : ZMod n, x ^ n = x := by
    intro x
    have := RingHom.congr_fun (zmod_ringHom_unique f (RingHom.id (ZMod n))) x
    simpa [f] using this
  by_contra h
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hp2n⟩ := h
  have hp2n' : p ^ 2 ∣ n := by simpa [sq] using hp2n
  haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  let φ : ZMod n →+* ZMod (p ^ 2) := ZMod.castHom hp2n' (ZMod (p ^ 2))
  have h1 := congrArg φ (hpow (p : ZMod n))
  simp only [map_pow, map_natCast] at h1
  have hp2sq : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 2) (p ^ 2)).2 dvd_rfl
  have hzero : (p : ZMod (p ^ 2)) ^ n = 0 := by
    rw [show n = (n - 2) + 2 by omega, pow_add, hp2sq, mul_zero]
  rw [hzero] at h1
  have hdiv : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 h1.symm
  have hle := Nat.le_of_dvd hp.pos hdiv
  nlinarith [hp.two_le]

private lemma forward_congruence_order_two {n : ℕ} (hn : 1 < n) (hc : IsCarmichaelOfOrder 2 n)
    {p : ℕ} (hp : p ∈ n.primeFactors) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    ∃ i : ℕ, n ≡ p ^ i [MOD p ^ r - 1] := by
  classical
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero n := ⟨by omega⟩
  let F := GaloisField p r
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Algebra (ZMod n) F := ZMod.algebra' F p hpdiv
  let b := Module.finBasis (ZMod p) F
  let s : Finset F := Finset.univ.image (fun i => b i)
  have hr0 : r ≠ 0 := by omega
  have hfr : Module.finrank (ZMod p) F = r := GaloisField.finrank p hr0
  have hcard : s.card ≤ 2 := by
    have h1 := Finset.card_image_le (s := Finset.univ) (f := fun i => b i)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp [s]
    omega
  have hspan_p : Submodule.span (ZMod p) (s : Set F) = ⊤ := by
    have hsrange : (s : Set F) = Set.range b := by ext x; simp [s]
    rw [hsrange]; exact b.span_eq
  have hspan : Submodule.span (ZMod n) (s : Set F) = ⊤ := by
    have huniq : algebraMap (ZMod n) F =
        (algebraMap (ZMod p) F).comp (ZMod.castHom hpdiv (ZMod p)) :=
      zmod_ringHom_unique _ _
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (ZMod p) (s : Set F) := by rw [hspan_p]; trivial
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (ZMod n) (s : Set F))
      ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro y z _ _ ihy ihz; exact Submodule.add_mem _ ihy ihz
    · intro a y _ ihy
      obtain ⟨c, rfl⟩ := ZMod.castHom_surjective hpdiv a
      have hsc : c • y = (ZMod.castHom hpdiv (ZMod p) c) • y := by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.congr_fun huniq c, RingHom.comp_apply]
      rw [← hsc]
      exact Submodule.smul_mem _ c ihy
  have haddF : ∀ x y : F, (x + y) ^ n = x ^ n + y ^ n := hc.2.2 F ⟨s, hcard, hspan⟩
  let fR : F →+* F :=
    { toFun := fun x => x ^ n
      map_one' := one_pow n
      map_mul' := fun x y => mul_pow x y n
      map_zero' := zero_pow (by omega)
      map_add' := haddF }
  let f : F →ₐ[ZMod p] F :=
    { toRingHom := fR
      commutes' := fun c => by
        show (algebraMap (ZMod p) F c) ^ n = algebraMap (ZMod p) F c
        rw [← ZMod.natCast_zmod_val c, map_natCast]
        exact map_natCast fR c.val }
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) F).2 f
  have hfk : ∀ x : F, x ^ n = x ^ p ^ (k : ℕ) := by
    intro x
    dsimp only at hk
    have h1 : (FiniteField.frobeniusAlgHom (ZMod p) F ^ (k : ℕ)) x = f x := by rw [hk]
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, ZMod.card p] at h1
    have h2 := congrFun (pow_iterate p (k : ℕ)) x
    simpa [f, fR, h2] using h1.symm
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf ζ = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units, GaloisField.card p r hr0]
  have hu : ζ ^ n = ζ ^ p ^ (k : ℕ) := Units.ext (by simpa using hfk (ζ : F))
  have hmod := (pow_eq_pow_iff_modEq (x := ζ) (n := n) (m := p ^ (k : ℕ))).1 hu
  rw [hord] at hmod
  exact ⟨k, hmod⟩

private lemma branch_of_howe_mod {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hpdiv : p ∣ n)
    (h : ∃ i, n ≡ p ^ i [MOD p ^ 2 - 1]) :
    (p ^ 2 - 1 ∣ n - p) ∨ (p ≤ n / p ∧ p ^ 2 - 1 ∣ n / p - p) := by
  let d := p ^ 2 - 1
  have hp_lt_d : p < d := by
    have hp2 := hp.two_le
    have hmul : 2 * p ≤ p ^ 2 := by nlinarith
    dsimp [d]
    omega
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hsq : p ^ 2 ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp2).2 dvd_rfl).symm
  obtain ⟨i, hi⟩ := h
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · right
    have hpi : p ^ (j + j) ≡ 1 [MOD d] := by
      rw [← two_mul, pow_mul]; simpa using hsq.pow j
    have hn1 : n ≡ 1 [MOD d] := hi.trans hpi
    have hpn : p * n ≡ p [MOD d] := by simpa using hn1.mul_left p
    have hrew : p * n = (n / p) * p ^ 2 := by
      calc p * n = p * ((n / p) * p) := by rw [Nat.div_mul_cancel hpdiv]
        _ = (n / p) * p ^ 2 := by ring
    rw [hrew] at hpn
    have hkp : n / p ≡ p [MOD d] := by
      have h1 : (n / p) * p ^ 2 ≡ (n / p) * 1 [MOD d] := (Nat.ModEq.refl _).mul hsq
      simpa using h1.symm.trans hpn
    have hkmod : (n / p) % d = p := by
      have hm : (n / p) % d = p % d := hkp
      rwa [Nat.mod_eq_of_lt hp_lt_d] at hm
    have hple : p ≤ n / p := by have := Nat.mod_le (n / p) d; omega
    exact ⟨hple, (Nat.modEq_iff_dvd' hple).1 hkp.symm⟩
  · left
    have hpi : p ^ (2 * j + 1) ≡ p [MOD d] := by
      rw [pow_succ, pow_mul]; simpa using (hsq.pow j).mul_right p
    have hnp : n ≡ p [MOD d] := hi.trans hpi
    have hple : p ≤ n := Nat.le_of_dvd (by omega) hpdiv
    exact (Nat.modEq_iff_dvd' hple).1 hnp.symm

/-- **Howe's criterion for Carmichael numbers of order two** (Howe 2000, Theorem 1):
a composite integer `n > 1` is a Carmichael number of order two iff `n` is squarefree and
for every `p ∣ n` and `r ∈ {1, 2}` there is `i` with `n ≡ p^i (mod p^r - 1)`. -/
theorem howe_criterion_order_two (n : ℕ) (hn : 1 < n) (hnc : ¬ n.Prime) :
    IsCarmichaelOfOrder 2 n ↔
      Squarefree n ∧
        ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          ∃ i : ℕ, n ≡ p ^ i [MOD p ^ r - 1] := by
  constructor
  · intro hc
    exact ⟨squarefree_of_carmichael_order_two hn hc,
      fun p hp r hr1 hr2 => forward_congruence_order_two hn hc hp hr1 hr2⟩
  · rintro ⟨hsf, hcond⟩
    refine ⟨hn, hnc, fun R _ _ hgen => ?_⟩
    classical
    haveI : NeZero n := ⟨by omega⟩
    obtain ⟨e0, he0, hp_e0⟩ := exists_idem_zmod n hsf
    let E : n.primeFactors → R := fun p => algebraMap (ZMod n) R (e0 p)
    have hE : CompleteOrthogonalIdempotents E := by
      simpa [E, Function.comp_def] using he0.map (algebraMap (ZMod n) R)
    let equiv := hE.ringEquivOfComm
    intro x y
    apply equiv.injective
    ext p
    simp only [map_pow, map_add, Pi.pow_apply, Pi.add_apply]
    let Cp := (hE.idem p).Corner
    let P : ℕ := (p : ℕ)
    by_cases hE0 : E p = 0
    · haveI : Subsingleton Cp := corner_subsingleton_of_eq_zero (hE.idem p) hE0
      exact Subsingleton.elim _ _
    · haveI : Nontrivial Cp := corner_nontrivial (hE.idem p) hE0
      have hpP : P.Prime := Nat.prime_of_mem_primeFactors p.2
      have hpdiv : P ∣ n := Nat.dvd_of_mem_primeFactors p.2
      haveI : Fact P.Prime := ⟨hpP⟩
      have hPE : (P : R) * E p = 0 := by
        have h1 : algebraMap (ZMod n) R ((P : ZMod n) * e0 p) = 0 := by
          rw [hp_e0 p, map_zero]
        simpa [E, P, map_mul, map_natCast] using h1
      have hP0 : (P : Cp) = 0 := by
        apply Subtype.ext
        rw [corner_natCast_val (hE.idem p) P, hPE]
        rfl
      letI : CharP Cp P := (CharP.charP_iff_prime_eq_zero hpP).2 hP0
      letI : Algebra (ZMod P) Cp := ZMod.algebra Cp P
      have hgenCp := corner_is_gen_le_two hE hgen p
      rcases branch_of_howe_mod hn hpP hpdiv (hcond p p.2 2 (by decide) (le_refl 2)) with
        hfull | ⟨hkp, hd⟩
      · have hf := frobenius_on_prime_component (by omega) hpdiv hfull Cp hgenCp
        rw [hf (equiv x p + equiv y p), add_pow_char, ← hf (equiv x p), ← hf (equiv y p)]
      · have hf := pow_eq_pow_p2_on_component hpdiv hkp hd Cp hgenCp
        rw [hf (equiv x p + equiv y p), add_pow_char_pow, ← hf (equiv x p), ← hf (equiv y p)]

end Williams.Algebra
