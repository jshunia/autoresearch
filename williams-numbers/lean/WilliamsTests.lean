import AstraWilliamsSwitch

/-!
# From condition (1.2) to the strong and enhanced tests

The two counting goals recorded by vincentmele on Prove2Me use condition (1.2).
Here we derive the local conclusions without assuming either count.
-/

namespace AstraShunia

open Finset

/-- Condition (1.2), including squarefree compositeness. -/
def Condition12 (n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬n.Prime ∧ ∀ p ∈ n.primeFactors,
    p % 24 = 11 ∧ (p ^ 2 - 1) ∣ (n - p)

theorem condition12_iff_full (n : ℕ) : Condition12 n ↔ FullWilliams n := by
  constructor
  · rintro ⟨hs, hn, hnp, h⟩
    have hn0 : n ≠ 0 := by omega
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hq' := h q (Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩)
    have h24 : q ^ 2 ≡ 1 [MOD 24] :=
      ((show q ≡ 11 [MOD 24] from hq'.1).pow 2).trans (by decide)
    have hn24 : n ≡ 11 [MOD 24] := by
      have hqn := (Nat.modEq_iff_dvd' (Nat.le_of_dvd (by omega) hd)).mpr hq'.2
      have hd24 : 24 ∣ q ^ 2 - 1 := (Nat.modEq_iff_dvd' (by nlinarith [hq.two_le])).mp h24.symm
      exact (hqn.symm.of_dvd hd24).trans hq'.1
    have hc : 2 ≤ n.primeFactors.card := by
      by_contra! hh
      have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩
      have hc' : n.primeFactors.card = 1 := by
        have := card_pos.mpr (show n.primeFactors.Nonempty from ⟨q, hqmem⟩)
        omega
      obtain ⟨p,hp⟩ := card_eq_one.mp hc'
      have hp' := Nat.prime_of_mem_primeFactors (hp.symm ▸ mem_singleton_self p :
        p ∈ n.primeFactors)
      have he := Nat.prod_primeFactors_of_squarefree hs
      rw [hp, prod_singleton] at he
      exact hnp (he ▸ hp')
    let M := ∏ p ∈ n.primeFactors, (p ^ 2 - 1)
    have hdM (p) (hp : p ∈ n.primeFactors) : p ^ 2 - 1 ∣ M :=
      dvd_prod_of_mem (fun p => p ^ 2 - 1) hp
    refine full_williams_of_split_moduli n.primeFactors n n M 0 (fun _ => 1)
      (Nat.prod_primeFactors_of_squarefree hs).symm hc
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, (h p hp).1⟩) ?_ hn24
      (Nat.ModEq.refl _) (by simp) ?_
    · exact dvd_trans ((Nat.modEq_iff_dvd' (by nlinarith [hq.two_le])).mp h24.symm)
        (hdM q (Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩))
    · intro p hp
      exact ⟨_, 1, (mul_one _).symm, Nat.coprime_one_right _, hdM p hp,
        (Nat.modEq_iff_dvd' (Nat.le_of_dvd hn0.bot_lt (Nat.dvd_of_mem_primeFactors hp))).mpr
          (h p hp).2, Or.inl rfl⟩
  · rintro ⟨hn, hnp, -, hs, -, -, h⟩
    refine ⟨hs, hn, hnp, fun p hp => ?_⟩
    obtain ⟨hp', hd, -⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨(h p hp' hd).1, (h p hp' hd).2.1⟩

/-- Integer Lucas sequence of the second kind. -/
def lucasV (P Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => P
  | k+2 => P * lucasV P Q (k+1) - Q * lucasV P Q k

/-- A single witness for each strong test, including both congruences
of the enhanced version. The first Selfridge discriminant is 5. -/
def PassesStrongEnhanced (n : ℕ) : Prop :=
  jacobiSym 5 n = -1 ∧ ∃ d e : ℕ, Odd d ∧ Odd e ∧ n + 1 = 4 * d ∧ n - 1 = 2 * e ∧
    (n : ℤ) ∣ 2 ^ e + 1 ∧
    ∀ P Q : ℤ, (P = 1 ∧ Q = -1) ∨ (P = 5 ∧ Q = 5) →
      jacobiSym Q n = -1 ∧ (n : ℤ) ∣ lucasV P Q (2*d) ∧
      (n : ℤ) ∣ lucasV P Q (n+1) - 2 * Q ∧
      (n : ℤ) ∣ Q ^ ((n+1)/2) - Q * jacobiSym Q n

theorem squarefree_dvd_int {n : ℕ} (hs : Squarefree n) {z : ℤ}
    (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ z) : (n : ℤ) ∣ z := by
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have hd := prod_primes_dvd (s := n.primeFactors) z.natAbs
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    (fun p hp => Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (h p hp)))
  rwa [Nat.prod_primeFactors_of_squarefree hs] at hd

private lemma symbols83 {p : ℕ} (hp : p % 240 = 83) :
    jacobiSym 2 p = -1 ∧ jacobiSym 5 p = -1 ∧ jacobiSym (-1) p = -1 := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right 2 ho, jacobiSym.mod_right 5 ho, jacobiSym.mod_right (-1) ho]
  norm_num
  rw [show p % 8 = 3 by omega, show p % 20 = 3 by omega, show p % 4 = 3 by omega]
  norm_num

private lemma jacobi_all {n : ℕ} (hs : Squarefree n) (ho : Odd n.primeFactors.card)
    {a : ℤ} (h : ∀ p ∈ n.primeFactors, jacobiSym a p = -1) : jacobiSym a n = -1 := by
  have hprod : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      jacobiSym a (∏ p ∈ s, p) = (-1) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      intro he
      have hm := he (mem_insert_self p s)
      have hm' : s ⊆ n.primeFactors := (subset_insert p s).trans he
      rw [prod_insert hp, card_insert_of_notMem hp, pow_succ', jacobiSym.mul_right' a
        (Nat.prime_of_mem_primeFactors hm).ne_zero
        (prod_ne_zero_iff.mpr fun i hi => (Nat.prime_of_mem_primeFactors (hm' hi)).ne_zero),
        h p hm, ih hm']
  simpa only [Nat.prod_primeFactors_of_squarefree hs, ho.neg_one_pow] using hprod _ (Subset.refl _)

private lemma euler83 {p n : ℕ} [Fact p.Prime] (hp : p % 240 = 83)
    (h : (p ^ 2 - 1) ∣ n - p) (hle : p ≤ n)
    {a : ℤ} (ha : jacobiSym a p = -1) : (a : ZMod p) ^ (n / 2) = -1 := by
  have hpow := legendreSym.eq_pow p a
  rw [jacobiSym.legendreSym.to_jacobiSym, ha] at hpow
  obtain ⟨k,hk⟩ := h
  have eq : n / 2 = (p / 2) * ((p + 1) * k + 1) := by
    rw [show p ^ 2 - 1 = (p + 1) * (p - 1) by simpa using Nat.sq_sub_sq p 1,
        show p - 1 = 2 * (p / 2) by omega] at hk
    have hpn : p = 2 * (p / 2) + 1 := by omega
    have hnn : n = 2 * (p / 2 * ((p + 1) * k + 1)) + 1 := by
      nlinarith [Nat.sub_add_cancel hle]
    omega
  rw [eq, pow_mul, ← hpow, Int.cast_neg, Int.cast_one]
  exact Odd.neg_one_pow (by
    rw [show p+1 = 2*((p+1)/2) by omega, mul_assoc]; exact ⟨_, rfl⟩)

private lemma trace_formula {K : Type*} [Field K] (P Q : ℤ) (a b : K)
    (hs : a + b = P) (hm : a * b = Q) (k : ℕ) :
    (lucasV P Q k : K) = a^k + b^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasV]; ring
  | one => simp [lucasV, hs]
  | more k ih ih' =>
    rw [lucasV, Int.cast_sub, Int.cast_mul, Int.cast_mul, ih', ih, ← hs, ← hm,
      pow_succ a (k+1), pow_succ b (k+1), pow_succ a, pow_succ b]
    ring

private lemma local_trace {p n : ℕ} [Fact p.Prime] (hp : p % 240 = 83)
    (hle : p ≤ n) (hd : p ^ 2 - 1 ∣ n - p) (P Q : ℤ)
    (hPQ : P ^ 2 - 4 * Q = 5) (hQ : jacobiSym Q p = -1) :
    (p : ℤ) ∣ lucasV P Q ((n+1)/2) ∧ (p : ℤ) ∣ lucasV P Q (n+1) - 2*Q := by
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  have h2 : (2 : K) ≠ 0 := by
    have : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (mt (CharP.cast_eq_zero_iff K p 2).mp this)
  have heuler : (5 : K) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p 5
    rw [jacobiSym.legendreSym.to_jacobiSym, (symbols83 hp).2.1] at he
    have h := congrArg f he.symm
    rw [map_pow, map_intCast, map_intCast, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
    exact h
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
  have hsp : s^p = -s := by
    calc
      s^p = s^(2*(p/2)+1) := congrArg (s ^ ·) (by omega)
      _ = -s := by rw [pow_succ, pow_mul, hs, heuler]; ring
  let a := ((P : K) + s)/2
  let b := ((P : K) - s)/2
  have hsum : a + b = P := by unfold a b; rw [← add_div, div_eq_iff h2]; ring
  have hprod : a * b = Q := by
    have hpq : (P : K)^2 - 4*Q = 5 := by
      have h := congrArg (Int.cast : ℤ → K) hPQ
      rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat] at h
      exact h
    unfold a b
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination hpq - hs
  have hf : (P : K)^p = P := by simpa only [map_pow, map_intCast, map_ofNat] using congrArg f (ZMod.pow_card (P : ZMod p))
  have htwo : (2 : K)^p = 2 := by simpa only [map_pow, map_intCast, map_ofNat] using congrArg f (ZMod.pow_card (2 : ZMod p))
  have ha : a^p = b := by
    unfold a b
    rw [div_pow, add_pow_char, hf, hsp, htwo, sub_eq_add_neg]
  have hb : b^p = a := by
    unfold a b
    rw [div_pow, sub_pow_char, hf, hsp, htwo, sub_neg_eq_add]
  have hswap (x y : K) (hx : x^p = y) (hy : y^p = x) : x^n = y := by
    obtain ⟨k, hk⟩ := hd
    by_cases h : x = 0
    · rw [← hx, h, zero_pow (by omega : n ≠ 0), zero_pow (by omega : p ≠ 0)]
    have hp2 : x^(p^2-1) = 1 := by
      apply mul_right_cancel₀ h
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by nlinarith [(Fact.out : p.Prime).two_le] : 1 ≤ p^2), sq, pow_mul, hx, hy]
    rw [← Nat.sub_add_cancel hle, hk, pow_add, pow_mul, hp2, one_pow, one_mul, hx]
  have hV : (lucasV P Q (n+1) : K) = 2 * Q := by
    rw [trace_formula P Q a b hsum hprod, pow_succ, pow_succ, hswap a b ha hb, hswap b a hb ha,
      ← hprod]
    ring
  have hn : n % 8 = 3 := by
    have h8 : 8 ∣ p^2-1 := by
      have h83 : p ≡ 3 [MOD 8] := by unfold Nat.ModEq; omega
      apply (Nat.modEq_iff_dvd' (by nlinarith [(Fact.out : p.Prime).two_le] : 1 ≤ p^2)).mp
      exact ((h83.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 8])).symm
    have h := (Nat.modEq_iff_dvd' hle).mpr (h8.trans hd)
    unfold Nat.ModEq at h
    omega
  have hpow : (Q : K)^((n+1)/2) = -(Q : K) := by
    have hq : (Q : K)^(n/2) = -1 := by simpa using congrArg f (euler83 hp hd hle hQ)
    rw [show (n+1)/2 = n/2+1 by omega, pow_succ, hq, neg_one_mul]
  constructor
  · apply (CharP.intCast_eq_zero_iff K p _).mp
    apply sq_eq_zero_iff.mp
    rw [trace_formula P Q a b hsum hprod]
    rw [trace_formula P Q a b hsum hprod, show n+1 = (n+1)/2 * 2 by omega,
        pow_mul, pow_mul] at hV
    rw [← hprod, mul_pow] at hpow
    rw [← hprod] at hV
    linear_combination hV + 2 * hpow
  · apply (CharP.intCast_eq_zero_iff K p _).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hV, sub_self]

/-- Lemma 6.4. Both parameter pairs have the same strong Lucas index. -/
theorem strong_enhanced_of_83 {n : ℕ} (hc : Condition12 n)
    (h83 : ∀ p ∈ n.primeFactors, p % 240 = 83) : PassesStrongEnhanced n := by
  obtain ⟨hn, -, -, hs, ho, h24, -⟩ := (condition12_iff_full n).mp hc
  have hn24 : n % 24 = 11 := h24
  have hs5 := jacobi_all hs ho (fun p hp => (symbols83 (h83 p hp)).2.1)
  refine ⟨hs5, (n+1)/4, n/2, Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega),
    by omega, by omega, squarefree_dvd_int hs ?_, ?_⟩
  · intro p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hle := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_primeFactors hp)
    have hpow := euler83 (h83 p hp) (hc.2.2.2 p hp).2 hle (symbols83 (h83 p hp)).1
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add, Int.cast_pow, hpow, Int.cast_one, neg_add_cancel]
  · intro P Q hPQ
    have hdisc : P^2 - 4*Q = 5 := by rcases hPQ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have hq (p) (hp : p ∈ n.primeFactors) : jacobiSym Q p = -1 := by
      rcases hPQ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (symbols83 (h83 p hp)).2.2
      · exact (symbols83 (h83 p hp)).2.1
    have hj := jacobi_all hs ho hq
    have htr (p) (hp : p ∈ n.primeFactors) := by
      haveI : Fact (Nat.Prime p) := ⟨Nat.prime_of_mem_primeFactors hp⟩
      exact local_trace (h83 p hp) (Nat.le_of_dvd (by omega : 0 < n)
        (Nat.dvd_of_mem_primeFactors hp)) (hc.2.2.2 p hp).2 P Q hdisc (hq p hp)
    rw [show 2*((n+1)/4) = (n+1)/2 by omega]
    refine ⟨hj, squarefree_dvd_int hs (fun p hp => (htr p hp).1),
      squarefree_dvd_int hs (fun p hp => (htr p hp).2), squarefree_dvd_int hs ?_⟩
    intro p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hle := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_primeFactors hp)
    have hpow := euler83 (h83 p hp) (hc.2.2.2 p hp).2 hle (hq p hp)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [hj, show (n+1)/2 = n/2+1 by omega, Int.cast_sub, Int.cast_pow, Int.cast_mul,
      pow_succ, hpow, Int.cast_neg, Int.cast_one, mul_comm (-1 : ZMod p), sub_self]

end AstraShunia
