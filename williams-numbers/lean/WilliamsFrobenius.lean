import WilliamsResults

/-!
# Quadratic Frobenius tests (Corollary 1.8)

We represent a congruence modulo n in ℤ[√d] by divisibility of the difference
by n. The proof uses the two coordinates, so it also works for d = 5 in
Khashin's earlier test. Neither counting estimate enters the local argument.
-/
namespace AstraShunia

open Classical Finset

private lemma local_conjugation {n p : ℕ} [Fact p.Prime] {d : ℤ}
    (hp : p % 24 = 11) (hle : p ≤ n) (hd : p^2 - 1 ∣ n - p)
    (hj : jacobiSym d p = -1) (z : Zsqrtd d) :
    (↑(p : ℤ) : Zsqrtd d) ∣ z^n - star z := by
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  have he : (d : K) ^ (p / 2) = -1 := by
    have h := legendreSym.eq_pow p d
    rw [jacobiSym.legendreSym.to_jacobiSym, hj] at h
    simpa only [map_pow, map_intCast, map_neg, map_one, Int.cast_neg, Int.cast_one] using congrArg f h.symm
  have h2 : (2 : K) ≠ 0 := by
    have hh : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (mt (CharP.cast_eq_zero_iff K p 2).mp hh)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (d : K) (by decide : 0 < 2)
  have hu0 : u ≠ 0 := by
    intro h
    rw [← hu, h, zero_pow (by decide : 2 ≠ 0), zero_pow (by omega : p / 2 ≠ 0)] at he
    exact neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0) he.symm
  have hup : u ^ p = -u := by
    calc
      u^p = u^(2*(p/2)+1) := congrArg (u ^ ·) (by omega)
      _ = -u := by rw [pow_succ, pow_mul, hu, he, neg_one_mul]
  let φ : Zsqrtd d →+* K := Zsqrtd.lift ⟨u, by rwa [← sq]⟩
  have hφ (w : Zsqrtd d) : φ w = (w.re : K) + w.im * u := rfl
  have fix (x : ℤ) : (x : K)^p = x := by
    simpa only [map_pow, map_intCast] using congrArg f (ZMod.pow_card (x : ZMod p))
  have conjugate (w : Zsqrtd d) : (φ w)^p = φ (star w) := by
    rw [hφ, add_pow_char, mul_pow, fix, fix, hup, hφ, Zsqrtd.re_star, Zsqrtd.im_star,
      Int.cast_neg, mul_neg, neg_mul]
  have hn : (φ z)^n = φ (star z) := by
    by_cases h : φ z = 0
    · rw [← conjugate, h, zero_pow (by omega : n ≠ 0), zero_pow (by omega : p ≠ 0)]
    have hper : (φ z)^(p^2-1) = 1 := by
      apply mul_right_cancel₀ h
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by nlinarith [(Fact.out : p.Prime).two_le] : 1 ≤ p^2),
        sq, pow_mul, conjugate, conjugate, star_star]
    obtain ⟨k, hk⟩ := hd
    rw [← Nat.sub_add_cancel hle, hk, pow_add, pow_mul, hper, one_pow, one_mul, conjugate]
  let w := z^n - star z
  have hw : φ w = 0 := by unfold w; rw [map_sub, map_pow, hn, sub_self]
  have hw' : φ (star w) = 0 := by rw [← conjugate, hw, zero_pow (by omega : p ≠ 0)]
  rw [hφ] at hw
  rw [hφ, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg] at hw'
  apply (Zsqrtd.intCast_dvd (p : ℤ) w).mpr
  constructor
  · apply (CharP.intCast_eq_zero_iff K p w.re).mp
    apply (mul_eq_zero.mp (show 2 * (w.re : K) = 0 by linear_combination hw + hw')).resolve_left h2
  · apply (CharP.intCast_eq_zero_iff K p w.im).mp
    have hm : 2 * u * (w.im : K) = 0 := by linear_combination hw - hw'
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero h2 hu0)

/-- Every prime factor acts by conjugation, and squarefreeness lifts both coordinates. -/
theorem quadratic_conjugation {n : ℕ} (h : Condition12 n) {d : ℤ}
    (hj : ∀ p ∈ n.primeFactors, jacobiSym d p = -1) (z : Zsqrtd d) :
    (↑(n : ℤ) : Zsqrtd d) ∣ z^n - star z := by
  have loc (p : ℕ) (hp : p ∈ n.primeFactors) := by
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨h24, hd⟩ := h.2.2.2 p hp
    exact (Zsqrtd.intCast_dvd (p : ℤ) _).mp
      (local_conjugation h24 (Nat.le_of_dvd (by have := h.2.1; omega)
        (Nat.dvd_of_mem_primeFactors hp)) hd (hj p hp) z)
  exact (Zsqrtd.intCast_dvd (n : ℤ) _).mpr
    ⟨squarefree_dvd_int h.1 (fun p hp => (loc p hp).1),
     squarefree_dvd_int h.1 (fun p hp => (loc p hp).2)⟩

/-- The first parameters have negative Jacobi symbol. We include the
base-5 Fermat screen used in Underwood's computations and both quadratic
congruences, at d = −1 and a = 0. -/
def BothFrobenius (n : ℕ) : Prop :=
  let z : Zsqrtd (-1) := ⟨2, 1⟩
  Odd n ∧ ¬IsSquare n ∧ jacobiSym (-1) n = -1 ∧ jacobiSym (-4) n = -1 ∧
  n.Coprime 20 ∧ (n : ℤ) ∣ 5^(n-1) - 1 ∧
  (↑(n : ℤ) : Zsqrtd (-1)) ∣ z^n - star z ∧
  (↑(n : ℤ) : Zsqrtd (-1)) ∣ z^(n+1) - 5

private lemma symbol_neg_one {n : ℕ} (h : n % 24 = 11) : jacobiSym (-1) n = -1 := by
  rw [jacobiSym.mod_right (-1) (show Odd n from Nat.odd_iff.mpr (by omega))]
  norm_num
  rw [show n % 4 = 3 by omega]
  norm_num

/-- Corollary 1.8, including the preliminary gcd, nonsquare and Fermat checks. -/
theorem both_frobenius_of_condition {n : ℕ} (h : Condition12 n) : BothFrobenius n := by
  have hn := (williams_consequences n h).1
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  let z : Zsqrtd (-1) := ⟨2, 1⟩
  have hconj := quadratic_conjugation h (d := -1)
    (fun p hp => symbol_neg_one (h.2.2.2 p hp).1)
  have h5 : ¬ 5 ∣ n := by
    intro hd
    have hmod := (h.2.2.2 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hd, h.1.ne_zero⟩)).1
    omega
  have hcop := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
  refine ⟨ho, ?_, symbol_neg_one hn, ?_, ?_, ?_, hconj z, ?_⟩
  · intro hs
    obtain ⟨b, hb⟩ := hs.exists_sq n
    have hh : b^2 % 4 = 3 := by rw [← hb]; omega
    rw [sq, Nat.mul_mod] at hh
    have : b % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases b % 4 <;> norm_num at hh
  · rw [show (-4 : ℤ) = -1 * 2^2 by decide, jacobiSym.mul_left,
      symbol_neg_one hn, jacobiSym.pow_left]
    rw [jacobiSym.mod_right 2 ho]
    norm_num
    rw [show n % 8 = 3 by omega]
    norm_num
  · exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_two_right.mpr ho).pow_right 2, hcop⟩
  · have hcancel : IsCoprime (n : ℤ) 5 := by simpa using hcop.isCoprime
    apply hcancel.dvd_of_dvd_mul_right
    rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel (le_of_lt h.2.1)]
    apply (Zsqrtd.intCast_dvd_intCast (d := -1) _ _).mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, star_ofNat] using hconj 5
  · have hnorm : star z * z = 5 := by
      rw [mul_comm, Zsqrtd.mul_star]
      norm_num
    change (↑(n : ℤ) : Zsqrtd (-1)) ∣ z^(n+1) - 5
    rw [pow_succ, ← hnorm, ← sub_mul]
    exact dvd_mul_of_dvd_left (hconj z) z

/-- The earlier Khashin rule uses 5, since the only smaller odd prime is 3. -/
theorem khashin_early_of_83 {n : ℕ} (h : Condition12 n)
    (h83 : ∀ p ∈ n.primeFactors, p % 240 = 83) :
    jacobiSym 3 n = 1 ∧ jacobiSym 5 n = -1 ∧
      (↑(n : ℤ) : Zsqrtd 5) ∣ (⟨1, 1⟩ : Zsqrtd 5)^n - ⟨1, -1⟩ := by
  have hn := (williams_consequences n h).1
  refine ⟨?_, (strong_enhanced_of_83 h h83).1, ?_⟩
  · rw [jacobiSym.mod_right 3 (show Odd n from Nat.odd_iff.mpr (by omega))]
    norm_num
    rw [show n % 12 = 11 by omega]
    norm_num
  · refine quadratic_conjugation h (d := 5) ?_ ⟨1, 1⟩
    intro p hp
    have he := h83 p hp
    rw [jacobiSym.mod_right 5 (show Odd p from Nat.odd_iff.mpr (by omega))]
    norm_num
    rw [show p % 20 = 3 by omega]
    norm_num

/-- Transfer the first count to simultaneous Frobenius pseudoprimes. -/
theorem frobenius_count (h : Prove2Me.Goal1) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        Prove2Me.WilliamsNumber n ∧ BothFrobenius n)).card : ℝ) := by
  obtain ⟨c, hc, T₀, hT⟩ := h.1
  refine ⟨c, hc, T₀, fun T ht => (hT T ht).trans (Nat.cast_le.mpr
    (card_le_card (monotone_filter_right _ ?_)))⟩
  exact fun n _ hn => ⟨(h.2 n hn).2.1, both_frobenius_of_condition hn⟩

end AstraShunia
