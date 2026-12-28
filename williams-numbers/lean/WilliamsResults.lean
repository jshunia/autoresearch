import Prove2Me.Goals
import WilliamsCongruences

/-!
# Counting and limit deductions

The analytic estimates enter as explicit arguments. In particular the local
proof of the strong tests does not need a formal definition of the weaker
test used in the second goal on Prove2Me.
-/
namespace AstraShunia

open Classical Filter Finset Polynomial Topology

theorem williams_consequences (n : ℕ) (h : Condition12 n) :
    n % 24 = 11 ∧ Prove2Me.WilliamsNumber n ∧ Odd n.primeFactors.card := by
  obtain ⟨hn, hnp, ho, hs, hk, h24, hl⟩ := (condition12_iff_full n).mp h
  refine ⟨h24, ⟨ho, hs, hn, hnp, fun p hp => ?_⟩, hk⟩
  exact (hl p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).2.2

/-- The power lower bound for the first goal and that for the second can
use the same exponent. No numerical value of c is inferred. -/
theorem strengthen_count {B : ℕ → Prop} (h : Prove2Me.Goal2 B) :
    ∃ c : ℝ, 0 < c ∧
      (∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        T ^ c ≤ (((range (⌊T⌋₊ + 1)).filter Condition12).card : ℝ)) ∧
      ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ r % 4 = 1) →
        ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          T ^ c ≤ (((range (⌊T⌋₊ + 1)).filter (fun n : ℕ => Condition12 n ∧
            (∀ p ∈ n.primeFactors, p % 240 = 83) ∧ PassesStrongEnhanced n ∧
            ∀ r ∈ insert 5 R, ((X : (ZMod n)[X])^r - 1) ∣ (X-1)^n - (X^n-1) ∧
              (n^2+1) % r = 0)).card : ℝ) := by
  obtain ⟨c, hc, H⟩ := h
  refine ⟨c, hc, ?_, ?_⟩
  · obtain ⟨T₀, hT⟩ := H ∅ (by simp)
    exact ⟨T₀, fun T h₀ => (hT T h₀).trans (Nat.cast_le.mpr
      (card_le_card (monotone_filter_right _ (fun _ _ hn => hn.1))))⟩
  · intro R hR
    obtain ⟨T₀, hT⟩ := H R hR
    refine ⟨T₀, fun T h₀ => (hT T h₀).trans (Nat.cast_le.mpr
      (card_le_card (monotone_filter_right _ ?_)))⟩
    rintro n _ ⟨h₁,h₂,-,h₃⟩
    exact ⟨h₁,h₂,strong_enhanced_of_83 h₁ h₂,h₃⟩

theorem both_goals_of_second {B : ℕ → Prop} (h : Prove2Me.Goal2 B) :
    Prove2Me.Goal1 ∧ Prove2Me.Goal2 PassesStrongEnhanced := by
  obtain ⟨c, hc, h₁, h₂⟩ := strengthen_count h
  exact ⟨⟨⟨c,hc,h₁⟩,williams_consequences⟩, ⟨c,hc,h₂⟩⟩

/-- In the case n ≡ 3 mod 4 the exponent in the strong base-2 test is odd.
We record the negative sign that holds for this family. -/
def FibonacciMR (n : ℕ) : Prop :=
  (n % 10 = 3 ∨ n % 10 = 7) ∧
  (∃ e : ℕ, Odd e ∧ n - 1 = 2 * e ∧ n ∣ 2 ^ e + 1) ∧ n ∣ Nat.fib (n + 1)

private lemma lucasV_fib (k : ℕ) :
    lucasV 1 (-1) k = 2 * (Nat.fib (k+1) : ℤ) - Nat.fib k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lucasV]
  | one => norm_num [lucasV, Nat.fib]
  | more k ih ih' =>
    rw [lucasV, ih', ih, Nat.fib_add_two (n := k+1), Nat.fib_add_two (n := k)]
    push_cast
    ring

/-- Corollary 1.7. The strong Lucas witness for (1,−1) divides out
of the Fibonacci doubling formula at the index n+1. -/
theorem fibonacci_mr_of_83 {n : ℕ} (hc : Condition12 n)
    (h83 : ∀ p ∈ n.primeFactors, p % 240 = 83) : FibonacciMR n := by
  obtain ⟨-, d, e, -, he, hd, hn, hpow, hLucas⟩ := strong_enhanced_of_83 hc h83
  refine ⟨?_, ⟨e, he, hn, by exact_mod_cast hpow⟩, ?_⟩
  · have h3 : ∀ p ∈ n.primeFactors, p ≡ 3 [MOD 10] := by
      intro p hp
      have := h83 p hp
      unfold Nat.ModEq
      omega
    have hprod := Nat.ModEq.prod h3
    obtain ⟨k, hk⟩ := (williams_consequences n hc).2.2
    rw [Nat.prod_primeFactors_of_squarefree hc.1, prod_const, hk] at hprod
    unfold Nat.ModEq at hprod
    rw [hprod]
    clear hprod hk
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add, Nat.mul_mod]
      rcases ih with hi | hi <;> rw [hi] <;> decide
  · have hV := (hLucas 1 (-1) (Or.inl ⟨rfl, rfl⟩)).2.1
    rw [lucasV_fib] at hV
    rw [hd, show 4*d = 2*(2*d) by ring, Nat.fib_two_mul]
    apply dvd_mul_of_dvd_right
    have hle : Nat.fib (2*d) ≤ 2 * Nat.fib (2*d+1) := by
      have := Nat.fib_le_fib_succ (n := 2*d)
      omega
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hle]
    push_cast
    exact hV

/-- The count in Corollary 1.7 follows from the second count at R = ∅. -/
theorem fibonacci_mr_count {B : ℕ → Prop} (h : Prove2Me.Goal2 B) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        Prove2Me.WilliamsNumber n ∧ FibonacciMR n)).card : ℝ) := by
  obtain ⟨c, hc, H⟩ := h
  obtain ⟨T₀, hT⟩ := H ∅ (by simp)
  refine ⟨c, hc, T₀, fun T ht => (hT T ht).trans (Nat.cast_le.mpr
    (card_le_card (monotone_filter_right _ ?_)))⟩
  exact fun n _ hn => ⟨(williams_consequences n hn.1).2.1, fibonacci_mr_of_83 hn.1 hn.2.1⟩

/-- Output of the construction needed for the last step of Theorem 1.6.
No primality test or polynomial congruence is included in the input. -/
structure AssemblySequence (A θ : ℝ) (n r t : ℕ → ℕ) : Prop where
  residues : ∀ i, Residues (n i) (r i) (t i)
  unbounded : Tendsto r atTop atTop
  below : ∀ i, Real.logb 2 (n i) < θ * (r i : ℝ) ^ A⁻¹
  limit : Tendsto (fun i => Real.logb 2 (n i) / (r i : ℝ) ^ A⁻¹) atTop (𝓝 θ)

def GrowingPair (A : ℝ) (n r : ℕ) : Prop :=
  FullWilliams n ∧ r.Prime ∧ (Real.logb 2 n)^A < (r : ℝ) ∧ r ∣ n^2 + 1 ∧
  (∃ t, ∀ p ∈ n.primeFactors, p % 240 = 83 ∧ p ≡ t [MOD r]) ∧
  PassesStrongEnhanced n ∧ ((X : (ZMod n)[X])^r - 1) ∣ (X-1)^n - (X^n-1)

theorem growing_of_assembly {A θ : ℝ} (hA : 1 ≤ A) (hθ : θ ≤ 1)
    {n r t : ℕ → ℕ} (s : AssemblySequence A θ n r t) :
    {u : ℕ × ℕ | GrowingPair A u.1 u.2}.Infinite ∧
    (∀ i, GrowingPair A (n i) (r i)) ∧
    (∀ i, Real.logb 2 (n i) / (r i : ℝ) ^ A⁻¹ < θ) ∧
    Tendsto (fun i => Real.logb 2 (n i) / (r i : ℝ) ^ A⁻¹) atTop (𝓝 θ) := by
  have hA' : 0 < A := by linarith
  have hpos (i : ℕ) : 0 < (r i : ℝ) ^ A⁻¹ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (s.residues i).prime.pos) _
  have hall (i : ℕ) : GrowingPair A (n i) (r i) := by
    have h := s.residues i
    have hlog := Real.logb_pos (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast h.full.2.1 : (1:ℝ) < n i)
    have hlt := (s.below i).trans_le (mul_le_of_le_one_left (hpos i).le hθ)
    have hpow := Real.rpow_lt_rpow hlog.le hlt hA'
    rw [Real.rpow_inv_rpow (Nat.cast_nonneg _) hA'.ne'] at hpow
    exact ⟨(condition12_iff_full _).mp h.full, h.prime, hpow, h.square,
      ⟨t i,h.factors⟩, strong_enhanced_of_83 h.full (fun p hp => (h.factors p hp).1), h.agrawal⟩
  refine ⟨?_, hall, fun i => (div_lt_iff₀ (hpos i)).mpr (s.below i), s.limit⟩
  apply Set.Infinite.of_image Prod.snd
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨i, hi⟩ := (tendsto_atTop.mp s.unbounded (b+1)).exists
  exact ⟨r i, ⟨(n i,r i), hall i, rfl⟩, hi⟩

end AstraShunia
