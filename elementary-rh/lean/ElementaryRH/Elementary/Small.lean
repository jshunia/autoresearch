import ElementaryRH.Elementary.Steps

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y t h d A T : ℝ} {k n : ℕ}

theorem begin_step (hd : 0 < d) (hn : 24 < n * drop d) (hx : 0 ≤ x) :
    ∃ u ∈ Set.Icc x (x+n*width d), -d ≤ resid u := by
  have p := width_pos hd
  by_contra! h
  have grow (k : ℕ) (hk : k ≤ n) : k * drop d ≤ balance x - balance (x+k*width d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (↑(k+1):ℝ) ≤ n) p.le
      have e := h (x+(k+1:ℕ)*width d)
        ⟨le_add_of_nonneg_right (by positivity),add_le_add_right a _⟩
      rw [Nat.cast_add_one,add_mul,one_mul,← add_assoc] at e
      rw [Nat.cast_add_one,add_mul,one_mul,add_mul,one_mul,← add_assoc]
      linarith [ih (Nat.le_of_succ_le hk),step_low hd e.le]
  linarith [grow n le_rfl,abs_le.mp (balance_bound hx),abs_le.mp
    (balance_bound (show 0 ≤ x+n*width d by positivity))]

theorem transition_step (hd : 0 < d) (hu : d ≤ 1) (hn : 24 < n*drop d) (hx : 0 ≤ x)
    (hl : -d ≤ resid x) :
    ∃ u, x ≤ u ∧ u+width d ≤ x+(n+1:ℝ)*width d ∧ -d ≤ resid u ∧ resid (u+width d) ≤ d := by
  have p := width_pos hd
  by_contra! h
  have high (k : ℕ) (hk : k ≤ n) : d ≤ resid (x+k*width d+width d) := by
    have aux (i : ℕ) (hi : i ≤ n) (hs : -d ≤ resid (x+i*width d)) :
        d ≤ resid (x+i*width d+width d) := by
      apply le_of_lt (h _ (le_add_of_nonneg_right (by positivity)) _ hs)
      linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ n) p.le]
    induction k with
    | zero => exact aux 0 hk (by simpa using hl)
    | succ k ih =>
      apply aux (k+1) hk
      rw [Nat.cast_add_one,add_mul,one_mul,← add_assoc]
      exact (by linarith : -d ≤ d).trans (ih (Nat.le_of_succ_le hk))
  have grow (k : ℕ) (hk : k ≤ n) :
      k*drop d ≤ balance (x+k*width d+width d) - balance (x+width d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := step_high hd hu (high k (Nat.le_of_succ_le hk))
      rw [Nat.cast_add_one,add_mul,one_mul,add_mul,one_mul,← add_assoc]
      linarith only [ih (Nat.le_of_succ_le hk),e]
  linarith [grow n le_rfl,abs_le.mp (balance_bound (show 0 ≤ x+width d by positivity)),abs_le.mp
    (balance_bound (show 0 ≤ x+n*width d+width d by positivity))]

theorem small_interval (hd : 0 < d) (hu : d ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, 0 ≤ x → ∃ u, x ≤ u ∧ u + width d ≤ x+L ∧
      ∀ t ∈ Set.Icc u (u+width d), |resid t| ≤ 2*d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (24/drop d)
  have a := (div_lt_iff₀ (drop_pos hd)).mp hn
  have p := width_pos hd
  refine ⟨(2*n+1:ℝ)*width d,by positivity,fun x hx => ?_⟩
  obtain ⟨s,hs,i⟩ := begin_step hd a hx
  obtain ⟨u,ht,hl,b,c⟩ := transition_step hd hu a (hx.trans hs.1) i
  exact ⟨u,hs.1.trans ht,by linarith [hs.2],fun _ => step_small hd hu b c⟩

end ElementaryRH.Selberg
