import RH.Primes.Tests.BinaryEndInteger

noncomputable section
open Real Finset MeasureTheory Disk.Binary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes (dLog)

namespace ElementaryRH
variable {J t : ℕ} (e : Fin (C J t) → ℤ)

def shifted : Set ℝ :=
  ⋃ i, Set.Ioc ((2:ℝ)^(e i) * z J t i.val) ((2:ℝ)^(e i) * z J t (i.val+1))

open scoped Classical in
def D (y : ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, if (p.val:ℝ) * exp (-y) ∈ shifted e then
    ((p.val:ℝ)-1) * log p.val / (p.val:ℝ)^2 else 0

def exceptional : Set ℝ :=
  {y | |log (X J t) - y| ≤ log (b t) ∧ log 2 + 32 * log (m J t) / m J t < D e y}

variable (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t)
include he

theorem mem_selected {y : ℝ} (hy : |log (X J t) - y| ≤ log (b t)) (p : Nat.Primes) :
    p ∈ selected J t e (exp (log (X J t) - y)) ↔ (p.val:ℝ) * exp (-y) ∈ shifted e := by
  classical
  have hx : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have hb : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  have scale : exp (log (X J t) - y) * p.val / X J t = (p.val:ℝ) * exp (-y) := by
    rw [sub_eq_add_neg, exp_add, exp_log hx]
    field_simp
  rw [selected, mem_filter, shifted, Set.mem_iUnion, scale]
  refine and_iff_right_of_imp ?_
  rintro ⟨i, _, hi⟩
  have bound : (p.val:ℝ) * exp (-y) ≤ b t := calc
    _ ≤ (2:ℝ)^e i * z J t (i.val+1) := hi
    _ ≤ (2:ℝ)^e i * 2 := mul_le_mul_of_nonneg_left
      ((log_le_log_iff (z_pos ..) (by norm_num)).mp (log_z_bounds J t i).2) (by positivity)
    _ = (2:ℝ)^(e i + 1) := (zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0) _).symm
    _ ≤ (2:ℝ)^(t:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by have := (he i).2; omega)
    _ = b t := by rw [zpow_natCast, b, Nat.cast_pow, Nat.cast_ofNat]
  have ey : exp y ≤ X J t * (b t:ℝ) := by
    rw [← exp_log hx, ← exp_log hb, ← exp_add, exp_le_exp]
    linarith only [(abs_le.mp hy).1]
  erw [primes, mem_subtype, mem_range, Nat.lt_succ_iff]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at bound
  have h := bound.trans (mul_le_mul_of_nonneg_left ey hb.le)
  rw [U]
  exact_mod_cast (h.trans_eq (by ring : (b t:ℝ) * (X J t * (b t:ℝ)) = (X J t:ℝ) * b t ^ 2))

theorem D_eq {y : ℝ} (hy : |log (X J t) - y| ≤ log (b t)) :
    D e y = ∑ p ∈ selected J t e (exp (log (X J t) - y)), dLog p := by
  classical
  unfold D
  rw [finsum_eq_sum_of_support_subset _ (s := selected J t e (exp (log (X J t) - y)))]
  · refine sum_congr rfl fun p hp => ?_
    rw [ite_eq_left ((mem_selected e he hy p).mp hp), dLog]
    ring
  · intro p hp
    apply (mem_selected e he hy p).mpr
    exact of_not_not fun hn => hp (ite_eq_right hn)

theorem length_eq : volume (exceptional e) = volume (bad J t e) := by
  have eq : exceptional e = (fun y => log (X J t) - y) ⁻¹' bad J t e := by
    ext y
    simp only [exceptional, bad, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, ← abs_le]
    refine and_congr_right fun hy => ?_
    rw [pass_iff (m_pos J t), not_le, D_eq e he hy]
  have reflect : (fun y => log (X J t) - y) =
      (log (X J t) + ·) ∘ ((-1:ℝ) * ·) := by ext; simp [sub_eq_add_neg]
  rw [eq, reflect, Set.preimage_comp, Real.volume_preimage_mul_left (by norm_num),
    measure_preimage_add]
  simp

omit he in
theorem checkScale_iff_equation6 (J t : ℕ) :
    checkScale J t = true ↔ ∀ e : Fin (C J t) → ℤ,
      (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume (exceptional e) < ENNReal.ofReal ((2:ℝ)^152 * log 2) := by
  have hc : (C₀:ℝ) = 2^152 := by exact_mod_cast (show C₀ = 2^152 by decide)
  rw [checkScale_iff, cap, hc]
  exact forall_congr' fun e => forall_congr' fun he => by rw [length_eq e he]

end ElementaryRH
