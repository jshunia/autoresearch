import ElementaryRH.Mixture.Finite
import ElementaryRH.Mixture.Placement

noncomputable section
open Real Filter Chebyshev Disk.Binary

namespace ElementaryRH

def decay (Y : ℝ) : ℝ := exp (-Y/2)

theorem decay_pos (Y : ℝ) : 0 < decay Y := exp_pos _
theorem decay_le {Y : ℝ} (h : 0 ≤ Y) : decay Y ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)
theorem decay_sq (Y : ℝ) : decay Y ^ 2 = exp (-Y) := by
  rw [decay,sq, ← exp_add,add_halves]
theorem decay_mul (Y : ℝ) : exp Y * decay Y ^ 2 = 1 := by
  rw [decay_sq,← exp_add,add_neg_cancel,exp_zero]

namespace Placement

variable {Y D S Z : ℝ} {J t : ℕ} (p : Placement Y D S Z J t)
include p

theorem Z_one : 1 ≤ Z := p.center.trans p.scale
theorem Z_pos : 0 < Z := zero_lt_one.trans_le p.Z_one

theorem centered : |log (X J t) - Y| ≤ log (b t) := by
  simpa using p.cover 0 ⟨neg_nonpos.mpr p.delay,p.delay⟩

theorem log_b_le : log (b t) ≤ Y := by
  have h := (abs_le.mp p.centered).2
  rw [log_X] at h
  nlinarith [log_natCast_nonneg (b t)]

theorem log_U_le : log (U J t) ≤ 4 * Z := by
  rw [log_U]
  linarith [(abs_le.mp p.centered).2, p.log_b_le,p.scale]

theorem log_m_le : log (m J t) ≤ 2*Z := by
  have h := (abs_le.mp p.centered).2
  rw [log_X] at h
  rw [m,Nat.cast_pow,log_pow]
  nlinarith [p.log_b_le,p.scale,log_natCast_nonneg (b t)]

theorem scaled_X : (X J t:ℝ) * decay Y ^ 2 ≤ b t ∧
    1 ≤ (X J t:ℝ) * decay Y ^ 2 * b t := by
  have hp : (0:ℝ) < X J t := by exact_mod_cast X_pos J t
  have hb : (0:ℝ) < b t := by exact_mod_cast b_pos t
  have h₁ := exp_le_exp.mpr (abs_le.mp p.centered).2
  have h₂ := exp_le_exp.mpr (abs_le.mp p.centered).1
  rw [sub_eq_add_neg,exp_add,exp_log hp,exp_log hb] at h₁
  rw [sub_eq_add_neg,exp_add,exp_log hp,exp_neg (log _),exp_log hb] at h₂
  rw [decay_sq]
  exact ⟨h₁,(div_le_iff₀ hb).mp (by rw [one_div]; exact h₂)⟩

theorem scaled_U : (U J t:ℝ) * decay Y ^ 2 ≤ Z^48 := by
  have hb : 0 ≤ (b t:ℝ) := by positivity
  calc
    _ = (X J t:ℝ) * decay Y ^ 2 * (b t:ℝ)^2 := by rw [U,Nat.cast_mul,Nat.cast_pow]; ring
    _ ≤ b t * (b t:ℝ)^2 := mul_le_mul_of_nonneg_right p.scaled_X.1 (by positivity)
    _ = (b t:ℝ)^3 := by ring
    _ ≤ (Z^16)^3 := pow_le_pow_left₀ hb p.cost _
    _ = _ := by rw [← pow_mul]

theorem scaled_C : (C J t:ℝ) * decay Y ^ 2 ≤ Z^80 := by
  calc
    _ = (X J t:ℝ) * decay Y ^ 2 * (b t:ℝ)^4 := by rw [C,Nat.cast_mul,Nat.cast_pow]; ring
    _ ≤ b t * (b t:ℝ)^4 := mul_le_mul_of_nonneg_right p.scaled_X.1 (by positivity)
    _ = (b t:ℝ)^5 := by ring
    _ ≤ (Z^16)^5 := pow_le_pow_left₀ (by positivity) p.cost _
    _ = _ := by rw [← pow_mul]

theorem scaled_sqrt_U : √(U J t:ℝ) * decay Y ≤ Z^24 := by
  have h : (√(U J t:ℝ) * decay Y)^2 ≤ (Z^24)^2 := by
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← pow_mul]
    exact p.scaled_U
  exact le_of_sq_le_sq h (by positivity)

theorem inv_C : 1 / (C J t:ℝ) ≤ decay Y ^ 2 := by
  have hc : (0:ℝ) < C J t := by exact_mod_cast C_pos J t
  rw [div_le_iff₀ hc, C,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ _ := p.scaled_X.2
    _ ≤ (X J t:ℝ) * decay Y ^ 2 * (b t:ℝ)^4 := by
      have h : 1 ≤ (b t:ℝ) := by exact_mod_cast b_pos t
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by positivity)
    _ = _ := by ring

theorem inv_X : 1 / (X J t:ℝ) ≤ (b t:ℝ) * decay Y ^ 2 := by
  have hx : (0:ℝ) < X J t := by exact_mod_cast X_pos J t
  rw [div_le_iff₀ hx]
  exact p.scaled_X.2.trans_eq (by ring)

theorem small_prime : (b t:ℝ)^2 / X J t ≤ Z^48 * decay Y^2 := by
  calc
    _ = (b t:ℝ)^2 * (1 / (X J t:ℝ)) := by rw [← mul_div_assoc,mul_one]
    _ ≤ (b t:ℝ)^2 * (b t * decay Y^2) := mul_le_mul_of_nonneg_left p.inv_X (by positivity)
    _ = (b t:ℝ)^3 * decay Y^2 := by ring
    _ ≤ (Z^16)^3 * decay Y^2 := by gcongr; exact p.cost
    _ = _ := by rw [← pow_mul]

theorem entry : maxEntry J t ≤ 4 * Z^49 * decay Y ^ 2 := by
  have hz := p.Z_pos
  rw [maxEntry]
  refine (mul_le_mul p.log_U_le p.small_prime (by positivity) (by positivity)).trans_eq ?_
  ring

end Placement
end ElementaryRH
