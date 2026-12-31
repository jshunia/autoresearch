import ElementaryRH.Mixture.Cost

noncomputable section
open Real Filter Chebyshev Disk.Binary

namespace ElementaryRH
namespace Placement

set_option exponentiation.threshold 2048
variable {Y D S Z : ℝ} {J t : ℕ} (p : Placement Y D S Z J t)
include p

theorem inv_m : 1 / (m J t:ℝ) ≤ Z^808 * decay Y := by
  have hz := p.Z_pos
  have hb : (0:ℝ) < b t := by exact_mod_cast b_pos t
  have hm : (0:ℝ) < m J t := by exact_mod_cast m_pos J t
  have he := decay_pos Y
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (b t:ℝ)^100 * (1 / (X J t:ℝ)) := by
      rw [X,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
      field_simp
    _ ≤ (b t:ℝ)^100 * (b t * decay Y^2) :=
      mul_le_mul_of_nonneg_left p.inv_X (by positivity)
    _ = (b t:ℝ)^101 * decay Y ^ 2 := by ring
    _ ≤ (Z^16)^101 * decay Y ^ 2 := by gcongr; exact p.cost
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul]

theorem slack : priceSlack J t ≤ 64 * Z^809 * decay Y := by
  have hz := p.Z_pos
  rw [priceSlack,div_eq_mul_one_div]
  calc
    _ ≤ 32 * (2*Z) * (Z^808 * decay Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left p.log_m_le (by norm_num)) p.inv_m
        (by positivity) (by positivity)
    _ = _ := by ring

theorem variance_cost : 2 * C J t * maxEntry J t ^ 2 ≤ (8*Z^809*decay Y)^2 := by
  have hz := p.Z_pos
  calc
    _ ≤ 2*(C J t:ℝ)*(4*Z^49*decay Y^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (maxEntry_nonneg ..) p.entry _) (by positivity)
    _ = 32*((C J t:ℝ)*decay Y^2)*Z^98*decay Y^2 := by ring
    _ ≤ 32*Z^80*Z^98*decay Y^2 := by gcongr; exact p.scaled_C
    _ = 32*Z^178*decay Y^2 := by ring
    _ ≤ 64*Z^1618*decay Y^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (pow_le_pow_right₀ p.Z_one
        (by decide : 178 ≤ 1618)) (by positivity) (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

theorem aggregate : U J t * maxEntry J t ≤ 4 * Z^97 := by
  have hz := p.Z_pos
  calc
    _ ≤ U J t * (4 * Z^49 * decay Y ^ 2) := mul_le_mul_of_nonneg_left p.entry (by positivity)
    _ = 4 * Z^49 * ((U J t:ℝ) * decay Y ^ 2) := by ring
    _ ≤ 4 * Z^49 * Z^48 := mul_le_mul_of_nonneg_left p.scaled_U (by positivity)
    _ = _ := by ring

theorem nonprime_cost {A : ℝ} (ha : 0 ≤ A) (h : ∀ x, ψ x - θ x ≤ A * √x) :
    (ψ (U J t) - θ (U J t)) * ((b t:ℝ)^2/X J t) ≤ A * Z^809 * decay Y := by
  have hz := p.Z_pos
  have he := decay_pos Y
  calc
    _ ≤ A * √(U J t:ℝ) * (Z^48 * decay Y^2) :=
      mul_le_mul (h _) p.small_prime (by positivity) (by positivity)
    _ = A*(√(U J t:ℝ)*decay Y)*Z^48*decay Y := by ring
    _ ≤ A*Z^24*Z^48*decay Y := by gcongr; exact p.scaled_sqrt_U
    _ = A*Z^72*decay Y := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ he.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.Z_one (by decide)) ha

theorem error_cost {A L : ℝ} (ha : 0 ≤ A) (h : ∀ x, ψ x - θ x ≤ A * √x) (hl : 0 ≤ L) :
    gridError J t L ≤ ((4+A) + 4*(L*decay Y)) * Z^809 * decay Y := by
  have hz := p.Z_pos
  have he := decay_pos Y
  have low := decay_le (zero_le_one.trans p.center)
  have l : L / C J t ≤ L * decay Y^2 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left p.inv_C hl
  have a : Z^97 * (L * decay Y^2) ≤ Z^809 * (L * decay Y^2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.Z_one (by decide)) (by positivity)
  have b' : Z^145 * decay Y^2 ≤ Z^809 * decay Y :=
    mul_le_mul (pow_le_pow_right₀ p.Z_one (by decide))
      (by rw [sq]; exact mul_le_of_le_one_right he.le low) (sq_nonneg _) (by positivity)
  rw [gridError,← mul_assoc]
  apply (add_le_add (mul_le_mul p.aggregate (add_le_add l p.small_prime)
    (by positivity) (by positivity)) (p.nonprime_cost ha h)).trans
  calc
    _ = 4*(Z^97*(L*decay Y^2)) + 4*(Z^145*decay Y^2) + A*Z^809*decay Y := by ring
    _ ≤ 4*(Z^809*(L*decay Y^2)) + 4*(Z^809*decay Y) + A*Z^809*decay Y := by
      exact add_le_add_left (add_le_add (by gcongr) (by gcongr)) _
    _ = _ := by ring

theorem total_cost {A L : ℝ} (ha : 0 ≤ A) (h : ∀ x, ψ x - θ x ≤ A * √x) (hl : 0 ≤ L) :
    priceSlack J t + gridError J t L + 8 * Z^809 * decay Y ≤
    (76+A) * Z^809 * decay Y * (1+L*decay Y) := by
  have hz := p.Z_pos
  have he := decay_pos Y
  apply (add_le_add_left (add_le_add p.slack (p.error_cost ha h hl)) _).trans
  have hs : 0 ≤ (72+A) * Z^809 * decay Y * (L * decay Y) := by positivity
  linarith

end Placement
end ElementaryRH
