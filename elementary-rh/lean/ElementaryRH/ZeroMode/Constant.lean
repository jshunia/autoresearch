import ElementaryRH.ZeroMode.Error

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

variable {a K R M y H η ε : ℝ}

structure Fits (K D : ℝ) : Prop where
  one : 1 ≤ K
  params : ∃ H η ε : ℝ, 1 ≤ H ∧ 84 * exp (-H/4) ≤ floorMass / 128 ∧
    0 < ε ∧ loss ε ≤ 1/128 ∧ ShiftCost η ε ∧ H ≤ η*K ∧ D ≤ η*K

theorem fits (D : ℝ) : ∃ K, Fits K D := by
  obtain ⟨H,hH,ht⟩ := tail_threshold
  obtain ⟨ε,he,hl⟩ := shift_threshold
  obtain ⟨η,hs⟩ := shiftCost he
  let K := max 1 (max H D / η)
  have t : max H D ≤ η*K := by
    rw [mul_comm]
    exact (div_le_iff₀ hs.1).mp (le_max_right ..)
  exact ⟨K,le_max_left ..,H,η,ε,hH,ht,he,hl,hs,(le_max_left ..).trans t,(le_max_right ..).trans t⟩

variable {D : ℝ}
theorem Fits.pos (hk : Fits K D) : 0 < K := zero_lt_one.trans_le hk.one

theorem Fits.translate (hk : Fits K D) {f : ℝ → ℝ} {B q h : ℝ} (hs : Scaled f K R q M)
    (hf : Signal f B) (hm : 0 ≤ M) (hh : |h| ≤ D) (y ξ : ℝ) :
    |exp (slope K R q y*h) * ‖Z f K (slope K R q y) (y+h) ξ‖ - ‖Z f K (slope K R q y) y ξ‖|
      ≤ (M*gauge K R q y)/128 := by
  obtain ⟨_,_,_,_,_,_,hl,he,_,hb⟩ := hk.params
  refine (hs.shift_norm hf hk.pos hm he (hh.trans hb) y ξ).trans ?_
  exact (mul_le_mul_of_nonneg_right hl (mul_nonneg hm (gauge_pos hk.pos R q y).le)).trans_eq
    (by ring)

theorem Fits.error_sum (hk : Fits K D) (hs : Scaled F K R 0 M) (hm : 0 ≤ M)
    (ha : a = slope K R 0 y) :
    ‖∫ v, modeError K a y v‖ ≤ (∫ v, pay a v) * ((M*gauge K R 0 y)/64) := by
  obtain ⟨H,η,ε,hh,ht,hε,hl,he,hx,_⟩ := hk.params
  have ha' : a ≤ 1/2 := ha.trans_le (slope_half ..)
  have hp := pay_mass (ha.symm ▸ (slope_bounds K R 0 y).1) ha'
  let T := M*gauge K R 0 y
  have hT : 0 ≤ T := mul_nonneg hm (gauge_pos hk.pos R 0 y).le
  have h₁ := (pay_int ha').mul_const (loss ε * T)
  have h₂ := (expTail_int H (by norm_num : (-1:ℝ)/4 < 0)).mul_const (21*T)
  refine (norm_integral_le_of_norm_le (h₁.add h₂)
    (Eventually.of_forall (modeError_bound hs hk.one hm he hε ha hh hx))).trans ?_
  rw [integral_add' h₁ h₂,integral_mul_const,integral_mul_const,expTail_mass]
  change _ ≤ (∫ v, pay a v) * (T / 64)
  have hp' := floorMass_pos.trans_le hp
  linarith only [mul_le_mul_of_nonneg_right (ht.trans (by linarith : floorMass / 128 ≤
    (∫ v, pay a v) / 128)) hT,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hT) hp'.le]

def constantCost (K : ℝ) := 10*exp (2*K)/floorMass

theorem constantCost_pos (K : ℝ) : 0 < constantCost K := by
  have := floorMass_pos
  unfold constantCost
  positivity

theorem Fits.zero (hk : Fits K D) (hs : Scaled F K R 0 M) (hm : 0 ≤ M) (hy : K ≤ y) :
    ‖Z F K (slope K R 0 y) y 0‖ ≤ (constantCost K + M/64)*gauge K R 0 y := by
  let a := slope K R 0 y
  have ha : 0 ≤ a := (slope_bounds ..).1
  have hu : a ≤ 1/2 := slope_half ..
  have hp := pay_mass ha hu
  have hpp := floorMass_pos.trans_le hp
  have d := hk.error_sum hs hm (show a = slope K R 0 y by rfl)
  unfold modeError at d
  have ti : Integrable (fun v => (pay a v:ℂ)*Z F K a y 0) :=
    ((pay_int hu).ofReal (𝕜:=ℂ)).mul_const _
  rw [integral_sub (carryZ_int K a y) ti,
    integral_mul_const,integral_complex_ofReal,norm_sub_rev] at d
  have b := (norm_le_norm_sub_add ..).trans
    (add_le_add d (foldF_bound (R:=R) hk.one ha (by linarith) hy))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hpp.le] at b
  apply (mul_le_mul_iff_right₀ hpp).mp
  refine b.trans ?_
  have q : 10*exp (2*K) ≤ (∫ v, pay a v)*constantCost K :=
    (div_mul_cancel₀ _ floorMass_pos.ne').symm.trans_le (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hp (constantCost_pos K).le)
  change _ ≤ (∫ v, pay a v)*((constantCost K + M/64)*gauge K R 0 y)
  linarith only [mul_le_mul_of_nonneg_right q (gauge_pos hk.pos R 0 y).le]

end ElementaryRH
