import ElementaryRH.Scales.Gauge

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

def Scaled (f : ℝ → ℝ) (K R q M : ℝ) : Prop :=
  ∀ y ξ, ‖Z f K (slope K R q y) y ξ‖ ≤ M * gauge K R q y

def shiftFactor := 20 * exp 1 * drift
def loss (ε : ℝ) := ε * (5 * shiftFactor)

variable {f : ℝ → ℝ} {B K R q y h M : ℝ}

theorem shiftFactor_pos : 0 < shiftFactor := by
  have := drift_pos
  unfold shiftFactor
  positivity

theorem loss_pos {ε : ℝ} (he : 0 < ε) : 0 < loss ε := by
  have := shiftFactor_pos
  unfold loss
  positivity

theorem Signal.peak (hf : Signal f B) (hk : 1 ≤ K) (R q : ℝ) :
    ∃ M, 0 ≤ M ∧ Scaled f K R q M ∧ ∀ N, Scaled f K R q N → M ≤ N := by
  have h := zero_lt_one.trans_le hk
  have bd (y ξ : ℝ) : ‖Z f K (slope K R q y) y ξ‖ ≤ exp K * B := by
    obtain ⟨l,u⟩ := slope_bounds K R q y
    refine (hf.norm_Z ..).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hf.nonneg)
    rw [abs_of_nonneg (mul_nonneg l h.le)]
    exact mul_le_of_le_one_left h.le u
  let S := {m | Scaled f K R q m}
  have ne : S.Nonempty := by
    refine ⟨exp K * B / exp (-R/2),fun y ξ => (bd y ξ).trans ?_⟩
    have t := hf.nonneg
    exact (div_mul_cancel₀ _ (exp_pos (-R/2)).ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (gauge_floor hk R q y) (by positivity))
  have lo : ∀ m ∈ S, 0 ≤ m := by
    intro m hm
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hm 0 0)) (gauge_pos h R q 0)
  refine ⟨sInf S,le_csInf ne lo,fun y ξ => ?_,fun N hN => csInf_le ⟨0,lo⟩ hN⟩
  exact (div_le_iff₀ (gauge_pos h R q y)).mp
    (le_csInf ne fun m hm => (div_le_iff₀ (gauge_pos h R q y)).mpr (hm y ξ))

theorem Scaled.near (hs : Scaled f K R q M) (hf : Signal f B) (hk : 0 < K)
    (hm : 0 ≤ M) (y : ℝ) : NearBound f K (slope K R q y) y (shiftFactor * (M*gauge K R q y)) := by
  intro h hh ξ
  have b := gauge_pos hk R q (y+h)
  have t := hf.tilt (by positivity) (hs (y+h)) (slope K R q y) ξ
  have u := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (slope_near hk R q y hh)) (by norm_num : (0:ℝ) ≤ 20))
    (mul_nonneg hm b.le)
  refine (mul_le_mul_of_nonneg_left (t.trans u) (exp_pos _).le).trans ?_
  calc
    _ = 20*exp 1 * M * (exp (slope K R q y * h) * gauge K R q (y+h)) := by ring
    _ ≤ 20*exp 1 * M * (drift * gauge K R q y) :=
      mul_le_mul_of_nonneg_left (gauge_near hk R q y hh) (by positivity)
    _ = _ := by unfold shiftFactor; ring

theorem Scaled.shift (hs : Scaled f K R q M) (hf : Signal f B) (hk : 0 < K)
    (hm : 0 ≤ M) {η ε : ℝ} (he : ShiftCost η ε) (hh : |h| ≤ η*K) (y ξ : ℝ) :
    ‖(exp (slope K R q y*h):ℂ) * (phase (h/K) ξ * Z f K (slope K R q y) (y+h) ξ)
      - Z f K (slope K R q y) y ξ‖ ≤ loss ε * (M*gauge K R q y) := by
  have := shiftFactor_pos
  have := gauge_pos hk R q y
  refine (hf.recenter hk (by positivity) (hs.near hf hk hm y) he hh ξ).trans_eq ?_
  unfold loss
  ring

theorem Scaled.shift_norm (hs : Scaled f K R q M) (hf : Signal f B) (hk : 0 < K)
    (hm : 0 ≤ M) {η ε : ℝ} (he : ShiftCost η ε) (hh : |h| ≤ η*K) (y ξ : ℝ) :
    |exp (slope K R q y*h) * ‖Z f K (slope K R q y) (y+h) ξ‖ - ‖Z f K (slope K R q y) y ξ‖|
      ≤ loss ε * (M*gauge K R q y) := by
  have d := (abs_norm_sub_norm_le _ _).trans (hs.shift hf hk hm he hh y ξ)
  rwa [norm_mul,norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le] at d

theorem Scaled.tail (hs : Scaled f K R 0 M) (hf : Signal f B) (hk : 1 ≤ K)
    (hm : 0 ≤ M) (hh : 0 ≤ h) (y ξ : ℝ) :
    ‖Z f K (slope K R 0 y) (y-h) ξ‖ ≤ 20*exp (5*h/8)*(M*gauge K R 0 y) := by
  have hK := zero_lt_one.trans_le hk
  have b := gauge_pos hK R 0 (y-h)
  have t := hf.tilt (by positivity) (hs (y-h)) (slope K R 0 y) ξ
  have s := slope_global hk R 0 y (-h)
  rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg hh] at s
  refine t.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr s) (by norm_num : (0:ℝ) ≤ 20))
    (mul_le_mul_of_nonneg_left (gauge_backward hK R y hh) hm) (by positivity) (by positivity)).trans_eq ?_)
  rw [show 5*h/8=h/8+h/2 by ring,exp_add]
  ring

end ElementaryRH
