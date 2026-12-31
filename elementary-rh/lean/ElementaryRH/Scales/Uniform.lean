import ElementaryRH.Scales.Peak

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

variable {f : ℝ → ℝ} {B K R q y h M : ℝ}

theorem Signal.absorb (hf : Signal f B) (hk : 1 ≤ K) (hq : 0 ≤ q)
    {B₀ Y C : ℝ} (hb : B ≤ B₀ * (1+q)) (hb₀ : 0 ≤ B₀) (hY : 0 ≤ Y) (hc : 0 ≤ C)
    (step : ∀ R M, 0 ≤ M → Scaled f K R q M → ∀ y, Y ≤ y → ∀ ξ,
      ‖Z f K (slope K R q y) y ξ‖ ≤ (C+M/2)*gauge K R q y) (R : ℝ) :
    Scaled f K R q (2*(exp K * B₀ * (2*exp Y) + C)) := by
  obtain ⟨M,hm,hs,least⟩ := hf.peak hk R q
  have h := zero_lt_one.trans_le hk
  have hm' : M ≤ exp K * B₀ * (2*exp Y) + C + M/2 := by
    refine least _ fun y ξ => ?_
    have g := gauge_pos h R q y
    rcases le_total Y y with hy|hy
    · apply (step R M hm hs y hy ξ).trans
      exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ exp K * B₀ * (2*exp Y) by positivity]) g.le
    obtain ⟨l,u⟩ := slope_bounds K R q y
    have d : |slope K R q y * K| ≤ K := by
      rw [abs_of_nonneg (mul_nonneg l h.le)]
      exact mul_le_of_le_one_left h.le u
    apply (hf.norm_Z ..).trans
    apply (mul_le_mul (exp_le_exp.mpr d) hb hf.nonneg (exp_pos _).le).trans
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (gauge_early hk R hq hY hy) (by positivity : 0 ≤ exp K * B₀)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) g.le
  exact fun y ξ => (hs y ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (gauge_pos h R q y).le)

def spread (K : ℝ) := exp (6*K) * (20 * exp (9*K)) * shiftFactor * inflate K

theorem spread_pos (hk : 0 < K) : 0 < spread K := by
  have := shiftFactor_pos
  have := inflate_pos hk
  unfold spread
  positivity

theorem Scaled.remove (hs : Scaled f K y q M) (hf : Signal f B) (hk : 1 ≤ K)
    (hm : 0 ≤ M) (hy : 0 ≤ y) (h : q*exp (-y/2) ≤ 1) {a : ℝ} (ha : |a| ≤ 2) :
    NearBound f K a y (spread K * M * ((1+y)^809 * exp (-y/2))) := by
  have hK := zero_lt_one.trans_le hk
  have g := gauge_pos hK y q y
  have sf := shiftFactor_pos
  let b := slope K y q y
  have ab : |a-b| ≤ 3 := by
    unfold b
    rw [abs_le] at ha ⊢
    constructor <;> linarith [slope_bounds K y q y]
  intro h' hh ξ
  let W := shiftFactor * (M * gauge K y q y)
  have hw : 0 ≤ W := by unfold W; positivity
  have n (t : ℝ) : ‖Z f K b (y+h') t‖ ≤ exp (-(b*h'))*W := by
    rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm]
    exact hs.near hf hK hm y h' hh t
  have d : 3*|(a-b)*K| ≤ 9*K := by
    rw [abs_mul,abs_of_pos hK]
    linarith [mul_le_mul_of_nonneg_right ab hK.le]
  have t := (hf.tilt (by positivity) n a ξ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr d) (by norm_num : (0:ℝ) ≤ 20)) (by positivity))
  refine (mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_
  have e : a*h' + -(b*h') ≤ 6*K := by
    rw [← sub_eq_add_neg,← sub_mul]
    exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (a-b), abs_nonneg h'])
  calc
    _ = exp (a*h'+ -(b*h')) * (20*exp (9*K)) * shiftFactor * M * gauge K y q y := by
      rw [exp_add]; unfold W; ring
    _ ≤ exp (6*K) * (20*exp (9*K)) * shiftFactor * M *
        (inflate K * ((1+y)^809 * exp (-y/2))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) (by positivity)) sf.le) hm)
          (gauge_remove hk hy h) g.le (by positivity)
    _ = _ := by unfold spread; ac_rfl

theorem NearBound.center {a : ℝ} (hb : NearBound f K a y M) (hk : 0 ≤ K) (ξ : ℝ) :
    ‖Z f K a y ξ‖ ≤ M := by
  simpa using hb 0 (by rw [abs_zero]; positivity) ξ

theorem Signal.sharp_uniform (hf : Signal f B) (hk : 1 ≤ K)
    (hy : 0 ≤ y) {a B₀ z : ℝ} (ha : |a| ≤ 2) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hb : B ≤ B₀*(1+q)) (hb₀ : 0 ≤ B₀) (h : q*exp (-y/2) ≤ 1) (hm : 0 ≤ M)
    (hn : NearBound f K a y (M * ((1+y)^809 * exp (-y/2)))) :
    |∫ u in Set.Ioc 0 z, exp (a*u) * f (y+u)| ≤
      K * (4 * exp (4*K) * B₀ + 20*M) * ((1+y)^810 * exp (-y/2)) := by
  have hp := zero_lt_one.trans_le hk
  have d : exp (-y/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have b : exp (-y)*B ≤ 2*B₀*exp (-y/2) := by
    refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
    have e : exp (-y/2)*(1+q) ≤ 2 := by linarith
    calc
      _ = B₀ * exp (-y/2) * (exp (-y/2)*(1+q)) := by
        rw [show exp (-y) = exp (-y/2)*exp (-y/2) by rw [← exp_add,add_halves]]; ring
      _ ≤ B₀ * exp (-y/2) * 2 := mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring
  have p : 2*|a*K| ≤ 4*K := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_right ha hp.le]
  have t := hf.sharp hp (by positivity) hn hz (hz'.trans hk) (exp_pos (-y))
    (exp_le_one_iff.mpr (by linarith))
  rw [one_div,log_inv,log_exp,neg_neg] at t
  refine t.trans ?_
  rw [mul_assoc K,add_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply add_le_add
  · calc
      _ = 2 * exp (2*|a*K|) * (exp (-y)*B) := by ring
      _ ≤ 2 * exp (4*K) * (2*B₀*exp (-y/2)) := mul_le_mul
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr p) (by norm_num)) b
        (mul_nonneg (exp_pos _).le hf.nonneg) (by positivity)
      _ = 4*exp (4*K)*B₀*exp (-y/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by linarith))) (by positivity)
  · rw [show (1+y)^810 = (1+y)^809 * (1+y) from pow_succ _ 809]
    have pp : 0 ≤ (1+y)^809 := by positivity
    generalize (1+y)^809 = P at pp ⊢
    calc
      _ ≤ 4*(1+y)*(5*(M*(P*exp (-y/2)))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end ElementaryRH
