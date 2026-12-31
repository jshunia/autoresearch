import ElementaryRH.GcdRoute.Shell

noncomputable section
open Filter Real MeasureTheory Chebyshev Asymptotics
open scoped Topology
namespace ElementaryRH

set_option exponentiation.threshold 1024

variable {x C : ℝ} {n : ℕ}

theorem theta_step (hx : 2 ≤ x) (hc : 0 ≤ C)
    (h : |θ (2*↑⌊x/2⌋₊) - θ ⌊x/2⌋₊ - ⌊x/2⌋₊| ≤ C*scale ⌊x/2⌋₊) :
    |(θ x-x)-(θ (x/2)-x/2)| ≤ (C+2)*scale x := by
  have hx' : 1 ≤ x := by linarith
  have u := Nat.floor_le (show 0 ≤ x/2 by linarith)
  have l := Nat.lt_floor_add_one (x/2)
  have e : 1 ≤ ⌊x/2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have d := h.trans (mul_le_mul_of_nonneg_left
    (scale_mono (show (1:ℝ) ≤ ⌊x/2⌋₊ by exact_mod_cast e) (by linarith : (⌊x/2⌋₊:ℝ) ≤ x)) hc)
  have t : 1+log x ≤ scale x :=
    (show 1+log x ≤ growth x from le_self_pow₀ (by linarith [log_nonneg hx']) (by decide)).trans
      (le_mul_of_one_le_left (growth_pos hx').le (one_le_sqrt.mpr hx'))
  rw [theta_eq_theta_coe_floor (x/2),abs_le]
  obtain ⟨a,b⟩ := abs_le.mp d
  obtain ⟨i,j⟩ := theta_round hx'
  constructor <;> linarith [scale_one hx']

theorem theta_of_central (h : CentralBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |θ x-x| ≤ C*scale x := by
  obtain ⟨C,hc,t⟩ := shell_of_central h
  obtain ⟨N,u⟩ := eventually_atTop.mp t
  let B : ℝ := 2*N+2
  let K := 4*(C+2)+4*B
  have pb : 2 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have pk : 0 < K := by unfold K; linarith
  refine ⟨K,pk.le,?_⟩
  suffices ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ n → |θ x-x| ≤ K*scale x from
    fun x hx => this ⌈x⌉₊ x hx (Nat.le_ceil _)
  intro m
  induction m with
  | zero => intro x hx hu; norm_num at hu; linarith
  | succ m ih =>
    intro x hx hu
    have sp := scale_one hx
    by_cases q : x ≤ B
    · have e := theta_le_log4_mul_x (show 0 ≤ x by linarith)
      rw [log_four] at e
      have a : 4*B ≤ K*scale x := by
        apply le_trans _ (le_mul_of_one_le_right pk.le sp)
        unfold K
        linarith
      rw [abs_le]
      constructor <;> nlinarith [theta_nonneg x,c_le]
    have big : 2 ≤ x := by linarith
    have w := theta_step big hc (u _ (Nat.le_floor (by unfold B at q; linarith : (N:ℝ) ≤ x/2)))
    push_cast at hu
    have e := ih (x/2) (by linarith) (by linarith)
    have small := mul_le_mul_of_nonneg_left (scale_half big) pk.le
    have r : 4*(C+2) ≤ K := by unfold K; linarith
    have z := mul_le_mul_of_nonneg_right r (scale_pos hx).le
    obtain ⟨w₁,w₂⟩ := abs_le.mp w
    obtain ⟨e₁,e₂⟩ := abs_le.mp e
    rw [abs_le]
    constructor <;> linarith

theorem prime_error_of_gcd (h : CentralBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |ψ x-x| ≤ C*scale x := by
  obtain ⟨C,hc,g⟩ := theta_of_central h
  obtain ⟨D,d⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨C+|D|,by positivity,fun x hx => ?_⟩
  have u := (d x).trans (mul_le_mul (le_abs_self _) (scale_sqrt hx) (sqrt_nonneg _) (abs_nonneg _))
  rw [add_mul,add_comm]
  apply (abs_sub_le _ (θ x) _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
  exact add_le_add u (g x hx)

theorem psi_of_gcd (h : CentralBound) :
    (fun x : ℝ => ψ x - x) =O[atTop] (fun x => √x * (1 + log x)^810) := by
  obtain ⟨C,_,d⟩ := prime_error_of_gcd h
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 1] with x hx
  change ‖ψ x-x‖ ≤ C * ‖scale x‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (scale_pos hx)]
  exact d x hx

end ElementaryRH
