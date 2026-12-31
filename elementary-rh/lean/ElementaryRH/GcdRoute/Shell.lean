import ElementaryRH.Estimates.Consequences

noncomputable section
open Filter Real MeasureTheory Chebyshev Asymptotics
open scoped Topology
namespace ElementaryRH

set_option exponentiation.threshold 1024

variable {x C : ℝ} {n : ℕ}

def CentralBound : Prop :=
  (fun n : ℕ => log (G n) - (log 4 - 1)*n) =O[atTop]
    (fun n => √(n:ℝ) * (1 + log n)^810)

theorem central_of_bands (h : BandBound) : CentralBound := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd⟩ := psi_sub_theta_le_mul_sqrt
  apply IsBigO.of_bound (3+3*C+3*|D|)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := scale_sqrt (by linarith : 1 ≤ (n:ℝ))
  have e := band_to_psi hc h p (y:=2*n) ⟨by linarith,le_rfl⟩
  have l := (hd n).trans (mul_le_mul (le_abs_self _) g (sqrt_nonneg _) (abs_nonneg _))
  have m : √(2*(n:ℝ)) ≤ 2*scale n := by
    have q : √(2*(n:ℝ)) ≤ 2*√(n:ℝ) :=
      (sqrt_le_left (by positivity)).mpr (by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)])
    linarith
  have r := (hd (2*n)).trans (mul_le_mul (le_abs_self _) m (sqrt_nonneg _) (abs_nonneg _))
  have a := theta_le_psi n
  have b := theta_le_psi (2*n)
  change _ ≤ (3+3*C+3*|D|)*‖scale n‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (scale_pos (by linarith : 1 ≤ (n:ℝ))),log_G,abs_le]
  obtain ⟨u,v⟩ := abs_le.mp (log_central_error (by omega : 1 ≤ n))
  obtain ⟨s,t⟩ := abs_le.mp e
  have w := mul_nonneg (abs_nonneg D) (scale_pos (by linarith : 1 ≤ (n:ℝ))).le
  constructor <;> linarith

theorem shell_of_central (h : CentralBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |θ (2*n)-θ n-n| ≤ C*scale n := by
  obtain ⟨K,hk,u⟩ := (show (fun n : ℕ => log (G n)-(log 4-1)*n) =O[atTop]
    (fun n : ℕ => scale n) from h).exists_nonneg
  refine ⟨3+K,by positivity,?_⟩
  filter_upwards [u.bound,eventually_ge_atTop 1] with n e hn
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (scale_pos p),log_G] at e
  obtain ⟨l,r⟩ := abs_le.mp e
  obtain ⟨a,b⟩ := abs_le.mp (log_central_error hn)
  rw [abs_le]
  constructor <;> linarith

theorem theta_round (hx : 1 ≤ x) :
    0 ≤ θ x - θ (2*↑⌊x/2⌋₊) ∧ θ x - θ (2*↑⌊x/2⌋₊) ≤ log x := by
  let n := ⌊x/2⌋₊
  have h := floor_double (show 0 ≤ x/2 by linarith)
  rw [show 2*(x/2)=x by ring] at h
  have p : 0 < x := by linarith
  rw [show 2*↑⌊x/2⌋₊ = (↑(2*n:ℕ):ℝ) by simp [n],theta,theta,Nat.floor_natCast,
    Finset.sum_filter,Finset.sum_filter]
  change ⌊x⌋₊ = 2*n ∨ ⌊x⌋₊ = 2*n+1 at h
  rcases h with e|e
  · rw [e,sub_self]
    exact ⟨le_rfl,log_nonneg hx⟩
  have le : ((2*n+1:ℕ):ℝ) ≤ x := by rw [← e]; exact Nat.floor_le p.le
  rw [e,Finset.sum_Ioc_succ_top (Nat.zero_le _),add_sub_cancel_left]
  split
  · exact ⟨log_natCast_nonneg _,log_le_log (by positivity) le⟩
  · exact ⟨le_rfl,log_nonneg hx⟩

end ElementaryRH
