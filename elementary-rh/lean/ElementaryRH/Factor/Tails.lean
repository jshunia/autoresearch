import ElementaryRH.Factor.Average

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

variable {r k n : ℕ} {p : ℂ[X]} {a : Fin n → ℂ} {z w : ℂ} {R S M : ℝ}

def Density (a : Fin n → ℂ) (K : ℝ) := ∀ R : ℝ, 1 ≤ R → ((points a R).card:ℝ) ≤ K*R*√R

def tailSum (a : Fin n → ℂ) (R : ℝ) :=
  ∑ i, if ‖a i‖ ≤ R then 0 else 1/‖a i‖^2

variable {A K : ℝ}

theorem count_estimate (hf : Factors p a) (hp : 1/2 ≤ ‖p.eval 0‖)
    (h : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ = 2*R → ‖p.eval z‖ ≤ exp (A*R*√R)) :
    Density a (1+A/log 2) := by
  intro R hR
  have r := zero_lt_one.trans_le hR
  have e : 2^(points a R).card ≤ 2 * exp (A*R*√R) := by
    have b := doubling hf r (h R hR)
    linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (2:ℝ)^(points a R).card by positivity)]
  have l := Real.log_le_log (by positivity) e
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow] at l
  have p₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have v := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hR (one_le_sqrt.mpr hR)) p₂.le
  apply le_of_mul_le_mul_right _ p₂
  calc
    _ ≤ log 2 + A*R*√R := l
    _ ≤ log 2 * (R*√R) + A*R*√R := by simpa using v
    _ = _ := by field_simp

theorem tail_step (h : Density a K) (hR : 1 ≤ R) :
    tailSum a R ≤ 8*K/√R + tailSum a (4*R) := by
  have p := zero_lt_one.trans_le hR
  have q : ((points a (4*R)).card:ℝ) * (1/R^2) ≤ 8*K/√R := by
    apply (mul_le_mul_of_nonneg_right (h (4*R) (by linarith)) (show 0 ≤ 1/R^2 by positivity)).trans
    rw [sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]]
    apply le_of_eq
    field_simp
    nlinarith [sq_sqrt p.le,congrArg (fun t => K*t) (sq_sqrt p.le)]
  refine le_trans ?_ (add_le_add_left q _)
  rw [← nsmul_eq_mul,← sum_const,points,sum_filter,tailSum,tailSum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases e : ‖a i‖ ≤ 4*R
  · simp only [e,ite_true,add_zero]
    split
    · positivity
    · exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  · have l : ¬ ‖a i‖ ≤ R := by linarith
    simp [e,l]

theorem tail_finite (h : Density a K) (hK : 0 ≤ K) (m : ℕ) (hR : 1 ≤ R)
    (hm : ∀ i, ‖a i‖ ≤ (4:ℝ)^m*R) :
    tailSum a R ≤ 16*K/√R := by
  induction m generalizing R with
  | zero =>
    simp only [pow_zero,one_mul] at hm
    simp only [tailSum,hm,ite_true,sum_const_zero]
    positivity
  | succ m ih =>
    have b := ih (R:=4*R) (by linarith) (fun i => by simpa only [pow_succ,mul_assoc] using hm i)
    apply (tail_step h hR).trans
    apply (add_le_add_right b _).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]]
    apply le_of_eq
    ring

theorem tail_bound (h : Density a K) (hK : 0 ≤ K) (hR : 1 ≤ R) :
    tailSum a R ≤ 16*K/√R := by
  obtain ⟨u,hu⟩ := Finite.bddAbove_range (fun i => ‖a i‖)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt u (by norm_num : (1:ℝ) < 4)
  exact tail_finite h hK m hR fun i =>
    (hu ⟨i,rfl⟩).trans (hm.le.trans (le_mul_of_one_le_right (by positivity) hR))

end ElementaryRH.Spectral
