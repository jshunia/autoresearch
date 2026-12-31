import ElementaryRH.Factor.Minimum

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

variable {r k n : ℕ} {p : ℂ[X]} {a : Fin n → ℂ} {z w : ℂ} {R S M : ℝ}

open Binomial

theorem power_average (hk : k < r) (S : ℝ) :
    (∑ i ∈ range r, ((S:ℂ) * root r ^ i)^k) = (r:ℂ) * (0:ℂ)^k := by
  rcases eq_zero_or_pos k with h|h
  · simp [h]
  have hr := h.trans hk
  have ne : root r ^ k ≠ 1 := mt ((primitive hr).pow_eq_one_iff_dvd k).mp
    (Nat.not_dvd_of_pos_of_lt h hk)
  simp_rw [mul_pow,← pow_mul,mul_comm _ k,pow_mul,← mul_sum]
  rw [geom_sum_eq ne,← pow_mul,mul_comm k r,pow_mul,(primitive hr).pow_eq_one]
  simp [h.ne']

theorem polynomial_average (p : ℂ[X]) (hp : p.natDegree < r) (S : ℝ) :
    (∑ i ∈ range r, p.eval ((S:ℂ) * root r ^ i)) = (r:ℂ) * p.eval 0 := by
  simp_rw [eval_eq_sum_range' hp]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum,power_average (mem_range.mp hk)]
  ring

theorem origin_bound (p : ℂ[X]) (hS : 0 ≤ S) (h : ∀ z : ℂ, ‖z‖ = S → ‖p.eval z‖ ≤ M) :
    ‖p.eval 0‖ ≤ M := by
  let r := p.natDegree + 1
  have hr : 0 < r := Nat.succ_pos _
  have e : ‖root r‖ = 1 := by simp [root,Complex.norm_exp]
  have h' (i : ℕ) : ‖p.eval ((S:ℂ)*root r^i)‖ ≤ M :=
    h _ (by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS,norm_pow,e,one_pow,mul_one])
  have u := (norm_sum_le (range r) (fun i => p.eval ((S:ℂ)*root r^i))).trans
    (sum_le_sum (fun i _ => h' i))
  rw [polynomial_average p (Nat.lt_succ_self _),norm_mul,Complex.norm_natCast,
    sum_const,card_range,nsmul_eq_mul] at u
  exact le_of_mul_le_mul_left u (by positivity)

def linear (a : ℂ) := 1 - X * C a⁻¹
def altered (a : ℂ) (S : ℝ) :=
  (C ((S:ℂ)^2) - X * C (conj a)) * C (((S:ℂ)*a)⁻¹)

theorem linear_eval (z a : ℂ) : (linear a).eval z = 1-z/a := by
  simp only [linear,eval_sub,eval_one,eval_mul,eval_X,eval_C,div_eq_mul_inv]

theorem altered_zero (ha : w ≠ 0) (hS : 0 < S) :
    ‖(altered w S).eval 0‖ = S/‖w‖ := by
  simp only [altered,eval_mul,eval_sub,eval_X,eval_C,zero_mul,sub_zero,norm_mul,
    norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hS.le]
  have := norm_pos_iff.mpr ha
  field_simp

theorem altered_norm (ha : w ≠ 0) (hS : 0 < S) (hz : ‖z‖ = S) :
    ‖(altered w S).eval z‖ = ‖1-z/w‖ := by
  have e : (S:ℂ)^2-z*conj w = z*conj (z-w) := by
    rw [map_sub,mul_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,Complex.ofReal_pow]
  simp only [altered,eval_mul,eval_sub,eval_X,eval_C,e,norm_mul,norm_inv,
    Complex.norm_conj,hz,Complex.norm_real,Real.norm_of_nonneg hS.le]
  rw [← div_self ha,← sub_div,norm_div,norm_sub_rev]
  have := norm_pos_iff.mpr ha
  field_simp

def points (a : Fin n → ℂ) (R : ℝ) := univ.filter (fun i => ‖a i‖ ≤ R)

def modified (a : Fin n → ℂ) (R : ℝ) (i : Fin n) :=
  if ‖a i‖ ≤ R then altered (a i) (2*R) else linear (a i)

theorem modified_norm (hf : Factors p a) (hR : 0 < R) (hz : ‖z‖ = 2*R) (i : Fin n) :
    ‖(modified a R i).eval z‖ = ‖1-z/a i‖ := by
  unfold modified
  split
  · exact altered_norm (hf.nonzero i) (by positivity) hz
  · rw [linear_eval]

theorem modified_zero (hf : Factors p a) (hR : 0 < R) (i : Fin n) :
    (if ‖a i‖ ≤ R then 2 else 1 : ℝ) ≤ ‖(modified a R i).eval 0‖ := by
  unfold modified
  split
  next e =>
    rw [altered_zero (hf.nonzero i) (by positivity),le_div_iff₀ (norm_pos_iff.mpr (hf.nonzero i))]
    linarith
  · simp [linear_eval]

theorem doubling (hf : Factors p a) (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = 2*R → ‖p.eval z‖ ≤ M) :
    ‖p.eval 0‖ * 2^(points a R).card ≤ M := by
  let q := C (p.eval 0) * ∏ i, modified a R i
  have eq (x : ℂ) : ‖q.eval x‖ = ‖p.eval 0‖ * ∏ i, ‖(modified a R i).eval x‖ := by
    unfold q
    rw [eval_mul,eval_C,eval_prod,norm_mul,norm_prod]
  have le : ‖q.eval 0‖ ≤ M := by
    refine origin_bound q (by positivity : 0 ≤ 2*R) fun z hz => ?_
    rw [eq]
    simp_rw [modified_norm hf hR hz]
    have t := h z hz
    rw [hf.expand z,norm_mul,norm_prod] at t
    exact t
  rw [eq] at le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) le
  rw [← prod_const,points,prod_filter]
  exact prod_le_prod₀ (fun i _ => by split <;> norm_num) (fun i _ => modified_zero hf hR i)

end ElementaryRH.Spectral
