import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

variable {r L m n k d : ℕ}

def root (r : ℕ) := Complex.exp (2*π*Complex.I / r)
def angle (r k : ℕ) := π*k/r

theorem primitive (hr : 0 < r) : IsPrimitiveRoot (root r) r :=
  Complex.isPrimitiveRoot_exp r hr.ne'

theorem root_ne (r : ℕ) : root r ≠ 0 := Complex.exp_ne_zero _

theorem root_phase (r k : ℕ) :
    root r ^ k = Complex.exp ((angle r k:ℂ)*Complex.I)^2 := by
  rw [root,← Complex.exp_nat_mul,← Complex.exp_nat_mul,angle]
  push_cast
  congr 1
  ring

theorem root_cos (r k : ℕ) :
    ((4:ℂ) * ↑(cos (angle r k))^2) = (root r ^ k + 1)^2 / root r ^ k := by
  rw [root_phase,Complex.ofReal_cos,Complex.cos,neg_mul,Complex.exp_neg]
  generalize h : Complex.exp ((angle r k:ℂ)*Complex.I) = z
  have hz := h ▸ Complex.exp_ne_zero ((angle r k:ℂ)*Complex.I)
  field_simp
  ring

def pick (r L k : ℕ) : ℝ :=
  if root r ^ k = root r ^ L then (2*L).choose k else 0

theorem root_sum (hr : 0 < r) (L k : ℕ) :
    (∑ a ∈ range r, (root r ^ k / root r ^ L)^a * ((2*L).choose k:ℂ)) =
    (r:ℂ) * ↑(pick r L k) := by
  rw [← sum_mul,pick]
  split
  next h =>
    rw [h,div_self (pow_ne_zero _ (root_ne _))]
    simp
  next h =>
    have e : root r ^ k / root r ^ L ≠ 1 :=
      mt (div_eq_one_iff_eq (pow_ne_zero _ (root_ne _))).mp h
    rw [geom_sum_eq e,div_pow,← pow_mul,← pow_mul, mul_comm k r,mul_comm L r,
      pow_mul,pow_mul,(primitive hr).pow_eq_one]
    simp

theorem cos_expand (r L a : ℕ) :
    (4:ℂ)^L * ↑(cos (angle r a))^(2*L) =
      ∑ k ∈ range (2*L+1), (root r ^ k / root r ^ L)^a * ((2*L).choose k:ℂ) := by
  rw [pow_mul,← mul_pow,root_cos,div_pow,← pow_mul,add_pow,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow,mul_one,div_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      mul_comm a k,mul_comm a L,div_mul_eq_mul_div]

theorem projection (hr : 0 < r) (L : ℕ) :
    (4:ℝ)^L * (∑ a ∈ range r, cos (angle r a)^(2*L)) = r * ∑ k ∈ range (2*L+1), pick r L k := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [mul_sum,mul_sum]
  simp_rw [cos_expand]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => root_sum hr L k

theorem high_iff (hr : 0 < r) (L d : ℕ) :
    root r ^ (L+d) = root r ^ L ↔ r ∣ d := by
  rw [pow_add,← (primitive hr).pow_eq_one_iff_dvd d]
  exact ⟨fun h => mul_left_cancel₀ (pow_ne_zero L (root_ne r)) (h.trans (mul_one _).symm),
    fun h => by rw [h,mul_one]⟩

theorem low_iff (hr : 0 < r) (hd : d ≤ L) :
    root r ^ (L-d) = root r ^ L ↔ r ∣ d := by
  have t := high_iff hr (L-d) d
  rw [Nat.sub_add_cancel hd,eq_comm] at t
  exact t

theorem pick_halves (hr : 0 < r) (L : ℕ) :
    (∑ k ∈ range (2*L+1), pick r L k) =
      L.centralBinom + 2 * ∑ k ∈ range L, pick r L (L+(k+1)) := by
  have e : (∑ k ∈ range L, pick r L k) =
      ∑ k ∈ range L, pick r L (L+(k+1)) := by
    rw [← sum_range_reflect (pick r L)]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    have s : (2*L).choose (L-1-k) = (2*L).choose (L+(k+1)) := by
      rw [← Nat.choose_symm (by omega : L+(k+1) ≤ 2*L),show 2*L-(L+(k+1))=L-1-k by omega]
    rw [pick,pick,s,show L-1-k=L-(k+1) by omega]
    simp only [low_iff hr h,high_iff hr]
  rw [show 2*L+1 = L + (L+1) by omega,sum_range_add,e,sum_range_succ' (fun i => pick r L (L+i))]
  have p : pick r L (L+0) = L.centralBinom := by simp [pick,Nat.centralBinom_eq_two_mul_choose]
  rw [p]
  ring

end ElementaryRH.Binomial
