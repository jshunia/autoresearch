import ElementaryRH.Location.Critical
import ElementaryRH.PrimeError.Estimates
import ElementaryRH.Factor.Projection
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

open Moments
variable {R x t : ℝ} {z w : ℂ}

def b := Moments.coeff (volume.restrict (Set.Ioi 1)) heatRay halfLog (1/2)
def b' := Moments.coeff (volume.restrict (Set.Ioi 1)) (fun x => heatRay x * halfLog x) halfLog (1/2)

def partialI (l : ℕ) (z : ℂ) := ∑ k ∈ range (l+1), b k * z^k
def partialD (l : ℕ) (z : ℂ) := ∑ k ∈ range l, b' k * z^k

theorem b_sum (z : ℂ) : HasSum (fun k => b k * z^k) (I (1/2+z)) := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using!
    heat_table.entire (1/2) z

theorem b'_sum (z : ℂ) : HasSum (fun k => b' k * z^k) (Idot (1/2+z)) := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using!
    heat_table.derive.entire (1/2) z

theorem b_real (n : ℕ) : ∃ y : ℝ, 0 ≤ y ∧ b n = y := by
  let h (x : ℝ) := heatRay x * exp (1/2 * halfLog x) * (halfLog x)^n / (n.factorial:ℝ)
  have e (x : ℝ) : coeffTerm heatRay halfLog (1/2) n x = ↑(h x) := by
    rw [coeffTerm,term_real]
    unfold h
    push_cast
    rfl
  refine ⟨∫ x in Set.Ioi 1, h x, setIntegral_nonneg measurableSet_Ioi ?_,?_⟩
  · intro x hx
    have p := zero_lt_one.trans (show 1 < x from hx)
    have u := heat_pos p
    have l := log_nonneg (le_of_lt hx)
    unfold h heatRay halfLog
    positivity
  · simp only [b,Moments.coeff,e,integral_complex_ofReal]

theorem b_abs (R : ℝ) :
    HasSum (fun k => ‖b k‖ * R^k) (I (1/2+(R:ℂ))).re := by
  refine (Complex.hasSum_re (b_sum R)).congr_fun fun n => ?_
  obtain ⟨y,hy,e⟩ := b_real n
  rw [e,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,Complex.norm_real,
    Real.norm_of_nonneg hy]

theorem partial_le (l : ℕ) (hz : ‖z‖ ≤ R) : ‖partialI l z‖ ≤ (I (1/2+(R:ℂ))).re := by
  have p := (norm_nonneg _).trans hz
  have h := b_abs R
  apply (norm_sum_le _ _).trans
  rw [← h.tsum_eq]
  exact (sum_le_sum (fun i _ => by rw [norm_mul,norm_pow]; gcongr)).trans
    (h.summable.sum_le_tsum _ (fun i _ => by positivity))

theorem b'_eq (n : ℕ) : b' n = b (n+1) * (n+1:ℂ) := by
  rw [b',b,Moments.coeff,Moments.coeff,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [coeffTerm,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Complex.ofReal_mul,pow_succ]
  have p : (n+1:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp

theorem partial_deriv {g : ℝ → ℂ} {k : ℂ} (hg : HasDerivAt g k t) (l : ℕ) :
    HasDerivAt (fun u => partialI l (g u)) (partialD l (g t)*k) t := by
  have d := HasDerivAt.fun_sum (u := range (l+1))
    (A:=fun i u => b i * (g u)^i)
    (A':=fun i => b i * ((i:ℂ)*g t^(i-1)*k))
    (fun i _ => (hg.fun_pow i).const_mul (b i))
  rw [sum_range_succ'] at d
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one] at d
  unfold partialI partialD
  rw [sum_mul]
  convert d using 1
  refine sum_congr rfl fun i _ => ?_
  rw [b'_eq]
  ring

end ElementaryRH.Spectral
