import ElementaryRH.Spectra.Coefficients

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

open Moments
variable {R x t : ℝ} {z w : ℂ}

def seriesP (l : ℕ) (v : ℂ[X]) := ∑ k ∈ range (l+1), C (b k) * v^k

def approx (l : ℕ) := 1 + (X^2 - C (1/4:ℂ)) * (seriesP l X + seriesP l (-X))
def approxD (l : ℕ) (z : ℂ) :=
  2*z*(partialI l z + partialI l (-z)) + (z^2-1/4)*(partialD l z - partialD l (-z))

theorem seriesP_eval (l : ℕ) (v : ℂ[X]) (z : ℂ) :
    (seriesP l v).eval z = partialI l (v.eval z) := by
  simp only [seriesP,eval_finsetSum,eval_mul,eval_pow,eval_C,partialI]

theorem approx_eval (l : ℕ) (z : ℂ) :
    (approx l).eval z = 1 + (z^2-1/4)*(partialI l z + partialI l (-z)) := by
  simp only [approx,eval_add,eval_one,eval_mul,eval_pow,eval_sub,eval_C,seriesP_eval,eval_X,eval_neg]

theorem approx_even (l : ℕ) (z : ℂ) : (approx l).eval (-z) = (approx l).eval z := by
  rw [approx_eval,approx_eval,neg_neg,neg_sq,add_comm (partialI l (-z))]

theorem centered (z : ℂ) :
    P (1/2+z) = 1 + (z^2-1/4)*(I (1/2+z) + I (1/2+ -z)) := by
  rw [P,show 1-(1/2+z)=1/2+ -z by ring]
  ring

theorem centeredD (z : ℂ) :
    Pdot (1/2+z) = 2*z*(I (1/2+z) + I (1/2+ -z)) +
      (z^2-1/4)*(Idot (1/2+z) - Idot (1/2+ -z)) := by
  rw [Pdot,show 1-(1/2+z)=1/2+ -z by ring]
  ring

theorem approx_zero (l : ℕ) : (approx l).eval 0 = P (1/2) := by
  have e : partialI l 0 = I (1/2) := by
    have f : b 0 = I (1/2) := by
      simp [b,Moments.coeff,coeffTerm,I,moment]
    simp [partialI,sum_range_succ',zero_pow,f]
  simpa only [add_zero,neg_zero,approx_eval,e] using (centered 0).symm

theorem approx_lower (l : ℕ) : 1/2 ≤ ‖(approx l).eval 0‖ := by
  rw [approx_zero]
  exact center_pos.le.trans (Complex.re_le_norm _)

theorem approx_deriv (t : ℝ) (l : ℕ) :
    HasDerivAt (fun u : ℝ => (approx l).eval (u:ℂ)) (approxD l t) t := by
  have d := deriv_real t
  have h := (((d.fun_pow 2).sub_const (1/4)).mul
    ((partial_deriv d l).add (partial_deriv d.neg l))).const_add 1
  simp_rw [approx_eval]
  unfold approxD
  convert h using 1
  simp only [Pi.add_apply,Pi.neg_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  ring

theorem partial_limit (z : ℂ) : Tendsto (fun l => partialI l z) atTop (𝓝 (I (1/2+z))) :=
  (b_sum z).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem partialD_limit (z : ℂ) : Tendsto (fun l => partialD l z) atTop (𝓝 (Idot (1/2+z))) :=
  (b'_sum z).tendsto_sum_nat

theorem approx_limit (z : ℂ) : Tendsto (fun l => (approx l).eval z) atTop (𝓝 (P (1/2+z))) := by
  rw [centered]
  simp_rw [approx_eval]
  exact (((partial_limit z).add (partial_limit (-z))).const_mul _).const_add _

theorem approxD_limit (z : ℂ) : Tendsto (fun l => approxD l z) atTop (𝓝 (Pdot (1/2+z))) := by
  rw [centeredD]
  exact (((partial_limit z).add (partial_limit (-z))).const_mul _).add
    (((partialD_limit z).sub (partialD_limit (-z))).const_mul _)

end ElementaryRH.Spectral
