import ElementaryRH.Location.Abel

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Chebyshev
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg)

variable {a b x y : ℝ} {s : ℂ}

theorem J_real_deriv (ha : 0 < a) : HasDerivAt (fun u : ℝ => J u) (Jdot a) a :=
  (ray_table pi_pos).real_deriv ha

theorem Pdot_product (ha : 1 < a) :
    Pdot a = (1/(a:ℂ) + 1/((a:ℂ)-1) + Jdot a/J a - ↑(psiMoment a)) * P a := by
  have d := ((((deriv_real a).mul ((deriv_real a).sub_const 1)).mul
    (J_real_deriv (by linarith : 0 < a))).mul (number_deriv ha))
  have f := (P_real_deriv a).unique
    (d.congr_of_eventuallyEq (Filter.Eventually.mono (lt_mem_nhds ha) fun u hu => real_product hu))
  have p : (a:ℂ) ≠ 0 := by exact_mod_cast (show (a:ℝ) ≠ 0 by linarith)
  have q : (a:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  have j := J_nonzero (by simp; linarith : 0 < (a:ℂ).re)
  rw [f,real_product ha]
  simp only [Pi.mul_apply]
  field_simp
  ring

def denom (s : ℂ) := s*J s
def numer (s : ℂ) := J s + s*Jdot s + denom s * (-1 - s*W s)

theorem denom_ne (hs : 1/2 < s.re) : denom s ≠ 0 :=
  mul_ne_zero (ne_of_apply_ne Complex.re (by simp; linarith)) (J_nonzero (by linarith))

theorem coeff_real (hG : CentralBound) (ha : 1 < a) :
    (-1:ℂ) - ↑a * W a = 1/((a:ℂ)-1) - ↑(psiMoment a) := by
  have p : (a:ℂ) ≠ 0 := by exact_mod_cast (show (a:ℝ) ≠ 0 by linarith)
  have q : (a:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  rw [W_real hG ha]
  push_cast
  field_simp
  ring

theorem eq_real (hG : CentralBound) (ha : 1 < a) :
    Pdot a * denom a - P a * numer a = 0 := by
  have p : (a:ℂ) ≠ 0 := by exact_mod_cast (show (a:ℝ) ≠ 0 by linarith)
  have j := J_nonzero (by simp; linarith : 0 < (a:ℂ).re)
  rw [Pdot_product ha,numer,coeff_real hG ha,denom]
  field_simp
  ring

theorem equation (hG : CentralBound) (hs : 1/2 < s.re) : Pdot s = P s * (numer s / denom s) := by
  rw [← mul_div_assoc,eq_div_iff (denom_ne hs),← sub_eq_zero]
  refine expanded_zero (F := fun z => Pdot z * denom z - P z * numer z) ?_
    (fun _ ha => eq_real hG ha) s hs
  intro a ha
  have j : Expanded J a (a-1/2) :=
    (ray_table pi_pos).expand (fun t ht => (by linarith [ht.1] : 0 < t))
  have jd : Expanded Jdot a (a-1/2) :=
    (ray_table pi_pos).derive.expand (fun t ht => (by linarith [ht.1] : 0 < t))
  have d : Expanded denom a (a-1/2) := Expanded.id.mul j
  have n : Expanded numer a (a-1/2) :=
    (j.add (Expanded.id.mul jd)).add (d.mul
      ((Expanded.const (-1)).sub (Expanded.id.mul (W_expanded hG ha))))
  exact ((Pdot_expanded a _).mul d).sub ((P_expanded a _).mul n)

end ElementaryRH.Moments
