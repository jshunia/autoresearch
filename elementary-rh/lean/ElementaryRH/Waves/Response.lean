import ElementaryRH.RealTests.Bernstein
import ElementaryRH.Spectra.Mass

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

open Spectral

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}
variable {z p : ℂ}

def wave (p z : ℂ) (x : ℝ) := (z * Complex.exp (-p*x)).re

theorem wave_lap (h : 0 < t + p.re) (z : ℂ) : Transform t (wave p z) (z/(t+p)).re := by
  have u : (-((t:ℂ)+p)).re < 0 := by simp; linarith
  let q (x : ℝ) := z * Complex.exp (-((t:ℂ)+p)*x)
  have e : (fun x => wave p z x * exp (-t*x)) = fun x => (q x).re := by
    ext x
    unfold wave q
    rw [show -((t:ℂ)+p)*x = -p*x + ↑(-t*x) by push_cast; ring,Complex.exp_add,
      ← Complex.ofReal_exp,← mul_assoc,Complex.mul_re _ (↑(exp (-t*x))),Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have qi : IntegrableOn q (Set.Ioi 0) := (integrableOn_exp_mul_complex_Ioi u _).const_mul _
  constructor
  · rw [e,integrableOn_Ici_iff_integrableOn_Ioi]
    exact qi.re
  rw [lap,e,integral_Ici_eq_integral_Ioi]
  change (∫ x in Set.Ioi 0, RCLike.re (q x)) = _
  rw [integral_re qi,RCLike.re_to_complex]
  unfold q
  rw [integral_const_mul,integral_exp_mul_complex_Ioi u,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    neg_div_neg_eq,← mul_div_assoc,mul_one]

def frequency (y : ℝ) : ℂ := ⟨1/2,y⟩
def response (y x : ℝ) :=
  wave 0 (1/(2*frequency y)) x +
    wave 2 (1/(2*(2-frequency y))) x +
    wave (frequency y) (1/(frequency y*(frequency y-2))) x

theorem fractions (t p : ℂ) (ht : t ≠ 0) (ht' : t+2 ≠ 0)
    (hp : p ≠ 0) (hp' : p-2 ≠ 0) (he : t+p ≠ 0) :
    (1/(2*p))/(t+0) + (1/(2*(2-p)))/(t+2) + (1/(p*(p-2)))/(t+p) =
      (1/(t+p))/(t*(t+2)) := by
  rw [show 2-p=-(p-2) by ring,add_zero]
  field_simp
  ring

theorem transfer (ht : 0 < t) (y : ℝ) :
    ((1/(2*frequency y))/((t:ℂ)+0) + (1/(2*(2-frequency y)))/((t:ℂ)+2) +
      (1/(frequency y*(frequency y-2)))/((t:ℂ)+frequency y)).re =
    pole (t+1/2) y / (t*(t+2)) := by
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h' : (t:ℂ)+2 ≠ 0 := ne_of_apply_ne Complex.re (by simp; linarith)
  have p : frequency y ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [frequency])
  have p' : frequency y - 2 ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [frequency])
  have e : (t:ℂ) + frequency y ≠ 0 := ne_of_apply_ne Complex.re (by simp [frequency]; linarith)
  rw [fractions _ _ h h' p p' e,
    show (t:ℂ)*((t:ℂ)+2) = ↑(t*(t+2)) by push_cast; rfl,
    Complex.div_ofReal_re,Complex.div_re,Complex.normSq_apply]
  simp [frequency,pole,sq]

theorem response_lap (ht : 0 < t) (y : ℝ) :
    Transform t (response y) (pole (t+1/2) y / (t*(t+2))) := by
  rw [← transfer ht,Complex.add_re,Complex.add_re]
  exact ((wave_lap (by simpa : 0 < t + (0:ℂ).re) _).add
    (wave_lap (by simp; linarith : 0 < t + (2:ℂ).re) _)).add
      (wave_lap (by simp [frequency]; linarith : 0 < t + (frequency y).re) _)

end ElementaryRH.Laplace
