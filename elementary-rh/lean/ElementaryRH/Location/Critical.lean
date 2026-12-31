import ElementaryRH.Location.Equation

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Chebyshev
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg)

variable {a b x y : ℝ} {s : ℂ}

theorem quotient_cont (hG : CentralBound) (hs : 1/2 < s.re) :
    ContinuousAt (fun z => numer z / denom z) s := by
  have p : 0 < s.re := by linarith
  have j : ContinuousAt J s := (ray_table pi_pos).cont p
  have jd : ContinuousAt Jdot s := (ray_table pi_pos).derive.cont p
  have d : ContinuousAt denom s := continuousAt_id.mul j
  exact ((j.add (continuousAt_id.mul jd)).add (d.mul
    (continuousAt_const.sub (continuousAt_id.mul (W_cont hG hs))))).div d (denom_ne hs)

theorem P_right (hG : CentralBound) (hs : 1/2 < s.re) : P s ≠ 0 := by
  refine ode_right (F:=P) (A:=fun z => numer z / denom z) (fun _ e => quotient_cont hG e)
    ?_ (by simp [P_one]) s hs
  intro k t ht
  have h := P_deriv (f := fun u => 1+(u:ℂ)*k) (k:=k) t
    (fun u => by simpa using ((deriv_real u).mul_const k).const_add 1)
  rw [equation hG ht,mul_assoc] at h
  exact h

theorem critical_line (hG : CentralBound) (s : ℂ) (h : P s = 0) : s.re = 1/2 := by
  rcases lt_trichotomy s.re (1/2) with p|p|p
  · exact (P_right hG (by simp; linarith : 1/2 < (1-s).re) ((P_reflect s).trans h)).elim
  · exact p
  · exact (P_right hG p h).elim

def D (a : ℝ) := (Pdot a / P a).re
def R (a : ℝ) := (Jdot a / J a).re

theorem D_real (hG : CentralBound) (ha : 1 < a) : D a = 1/a + 1/(a-1) + R a - psiMoment a := by
  have h := P_right hG (by simp; linarith : 1/2 < (a:ℂ).re)
  rw [D,Pdot_product ha,mul_div_cancel_right₀ _ h,Complex.sub_re,Complex.add_re,Complex.add_re,
    ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,← Complex.ofReal_div]
  rfl

end ElementaryRH.Moments
