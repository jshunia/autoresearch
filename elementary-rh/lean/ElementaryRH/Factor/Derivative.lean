import ElementaryRH.Factor.Tails
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

variable {r k n : ℕ} {p : ℂ[X]} {a : Fin n → ℂ} {z w : ℂ} {R S M : ℝ}

variable {t : ℝ} {u v : ℂ}

theorem Factors.root (hf : Factors p a) (i : Fin n) : p.eval (a i) = 0 := by
  rw [hf.expand,prod_eq_zero (mem_univ i),mul_zero]
  rw [div_self (hf.nonzero i),sub_self]

theorem Factors.log_deriv (hf : Factors p a) {f : ℝ → ℂ} (hd : HasDerivAt f u t)
    (hv : HasDerivAt (fun x => p.eval (f x)) v t) (h : p.eval (f t) ≠ 0) :
    v / p.eval (f t) = ∑ i, u/(f t - a i) := by
  have d : ∀ i ∈ (univ : Finset (Fin n)), HasDerivAt (fun x => 1 - f x / a i) (-(u/a i)) t :=
    fun i _ => (hd.div_const (a i)).const_sub 1
  have e := hv.unique (((HasDerivAt.fun_finsetProd (f:=fun i x => 1-f x/a i) d).const_mul
    (p.eval 0)).congr_of_eventuallyEq (Eventually.of_forall (fun x => hf.expand (f x))))
  rw [div_eq_iff h,e,hf.expand (f t),mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have z := hf.nonzero i
  have y : f t - a i ≠ 0 := sub_ne_zero.mpr fun he => h (he.symm ▸ hf.root i)
  rw [smul_eq_mul,← prod_erase_mul _ (fun j => 1-f t/a j) hi]
  field_simp
  ring

def paired (t : ℝ) (z : ℂ) := ((t:ℂ)/((t:ℂ)^2-z^2)).re
def pole (t y : ℝ) := t / (t^2 + y^2)
def projected (t : ℝ) (z : ℂ) := if |z.re| ≤ 1 then pole t z.im else 0

theorem paired_eq (h : (t:ℂ)-z ≠ 0) (g : -(t:ℂ)-z ≠ 0) :
    paired t z = ((1/((t:ℂ)-z) + (-1)/(-(t:ℂ)-z))/2).re := by
  have e : (t:ℂ)^2-z^2 = -((t:ℂ)-z)*(-(t:ℂ)-z) := by ring
  unfold paired
  rw [e]
  congr 1
  field_simp
  ring

theorem Factors.paired_deriv (hf : Factors p a) (he : ∀ u : ℝ, p.eval (-u:ℂ) = p.eval (u:ℂ))
    (hv : HasDerivAt (fun x : ℝ => p.eval (x:ℂ)) v t) (h : p.eval (t:ℂ) ≠ 0) :
    (v / p.eval (t:ℂ)).re = ∑ i, paired t (a i) := by
  have d : HasDerivAt Complex.ofReal (1:ℂ) t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have w : HasDerivAt (fun u : ℝ => p.eval (-u:ℂ)) v t :=
    hv.congr_of_eventuallyEq (Eventually.of_forall he)
  have j := hf.log_deriv d hv h
  have l : p.eval (-t:ℂ) ≠ 0 := by rw [he]; exact h
  have k := hf.log_deriv d.neg w l
  change v / p.eval (-t:ℂ) = ∑ i, (-1)/(-(t:ℂ)-a i) at k
  rw [he] at k
  calc
    _ = (((∑ i, (1:ℂ)/((t:ℂ)-a i)) + ∑ i, (-1)/(-(t:ℂ)-a i))/2).re := by
      rw [← j,← k]; ring_nf
    _ = _ := by
      rw [← sum_add_distrib,Finset.sum_div,Complex.re_sum]
      refine sum_congr rfl fun i _ => (paired_eq ?_ ?_).symm
      · exact sub_ne_zero.mpr fun e => h (e.symm ▸ hf.root i)
      · exact sub_ne_zero.mpr fun e => l (e.symm ▸ hf.root i)

end ElementaryRH.Spectral
