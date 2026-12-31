import ElementaryRH.Regularized.Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

open HurwitzZeta
variable {a b x y : ℝ} {s : ℂ}

theorem kernel_heat (hx : 0 < x) : evenKernel 0 x = 1+2*heat x := by
  have h := hasSum_nat_cosKernel₀ 0 hx
  simp only [mul_zero,zero_mul,cos_zero,mul_one,AddCircle.coe_zero] at h
  have e : 2 * heat x = cosKernel 0 x - 1 := by
    unfold heat
    rw [← tsum_mul_left]
    exact (h.congr_fun (fun n => by rw [mul_right_comm (-π) x])).tsum_eq
  rw [evenKernel_eq_cosKernel_of_zero,e]
  ring

theorem modified (hx : 0 < x) : (hurwitzEvenFEPair 0).f_modif x = adjusted x := by
  have a : (hurwitzEvenFEPair 0).f = Complex.ofReal ∘ evenKernel 0 := rfl
  have b : (hurwitzEvenFEPair 0).f₀ = 1 := by
    change (if (0 : UnitAddCircle) = 0 then (1:ℂ) else 0) = 1
    simp
  have c : (hurwitzEvenFEPair 0).ε = 1 := rfl
  have d : (hurwitzEvenFEPair 0).k = 1/2 := rfl
  have e : (hurwitzEvenFEPair 0).g₀ = 1 := rfl
  simp only [WeakFEPair.f_modif,Pi.add_apply,a,b,c,d,e,Function.comp_apply,
    smul_eq_mul,one_mul,mul_one,adjusted]
  simp only [Set.indicator, kernel_heat hx]

theorem identification (s : ℂ) : completedRiemannZeta₀ s = integralPart s := by
  rw [completedRiemannZeta₀,completedHurwitzZetaEven₀,WeakFEPair.Λ₀,mellin,integralPart]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [smul_eq_mul,modified hx,integrand]

theorem value_eq (s : ℂ) : riemannZeta s = value s := by
  rcases eq_or_ne s 0 with h|h
  · simp [h,value,riemannZeta_zero]
  rw [riemannZeta_eq_completedRiemannZeta₀ h,identification,value,ite_eq_right h]

end ElementaryRH.Moments

namespace ElementaryRH

theorem riemann_hypothesis_of_gcd (hG : CentralBound) : RiemannHypothesis := by
  intro s hz
  rw [Moments.value_eq] at hz
  exact Moments.value_critical_line hG s hz

end ElementaryRH
