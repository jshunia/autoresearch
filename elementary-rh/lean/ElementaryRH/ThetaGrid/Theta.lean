import ElementaryRH.ThetaGrid.CosineLimit

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

theorem paired_limit {a : ℝ} (ha : 0 < a) :
    √π*√a * (1+2*∑' j : ℕ, exp (-(a*π^2)*(j+1:ℝ)^2)) =
      1+2*∑' j : ℕ, exp (-(1/a)*(j+1:ℝ)^2) := by
  have l := (middle_limit ha).mul (((cosine_sum_limit ha).const_mul 2).const_add 1)
  have r := ((ratio_sum_limit ha).const_mul 2).const_add 1
  exact tendsto_nhds_unique (l.congr (fun m => binomial_fourier m (lengthAt a m))) r

end ElementaryRH.Binomial

namespace ElementaryRH

def heat (x : ℝ) := ∑' j : ℕ, exp (-π*x*(j+1:ℝ)^2)

theorem heat_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => exp (-π*x*(j+1:ℝ)^2)) := by
  simpa only [neg_mul] using Binomial.summable_bell (show 0 < π*x by positivity)

theorem heat_pos {x : ℝ} (hx : 0 < x) : 0 < heat x :=
  (heat_summable hx).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem binomial_theta {x : ℝ} (hx : 0 < x) :
    √x * (1+2*heat x) = 1 + 2*heat (1/x) := by
  have h := Binomial.paired_limit (by positivity : 0 < 1/(π*x))
  rw [show (1/(π*x))*π^2 = π*(1/x) by field_simp,one_div_one_div,
    ← sqrt_mul pi_pos.le,show π*(1/(π*x)) = 1/x by field_simp,sqrt_div zero_le_one,
    sqrt_one,one_div,inv_mul_eq_div,div_eq_iff (sqrt_pos_of_pos hx).ne'] at h
  rw [mul_comm]
  simpa only [heat,neg_mul] using h.symm

end ElementaryRH
