import ElementaryRH.Tents.Tent

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Finset Chebyshev
open ArithmeticFunction (vonMangoldt_nonneg)
open scoped ArithmeticFunction
variable {f g : ℝ → ℝ} {B K r S a u y : ℝ}

def Vtent (r y : ℝ) := sample (tent r) y - 1
def Utent (r y : ℝ) := Vtent r y - Vtent r (y+c)
def tentCost := 2*(6*exp 2+1)

theorem tentCost_pos : 0 < tentCost := by unfold tentCost; positivity

theorem Vtent_cont (hr : 0 < r) : Continuous (Vtent r) :=
  (sample_tent_cont hr).sub continuous_const

theorem Utent_cont (hr : 0 < r) : Continuous (Utent r) :=
  (Vtent_cont hr).sub ((Vtent_cont hr).comp (continuous_id.add continuous_const))

theorem sample_tent_bound (hr : 0 < r) (hu : r ≤ 1) (y : ℝ) :
    0 ≤ sample (tent r) y ∧ sample (tent r) y ≤ 6*exp 2*r⁻¹ := by
  rw [sample_cut (S:=r) (fun _ h => tent_off hr h.le)
    (show y+r ≤ y+1 by linarith)]
  refine ⟨sum_nonneg (fun _ _ => mul_nonneg (weight_nonneg _) (tent_val hr _).1),?_⟩
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊exp (y+1)⌋₊, Λ n / exp (y-1) * r⁻¹ := by
      apply sum_le_sum
      intro n hn
      by_cases h : r ≤ |log n-y|
      · rw [tent_off hr h,mul_zero]
        exact mul_nonneg (div_nonneg vonMangoldt_nonneg (exp_pos _).le) (by positivity)
      have hp : 0 < (n:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1
      have l : exp (y-1) ≤ (n:ℝ) := (le_log_iff_exp_le hp).mp
        (by linarith [(abs_lt.mp (lt_of_not_ge h)).1])
      exact mul_le_mul (div_le_div_of_nonneg_left vonMangoldt_nonneg (exp_pos _) l)
        (tent_val hr _).2 (tent_val hr _).1 (div_nonneg vonMangoldt_nonneg (exp_pos _).le)
    _ = ψ (exp (y+1))/exp (y-1)*r⁻¹ := by rw [← sum_mul,← sum_div,psi]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hr).le
      rw [div_le_iff₀ (exp_pos _),mul_assoc,← exp_add,show 2+(y-1)=y+1 by ring]
      have h := psi_le_const_mul_self (x:=exp (y+1)) (exp_pos _).le
      rw [log_four] at h
      nlinarith [c_le,exp_pos (y+1)]

theorem Vtent_bound (hr : 0 < r) (hu : r ≤ 1) (y : ℝ) :
    |Vtent r y| ≤ (6*exp 2+1)*(1+r⁻¹) := by
  obtain ⟨l,u⟩ := sample_tent_bound hr hu y
  have := inv_pos.mpr hr
  rw [Vtent,abs_le]
  constructor <;> nlinarith [exp_pos 2]

theorem signal_U (hr : 0 < r) (hu : r ≤ 1) : Signal (Utent r) (tentCost*(1+r⁻¹)) := by
  refine ⟨(Utent_cont hr).measurable,fun y => ?_⟩
  unfold Utent tentCost
  exact (abs_sub ..).trans ((add_le_add (Vtent_bound hr hu y) (Vtent_bound hr hu (y+c))).trans_eq
    (by ring))

end ElementaryRH
