import ElementaryRH.Symmetric.Function
import Mathlib.Analysis.PSeries

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments
open Set

variable {a b x y : ℝ} {s : ℂ}

def reciprocal (a : ℝ) (n : ℕ) := 1/(n:ℝ)^a
def numberSum (a : ℝ) := ∑' n, reciprocal a n

theorem reciprocal_summable (ha : 1 < a) : Summable (reciprocal a) :=
  Real.summable_one_div_nat_rpow.mpr ha

theorem reciprocal_zero (ha : 1 < a) : reciprocal a 0 = 0 := by
  simp [reciprocal,Real.zero_rpow (by linarith : a ≠ 0)]

theorem reciprocal_pos (a : ℝ) {n : ℕ} (hn : 0 < n) : 0 < reciprocal a n := by
  unfold reciprocal
  positivity

theorem numberSum_eq (ha : 1 < a) :
    numberSum a = ∑' n : ℕ, reciprocal a (n+1) := by
  have e := ((hasSum_nat_add_iff' 1).mpr (reciprocal_summable ha).hasSum).tsum_eq
  rw [sum_range_one,reciprocal_zero ha,sub_zero] at e
  exact e.symm

def rayPart (a : ℝ) (n : ℕ) (x : ℝ) :=
  ray (π*(n+1:ℝ)^2) x * exp (a*halfLog x)

theorem part_int (ha : 1 < a) (n : ℕ) : IntegrableOn (rayPart a n) (Set.Ioi 0) :=
  (ray_table (by positivity : 0 < π*(n+1:ℝ)^2)).int a (show 0 < a by linarith)

theorem part_integral (ha : 1 < a) (n : ℕ) :
    (∫ x in Set.Ioi 0, rayPart a n x) = ((1/π)^(a/2)*Gamma (a/2))*reciprocal a (n+1) := by
  have p := zero_lt_one.trans ha
  unfold rayPart
  rw [ray_integral p (by positivity),reciprocal,Nat.cast_add_one,
    show 1/(π*(n+1:ℝ)^2) = (1/π)*((n+1:ℝ)^2)⁻¹ by field_simp,
    mul_rpow (by positivity) (by positivity),inv_rpow (by positivity),
    ← rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(a/2) = a by push_cast; ring]
  ring

theorem part_eq (a x : ℝ) : (∑' n : ℕ, rayPart a n x) = Lheat a x := by
  unfold Lheat heatRay heat rayPart ray
  rw [← tsum_div_const,← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [show -(π*(n+1:ℝ)^2*x) = -π*x*(n+1:ℝ)^2 by ring]

theorem full_integral (ha : 1 < a) :
    (∫ x in Set.Ioi 0, Lheat a x) = ((1/π)^(a/2)*Gamma (a/2))*numberSum a := by
  have hi (n : ℕ) : (∫ x in Set.Ioi 0, ‖rayPart a n x‖) =
      ((1/π)^(a/2)*Gamma (a/2))*reciprocal a (n+1) := by
    refine Eq.trans ?_ (part_integral ha n)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have p : 0 < x := hx
    exact Real.norm_of_nonneg (by unfold rayPart ray; positivity)
  have s : Summable (fun n => ∫ x in Set.Ioi 0, ‖rayPart a n x‖) := by
    simp_rw [hi]
    exact ((summable_nat_add_iff 1).mpr (reciprocal_summable ha)).mul_left _
  have e := integral_tsum_of_summable_integral_norm (part_int ha) s
  simp_rw [part_integral ha,part_eq,tsum_mul_left] at e
  rwa [numberSum_eq ha,eq_comm]

theorem full_integrable (ha : 1 < a) : IntegrableOn (Lheat a) (Set.Ioi 0) := by
  have p : 0 < numberSum a :=
    (reciprocal_summable ha).tsum_pos (fun n => by unfold reciprocal; positivity)
      1 (reciprocal_pos a (by decide))
  have g := Gamma_pos_of_pos (show 0 < a/2 by linarith)
  by_contra h
  have e := full_integral ha
  rw [integral_undef h] at e
  exact (show 0 < ((1/π)^(a/2)*Gamma (a/2))*numberSum a by positivity).ne e

end ElementaryRH.Moments
