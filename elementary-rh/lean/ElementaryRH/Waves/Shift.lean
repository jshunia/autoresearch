import ElementaryRH.Waves.Response

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

open Moments

theorem Jdot_shift (ha : 0 < a) :
    Jdot (a+2:ℂ) = 1/(π:ℂ) * (1/2) * J a + 1/(π:ℂ) * (a/2) * Jdot a := by
  have j := J_real_deriv (show 0 < a+2 by linarith)
  have d := j.scomp a ((hasDerivAt_id' a).add_const 2)
  have r := ((((deriv_real a).div_const 2).const_mul (1/(π:ℂ))).mul (J_real_deriv ha))
  have h : (fun u : ℝ => J ↑(u+2)) =ᶠ[𝓝 a]
      (fun u : ℝ => (1/(π:ℂ) * (u/2)) * J u) := by
    filter_upwards [lt_mem_nhds ha] with u hu
    push_cast
    exact J_shift hu
  have e := d.unique (r.congr_of_eventuallyEq h)
  simpa using e

theorem R_shift (ha : 0 < a) : Moments.R (a+2) = Moments.R a + 1/a := by
  have hz : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hj := J_nonzero (show 0 < (a:ℂ).re from ha)
  have e : Jdot (a+2:ℂ)/J (a+2:ℂ) = Jdot a/J a + 1/(a:ℂ) := by
    rw [Jdot_shift ha,J_shift (show 0 < (a:ℂ).re from ha)]
    field_simp
    ring
  rw [Moments.R,Complex.ofReal_add,Complex.ofReal_ofNat,e,Complex.add_re,
    ← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re,Moments.R]

def hTerm (j : ℕ) : ℝ := 1/(2*j+2)
def kTerm (j : ℕ) : ℝ := 2*j+3
def diff (j : ℕ) := hTerm j - 1/kTerm j
def changeTerm (t : ℝ) (j : ℕ) := 1/kTerm j - 1/(t+kTerm j)
def base := Moments.R 2 + ∑' j, diff j

theorem harm_R (n : ℕ) :
    Moments.R (2*n+2) = Moments.R 2 + ∑ j ∈ range n, hTerm j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show 2*((n:ℝ)+1)+2=2*n+2+2 by ring,R_shift (by positivity : 0 < 2*(n:ℝ)+2),
      ih,sum_range_succ,add_assoc,hTerm]

theorem diff_sum : Summable diff := by
  apply summable_of_sum_range_le (c:=1)
  · intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (by unfold kTerm; linarith))
  intro n
  calc
    _ ≤ ∑ j ∈ range n, (hTerm j - hTerm (j+1)) := by
      refine sum_le_sum fun j _ => sub_le_sub_left ?_ _
      unfold hTerm kTerm
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ _ := by
      rw [sum_range_sub']
      have l : 0 ≤ hTerm n := by unfold hTerm; positivity
      rw [show hTerm 0 = 1/2 by norm_num [hTerm]]
      linarith

theorem change_eq (n l : ℕ) :
    (∑ j ∈ range l, changeTerm (Odd n) j) =
      (∑ j ∈ range (n+1), hTerm j) - (∑ j ∈ range (n+1), hTerm (l+j)) -
      ∑ j ∈ range l, diff j := by
  have e (j : ℕ) : changeTerm (Odd n) j = hTerm j - hTerm (n+1+j) - diff j := by
    unfold changeTerm Odd hTerm kTerm diff
    unfold hTerm kTerm
    push_cast
    ring_nf
  simp_rw [e,sum_sub_distrib]
  have h := sum_range_add hTerm (n+1) l
  rw [Nat.add_comm (n+1),sum_range_add] at h
  linarith

theorem hTerm_zero (j : ℕ) : Tendsto (fun l => hTerm (l+j)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply tendsto_atTop_add_const_right
  exact Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat j))

theorem correction_limit (n : ℕ) :
    Tendsto (fun l => base + ∑ j ∈ range l, changeTerm (Odd n) j) atTop
      (𝓝 (Moments.R (Odd n+1+2))) := by
  have f := tendsto_finsetSum (range (n+1)) fun j _ => hTerm_zero j
  simp only [sum_const_zero] at f
  have a := ((f.const_sub (∑ j ∈ range (n+1), hTerm j)).sub
    diff_sum.hasSum.tendsto_sum_nat).const_add base
  simp_rw [change_eq]
  rw [show Odd n+1+2 = 2*((n+1:ℕ):ℝ)+2 by unfold Odd; push_cast; ring,harm_R]
  convert a using 2
  unfold base
  ring

end ElementaryRH.Laplace
