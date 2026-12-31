import ElementaryRH.Spectra.Uniform

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

open Moments
variable {R x t : ℝ} {z w : ℂ}

theorem root_sequence : ∃ r : ℕ → FiniteRoots, ∀ l, Factors (approx l) (r l).node := by
  have h (l : ℕ) : (approx l).eval 0 ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (approx_lower l))
  choose n a g using fun l => factors (approx l) (h l)
  exact ⟨fun l => ⟨n l,a l⟩,g⟩

theorem exact_limit {r : ℕ → FiniteRoots} (h : ∀ l, Factors (approx l) (r l).node)
    (ht : 0 < t) : Tendsto (fun l => (r l).exactSum t) atTop (𝓝 (Moments.D (1/2+t))) := by
  have e : P (1/2+(t:ℂ)) ≠ 0 := P_right log_central_gcd (by simp; linarith)
  have d := (approxD_limit t).div (approx_limit t) e
  have j := Complex.continuous_re.continuousAt.tendsto.comp d
  rw [Moments.D,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  refine j.congr' ?_
  filter_upwards [(approx_limit t).eventually_ne e] with l hl
  exact (h l).paired_deriv (fun u => approx_even l u) (approx_deriv t l) hl

theorem total_limit {r : ℕ → FiniteRoots} (h : ∀ l, Factors (approx l) (r l).node)
    (ht : 0 < t) : Tendsto (fun l => (r l).total t) atTop (𝓝 (Moments.D (1/2+t))) := by
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  have q := difference_limit (r:=r)
    (fun l => count_estimate (h l) (approx_lower l) (approx_growth l)) (by positivity) ht
    (approx_axis r h)
  simpa only [sub_add_cancel,zero_add] using q.add (exact_limit h ht)

def FiniteRoots.kept (r : FiniteRoots) := univ.filter (fun i => |(r.node i).re| ≤ 1)
def massTerm (y : ℝ) := 1/(1/4+y^2)
def FiniteRoots.mass (r : FiniteRoots) := ∑ i ∈ r.kept, massTerm (r.node i).im

theorem total_eq (r : FiniteRoots) (t : ℝ) :
    r.total t = ∑ i ∈ r.kept, pole t (r.node i).im := by
  rw [FiniteRoots.kept,sum_filter]
  rfl

theorem mass_eq (r : FiniteRoots) : r.mass = 2 * r.total (1/2) := by
  rw [FiniteRoots.mass,total_eq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold massTerm pole
  ring

theorem mass_limit {r : ℕ → FiniteRoots} (h : ∀ l, Factors (approx l) (r l).node) :
    Tendsto (fun l => (r l).mass) atTop (𝓝 (2 * (Pdot 1).re)) := by
  simp_rw [mass_eq]
  have u := (total_limit h (by norm_num : (0:ℝ)<1/2)).const_mul 2
  norm_num [Moments.D,P_one] at u
  exact u

theorem spectral_bound :
    ∃ r : ℕ → FiniteRoots,
      (∀ t : ℝ, 0 < t → Tendsto (fun l => (r l).total t) atTop (𝓝 (Moments.D (1/2+t)))) ∧
      Tendsto (fun l => (r l).mass) atTop (𝓝 (2*(Pdot 1).re)) ∧
      ∀ᶠ l in atTop, (r l).mass < 1/20 := by
  obtain ⟨r,h⟩ := root_sequence
  exact ⟨r,fun _ ht => total_limit h ht,mass_limit h,
    (mass_limit h).eventually (gt_mem_nhds (by linarith [Pdot_small]))⟩

end ElementaryRH.Spectral
