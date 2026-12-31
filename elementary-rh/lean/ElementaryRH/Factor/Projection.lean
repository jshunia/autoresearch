import ElementaryRH.Factor.Derivative

noncomputable section
open MeasureTheory Real Filter Finset Polynomial
open scoped Topology Classical ComplexConjugate
namespace ElementaryRH.Spectral

variable {r k n : ℕ} {p : ℂ[X]} {a : Fin n → ℂ} {z w : ℂ} {R S M : ℝ}

variable {t K δ : ℝ}

theorem paired_tail (ht : 0 < t) (hz : 2*t ≤ ‖z‖) :
    |paired t z| ≤ 2*t * (1/‖z‖^2) := by
  have h := norm_sub_norm_le (z^2) ((t:ℂ)^2)
  rw [norm_sub_rev,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le] at h
  have l : ‖z‖^2 / 2 ≤ ‖(t:ℂ)^2-z^2‖ := by nlinarith
  have p : 0 < ‖z‖ := by linarith
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact (div_le_div_of_nonneg_left ht.le (by positivity) l).trans_eq (by ring)

theorem projected_tail (ht : 0 < t) (hz : 2 ≤ ‖z‖) :
    |projected t z| ≤ 2*t * (1/‖z‖^2) := by
  unfold projected
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have u := Complex.sq_norm z
    rw [Complex.normSq_apply] at u
    have l : ‖z‖^2 / 2 ≤ t^2 + z.im^2 := by nlinarith
    have p : 0 < ‖z‖ := by linarith
    rw [pole,abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_left ht.le (by positivity) l).trans_eq (by ring)
  · rw [abs_zero]; positivity

theorem paired_at_axis (hz : z.re = 0) (t : ℝ) :
    (t:ℂ)^2 - z^2 = ↑(t^2+z.im^2 : ℝ) := by
  apply Complex.ext <;> simp [sq,Complex.mul_re,Complex.mul_im,hz]

theorem small_at_axis (ht : 0 < t) (hz : z.re = 0) (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 z, |projected t w - paired t w| < δ := by
  have g : (t:ℂ)^2-z^2 ≠ 0 := by rw [paired_at_axis hz]; exact_mod_cast (by positivity : t^2+z.im^2 ≠ 0)
  have c : ContinuousAt (fun w : ℂ => |pole t w.im - paired t w|) z := by
    unfold paired pole
    fun_prop (disch := first | exact g | positivity)
  have l : |pole t z.im - paired t z| < δ := by
    rw [paired,paired_at_axis hz,← Complex.ofReal_div,Complex.ofReal_re,pole,sub_self,abs_zero]
    exact hδ
  have u : |z.re| < 1 := by simp [hz]
  filter_upwards [c.eventually (gt_mem_nhds l),Complex.continuous_re.abs.continuousAt.eventually
    (gt_mem_nhds u)] with w hw hw'
  rw [projected,ite_eq_left (le_of_lt hw')]
  exact hw

theorem difference_bound (h : Density a K) (hK : 0 ≤ K) (ht : 0 < t) (hR : 2 ≤ R)
    (hr : 2*t ≤ R) (hδ : 0 < δ)
    (u : ∀ i, ‖a i‖ ≤ R → |projected t (a i) - paired t (a i)| < δ) :
    |(∑ i, projected t (a i)) - ∑ i, paired t (a i)| ≤
      K*R*√R*δ + 4*t*(16*K/√R) := by
  have h₁ : 1 ≤ R := by linarith
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (h R h₁) hδ.le)
    (mul_le_mul_of_nonneg_left (tail_bound h hK h₁) (show 0 ≤ 4*t by positivity)))
  rw [← nsmul_eq_mul,← sum_const,points,sum_filter,tailSum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases e : ‖a i‖ ≤ R
  · simp only [e,ite_true,mul_zero,add_zero]
    exact (u i e).le
  simp only [e,ite_false,zero_add]
  have l := (not_le.mp e).le
  apply (abs_sub _ _).trans
  linarith only [paired_tail ht (hr.trans l),projected_tail ht (hR.trans l)]

structure FiniteRoots where
  count : ℕ
  node : Fin count → ℂ

def FiniteRoots.total (r : FiniteRoots) (t : ℝ) := ∑ i, projected t (r.node i)
def FiniteRoots.exactSum (r : FiniteRoots) (t : ℝ) := ∑ i, paired t (r.node i)

def AxisLimit (r : ℕ → FiniteRoots) :=
  ∀ (R : ℝ) (U : Set ℂ), IsOpen U → (∀ z : ℂ, z.re = 0 → z ∈ U) →
    ∀ᶠ l in atTop, ∀ i, ‖(r l).node i‖ ≤ R → (r l).node i ∈ U

theorem difference_limit {r : ℕ → FiniteRoots} (h : ∀ l, Density (r l).node K)
    (hK : 0 ≤ K) (ht : 0 < t) (ha : AxisLimit r) :
    Tendsto (fun l => (r l).total t - (r l).exactSum t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have L : Tendsto (fun R : ℝ => 4*t*(16*K/√R)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=16*K)).div_atTop tendsto_sqrt_atTop).const_mul (4*t)
  obtain ⟨R,hR,hr,hs⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop (2*t)).and
    (L.eventually (gt_mem_nhds (half_pos hε))))).exists
  have p : 0 < R := by linarith
  let δ := ε/2/(K*R*√R+1)
  have hδ : 0 < δ := by unfold δ; positivity
  let U := {z : ℂ | |projected t z - paired t z| < δ}
  have hu := ha R (interior U) isOpen_interior (fun z hz =>
    mem_interior_iff_mem_nhds.mpr (small_at_axis ht hz hδ))
  filter_upwards [hu] with l hl
  rw [Real.dist_eq,sub_zero]
  apply (difference_bound (h l) hK ht hR hr hδ (fun i hi => show (r l).node i ∈ U from interior_subset (hl i hi))).trans_lt
  have q : (K*R*√R+1)*δ = ε/2 := by
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith

end ElementaryRH.Spectral
