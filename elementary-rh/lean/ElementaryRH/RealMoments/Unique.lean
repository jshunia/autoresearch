import ElementaryRH.RealMoments.Expansion

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments

variable {a r : ℝ} {c : ℕ → ℂ}

def NullSeries (c : ℕ → ℂ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < r → HasSum (fun n => c n * (t:ℂ)^n) 0

theorem NullSeries.head (h : NullSeries c r) (hr : 0 < r) : c 0 = 0 := by
  let b := r/2
  have hb : 0 < b := by unfold b; linarith
  have bh : b < r := by unfold b; linarith
  let f (t : ℝ) (n : ℕ) := c n * (t:ℂ)^n
  have g : Summable (fun n => ‖f b n‖) := summable_norm_iff.mpr (h b hb bh).summable
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb
  have l : Tendsto (fun t => ∑' n, f t n) (𝓝[>] 0) (𝓝 (∑' n, f 0 n)) := by
    apply tendsto_tsum_of_dominated_convergence g
    · exact fun n => tendsto_nhdsWithin_of_tendsto_nhds ((show Continuous (fun t => f t n)
        by unfold f; fun_prop).tendsto _)
    · filter_upwards [e] with t ht n
      simp only [f,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1.le,Real.norm_of_nonneg hb.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)
  have p : (∑' n, f 0 n) = c 0 := by
    rw [tsum_eq_single 0 (fun n hn => by simp [f,zero_pow hn])]
    simp [f]
  rw [p] at l
  apply tendsto_nhds_unique l (f:=fun t => ∑' n, f t n)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [e] with t ht
  exact (h t ht.1 (ht.2.trans bh)).tsum_eq.symm

theorem NullSeries.tail (h : NullSeries c r) (hr : 0 < r) :
    NullSeries (fun n => c (n+1)) r := by
  intro t ht hu
  have e := (hasSum_nat_add_iff' 1).mpr (h t ht hu)
  simp only [sum_range_one,h.head hr,zero_mul,sub_self] at e
  have p : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simpa only [pow_succ,← mul_assoc,mul_inv_cancel_right₀ p,zero_mul] using e.mul_right (t:ℂ)⁻¹

theorem NullSeries.all (h : NullSeries c r) (hr : 0 < r) (n : ℕ) : c n = 0 := by
  induction n generalizing c with
  | zero => exact h.head hr
  | succ n ih => exact ih (h.tail hr)

theorem expanded_zero {F : ℂ → ℂ}
    (he : ∀ a : ℝ, 1 < a → Expanded F a (a-1/2))
    (hu : ∀ a : ℝ, 1 < a → F a = 0) (s : ℂ) (hs : 1/2 < s.re) :
    F s = 0 := by
  let a := max 2 ((‖s‖^2+1)/(2*s.re-1))
  have ha : 1 < a := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have r : 0 < a-1/2 := by linarith
  have ht : ‖s - a‖ < a-1/2 := by
    have b := (div_le_iff₀ (by linarith : 0 < 2*s.re-1)).mp
      (show (‖s‖^2+1)/(2*s.re-1) ≤ a from le_max_right ..)
    have e : ‖s - a‖^2 = ‖s‖^2 - 2*a*s.re + a^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_im,Complex.ofReal_re]
      ring
    nlinarith
  obtain ⟨c,hc⟩ := he a ha
  have h : NullSeries c (a-1/2) := by
    intro t ht hb
    have q := hc t (by rw [Complex.norm_real,Real.norm_of_nonneg ht.le]; exact hb)
    rw [← Complex.ofReal_add,hu (a+t) (by linarith)] at q
    exact q
  have q := hc _ ht
  rw [add_sub_cancel] at q
  simpa only [h.all r,zero_mul,tsum_zero] using q.tsum_eq.symm

end ElementaryRH.Moments
