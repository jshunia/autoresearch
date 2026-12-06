import RVMFocusing
import RVMShellMass

/-! A necessary condition for finite charge at the focus, stated entirely on the initial slice. -/
noncomputable section
open MeasureTheory Set Metric Filter OAI.RVM

namespace ProofGraph.RVMTails

/-- The growth assumptions say that the shell radii and the products of radius and
plateau width tend to infinity. No symmetry assumption is imposed on the evolution. -/
theorem initial_plateaus_force_nonintegrable (s : Solution)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace)
    (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace) (heq : EquationsBefore s 1)
    {P δ w : ℕ → ℝ} (hP : ∀ k, 0 < P k) (hsep : ∀ k l, k < l → 5*P k ≤ 4*P l)
    (hlarge : Tendsto P atTop atTop) (hwidth : Tendsto (fun k => δ k * P k) atTop atTop)
    (hw : ∀ k, 0 ≤ w k) (hdiv : ¬ Summable w)
    (hplateau : ∀ k y v, 5*P k/4 ≤ ‖v‖ → ‖v‖ ≤ 7*P k/4 → ‖y + velocity v‖ ≤ δ k →
      w k / (P k)^3 ≤ s.f (0,y,v)) : ¬ Integrable (fun p : Vec => s.f (1,0,p)) := by
  obtain ⟨K,hK,hback⟩ := focusing_transport s hf hE hB heq
  obtain ⟨N₁,hN₁⟩ := (tendsto_atTop_atTop.mp hlarge) (12*K)
  obtain ⟨N₂,hN₂⟩ := (tendsto_atTop_atTop.mp hwidth) (4*K)
  apply not_integrable_of_shell_plateaus hP hsep hw hdiv (max N₁ N₂)
  intro k hk p hp
  have hscale := hN₁ k ((le_max_left _ _).trans hk)
  have hsize := hN₂ k ((le_max_right _ _).trans hk)
  have hinner : 4*P k/3 ≤ ‖p‖ := by simpa [mem_ball, dist_zero_right] using hp.2
  have houter : ‖p‖ < 5*P k/3 := by simpa [mem_ball, dist_zero_right] using hp.1
  have hq : ‖p‖ ≤ q p := (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
  obtain ⟨y,v,hd,hfoc,hval⟩ := hback p (by linarith [hP k])
  have hnorm := abs_norm_sub_norm_le v p
  rw [abs_le] at hnorm
  have hδ : 0 ≤ δ k := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ δ k * P k) (hP k)
  rw [hval]
  apply hplateau k y v (by linarith) (by linarith)
  apply hfoc.trans ((div_le_iff₀ (q_pos p)).2 ?_)
  exact hsize.trans (mul_le_mul_of_nonneg_left (by linarith [hP k]) hδ)

/-- The unweighted scales of the manuscript, starting at P = 1024 and width 1/16.
Only initial lower bounds on the primary packets are used here. -/
theorem manuscript_plateaus_force_nonintegrable (s : Solution)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace) (hE : ContDiffOn ℝ 1 s.E fieldHalfSpace)
    (hB : ContDiffOn ℝ 1 s.B fieldHalfSpace) (heq : EquationsBefore s 1)
    (hplateau : ∀ (k : ℕ) (y v : Vec), let P := (1024 : ℝ)^(k+1)
      5*P/4 ≤ ‖v‖ → ‖v‖ ≤ 7*P/4 → ‖y + velocity v‖ ≤ (1/16 : ℝ)^(k+1) →
      1 / P^3 ≤ s.f (0,y,v)) : ¬ Integrable (fun p : Vec => s.f (1,0,p)) := by
  apply initial_plateaus_force_nonintegrable s hf hE hB heq
    (P := fun k => 1024^(k+1)) (δ := fun k => (1/16 : ℝ)^(k+1)) (w := fun _ => 1)
  · exact fun _ => by positivity
  · intro k l hkl
    have h : (1024 : ℝ)^((k+1)+1) ≤ 1024^(l+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h
    linarith [show 0 < (1024 : ℝ)^(k+1) by positivity]
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 1024)).comp
      (tendsto_add_atTop_nat 1)
  · simp only [← mul_pow, show (1/16 : ℝ) * 1024 = 64 by norm_num]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 64)).comp
      (tendsto_add_atTop_nat 1)
  · simp
  · simp [summable_const_iff]
  · exact hplateau

end ProofGraph.RVMTails
