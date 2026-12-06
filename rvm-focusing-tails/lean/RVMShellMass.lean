import OAI.Analysis.VlasovMaxwell.Model

/-! Terminal momentum annuli have volume proportional to the cube of their scale. -/
noncomputable section
open MeasureTheory Set Metric OAI.RVM
open scoped ENNReal

namespace ProofGraph.RVMTails

/-- Half-open version of the terminal annulus used by the focusing packets. -/
def shell (P : ℝ) : Set Vec := ball 0 (5*P/3) \ ball 0 (4*P/3)

theorem shell_volume {P : ℝ} (hP : 0 < P) :
    volume.real (shell P) = (244 * Real.pi / 81) * P^3 := by
  rw [shell, measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball measure_ball_lt_top.ne]
  simp [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 5*P/3),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*P/3),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  ring

/-- If the plateaus persist on all sufficiently large terminal annuli, divergence of
their weights is incompatible with an integrable momentum slice. -/
theorem not_integrable_of_shell_plateaus {f : Vec → ℝ} {P w : ℕ → ℝ} (hP : ∀ k, 0 < P k)
    (hsep : ∀ k l, k < l → 5*P k ≤ 4*P l) (hw : ∀ k, 0 ≤ w k) (hdiv : ¬ Summable w)
    (N : ℕ) (hplateau : ∀ k ≥ N, ∀ p ∈ shell (P k), w k / (P k)^3 ≤ f p) :
    ¬ Integrable f := by
  intro hi
  let S := fun k : ℕ => shell (P (k+N))
  have hmeas k : MeasurableSet (S k) := measurableSet_ball.diff measurableSet_ball
  have disj {i j : ℕ} (hij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    intro p hp hj
    apply hj.2
    have h := hsep (i+N) (j+N) (by omega)
    exact ball_subset_ball (by linarith : 5*P (i+N)/3 ≤ 4*P (j+N)/3) hp.1
  have hdisj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun _ _ hij => hij.lt_or_gt.elim disj (fun h => (disj h).symm)
  have hsum := (hasSum_integral_iUnion hmeas hdisj hi.integrableOn).summable
  let c := 244 * Real.pi / 81
  have hc : 0 < c := by dsimp [c]; positivity
  have hlow (n : ℕ) : c * w (n+N) ≤ ∫ p in S n, f p := by
    let k := n+N
    have hfin : volume (S n) ≠ ⊤ := (measure_mono (show S n ⊆ ball 0 (5*P k/3) from sdiff_subset)).trans_lt measure_ball_lt_top |>.ne
    have h := setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn (hmeas n)
      (hplateau k (by dsimp [k]; omega))
    rw [setIntegral_const, smul_eq_mul, show S n = shell (P k) from rfl, shell_volume (hP k)] at h
    convert h using 1
    dsimp [c,k]
    field_simp [(hP (n+N)).ne']
  have hs := hsum.of_nonneg_of_le (fun n => mul_nonneg hc.le (hw (n+N))) hlow
  exact hdiv ((summable_nat_add_iff N).1 ((summable_mul_left_iff hc.ne').1 hs))

end ProofGraph.RVMTails
