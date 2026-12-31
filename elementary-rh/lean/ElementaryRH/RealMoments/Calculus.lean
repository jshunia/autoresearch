import ElementaryRH.RealMoments.Table

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {w p : α → ℝ}
  {D : Set ℝ} {s : ℂ} {a r : ℝ}

omit [MeasurableSpace α] in
theorem near_term (w p : α → ℝ) {z s : ℂ} (hz : z ∈ Metric.ball s r) (x : α) :
    ‖term w p z x‖ ≤ |w x| * exp (s.re*p x + r*|p x|) := by
  rw [norm_term]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply exp_le_exp.mpr
  have q : |z.re-s.re| ≤ r := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [Metric.mem_ball,dist_eq_norm] using
      (Metric.mem_ball.mp hz).le)
  have b := le_abs_self ((z.re-s.re)*p x)
  rw [abs_mul] at b
  linarith only [b,mul_le_mul_of_nonneg_right q (abs_nonneg (p x))]

theorem Table.cont (h : Table μ w p D) (hs : s.re ∈ D) : ContinuousAt (moment μ w p) s := by
  obtain ⟨r,hr,lo,hi⟩ := h.sides hs
  refine continuousAt_of_dominated (Eventually.of_forall fun z => (h.meas z).aestronglyMeasurable)
    ?_ (h.integrable_abs lo hi) (Eventually.of_forall fun x => ?_)
  · filter_upwards [Metric.ball_mem_nhds s hr] with z hz
    exact Eventually.of_forall (near_term w p hz)
  · unfold term; fun_prop

omit [MeasurableSpace α] in
theorem term_deriv (w p : α → ℝ) {f : ℝ → ℂ} {k : ℂ} {t : ℝ} (hf : HasDerivAt f k t) (x : α) :
    HasDerivAt (fun y => term w p (f y) x)
      (term (fun u => w u*p u) p (f t) x * k) t := by
  unfold term
  convert ((hf.mul_const (p x:ℂ)).cexp.const_mul (w x:ℂ)) using 1
  push_cast
  ring

theorem Table.deriv (h : Table μ w p D) {f : ℝ → ℂ} {k : ℂ} (t : ℝ)
    (hf : ∀ u : ℝ, HasDerivAt f k u) (hs : (f t).re ∈ D) :
    HasDerivAt (fun u => moment μ w p (f u)) (dot μ w p (f t)*k) t := by
  obtain ⟨r,hr,lo,hi⟩ := h.sides hs
  have e := (hf t).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f t) hr)
  let F (y : ℝ) (x : α) := term w p (f y) x
  let G (y : ℝ) (x : α) := term (fun u => w u*p u) p (f y) x * k
  have gm : AEStronglyMeasurable (G t) μ :=
    ((h.derive.integrable hs).mul_const k).aestronglyMeasurable
  have gb : ∀ᵐ x ∂μ, ∀ y ∈ f ⁻¹' Metric.ball (f t) r, ‖G y x‖ ≤
      |w x*p x| * exp ((f t).re*p x + r*|p x|) * ‖k‖ := by
    refine Eventually.of_forall fun x y hy => ?_
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (near_term _ p (z:=f y) hy x) (norm_nonneg _)
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) e
    (Eventually.of_forall fun y => (h.meas (f y)).aestronglyMeasurable)
    (h.integrable hs) gm gb ((h.derive.integrable_abs lo hi).mul_const ‖k‖)
    (Eventually.of_forall fun x y _ => term_deriv w p (hf y) x)).2
  unfold G at d
  rw [integral_mul_const] at d
  exact d

theorem deriv_real (t : ℝ) : HasDerivAt Complex.ofReal (1:ℂ) t := by
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp

theorem Table.real_deriv (h : Table μ w p D) (ha : a ∈ D) :
    HasDerivAt (fun u : ℝ => moment μ w p u) (dot μ w p a) a := by
  simpa only [mul_one] using h.deriv a deriv_real ha

end ElementaryRH.Moments
