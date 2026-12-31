import ElementaryRH.RealMoments.Unique

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments

variable {α : Type} [MeasurableSpace α]

def term (w p : α → ℝ) (s : ℂ) (x : α) : ℂ := ↑(w x) * Complex.exp (s * ↑(p x))
def moment (μ : Measure α) (w p : α → ℝ) (s : ℂ) := ∫ x, term w p s x ∂μ
def dot (μ : Measure α) (w p : α → ℝ) := moment μ (fun x => w x*p x) p

structure Table (μ : Measure α) (w p : α → ℝ) (D : Set ℝ) : Prop where
  weight : Measurable w
  index : Measurable p
  domain : IsOpen D
  int : ∀ a ∈ D, Integrable (fun x => w x * exp (a*p x)) μ

variable {μ : Measure α} {w p : α → ℝ} {D : Set ℝ} {s : ℂ} {a b r : ℝ}

omit [MeasurableSpace α] in
theorem term_real (w p : α → ℝ) (a : ℝ) (x : α) :
    term w p a x = ↑(w x * exp (a*p x)) := by
  rw [term,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul]

theorem moment_real (μ : Measure α) (w p : α → ℝ) (a : ℝ) :
    moment μ w p a = ↑(∫ x, w x * exp (a*p x) ∂μ) := by
  simp only [moment,term_real,integral_complex_ofReal]

omit [MeasurableSpace α] in
theorem norm_term (w p : α → ℝ) (s : ℂ) (x : α) :
    ‖term w p s x‖ = |w x| *exp (s.re*p x) := by
  simp only [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem Table.meas (h : Table μ w p D) (s : ℂ) : Measurable (term w p s) := by
  have := h.weight
  have := h.index
  unfold term
  fun_prop

theorem Table.integrable (h : Table μ w p D) (hs : s.re ∈ D) : Integrable (term w p s) μ := by
  apply (h.int s.re hs).norm.mono' (h.meas s).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simp only [norm_term,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),le_refl]

theorem Table.sides (h : Table μ w p D) (ha : a ∈ D) :
    ∃ r, 0 < r ∧ a-r ∈ D ∧ a+r ∈ D := by
  obtain ⟨r,hr,e⟩ := Metric.isOpen_iff.mp h.domain a ha
  exact ⟨r/2,by positivity,e (by rw [Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_of_pos (by positivity : 0 < r/2)]; linarith),e (by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity : 0 < r/2)]; linarith)⟩

theorem Table.integrable_abs (h : Table μ w p D) (lo : a-r ∈ D) (hi : a+r ∈ D) :
    Integrable (fun x => |w x| * exp (a*p x + r*|p x|)) μ := by
  have := h.weight
  have := h.index
  refine ((h.int _ lo).norm.add (h.int _ hi).norm).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_abs,abs_of_pos (exp_pos _)]
  rcases le_total 0 (p x) with hp|hp
  · rw [abs_of_nonneg hp,← add_mul]; exact le_add_of_nonneg_left (by positivity)
  · rw [abs_of_nonpos hp,mul_neg,← sub_eq_add_neg,← sub_mul]; exact le_add_of_nonneg_right (by positivity)

theorem Table.derive (h : Table μ w p D) : Table μ (fun x => w x*p x) p D := by
  refine ⟨h.weight.mul h.index,h.index,h.domain,fun a ha => ?_⟩
  obtain ⟨r,hr,lo,hi⟩ := h.sides ha
  have := h.weight
  have := h.index
  apply ((h.integrable_abs lo hi).div_const r).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),le_div_iff₀ hr,exp_add]
  have e : r*|p x| ≤ exp (r*|p x|) := by linarith [add_one_le_exp (r*|p x|)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ |w x| * exp (a*p x) by positivity)]

end ElementaryRH.Moments
