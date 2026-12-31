import ElementaryRH.RealMoments.Calculus

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {w p : α → ℝ}
  {D : Set ℝ} {s : ℂ} {a r : ℝ}

def coeffTerm (w p : α → ℝ) (a : ℝ) (n : ℕ) (x : α) :=
  term w p a x * (p x:ℂ)^n / n.factorial

def coeff (μ : Measure α) (w p : α → ℝ) (a : ℝ) (n : ℕ) := ∫ x, coeffTerm w p a n x ∂μ

omit [MeasurableSpace α] in
theorem series_at (w p : α → ℝ) (a : ℝ) (z : ℂ) (x : α) :
    HasSum (fun n => coeffTerm w p a n x * z^n) (term w p (a+z) x) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((p x:ℂ)*z)).mul_left (term w p a x)
  rw [← Complex.exp_eq_exp_ℂ,term,mul_assoc,← Complex.exp_add,
    mul_comm (p x:ℂ) z,← add_mul] at h
  exact h.congr_fun fun n => by rw [coeffTerm,term,mul_pow]; ring

omit [MeasurableSpace α] in
theorem majorant_at (w p : α → ℝ) (a : ℝ) (z : ℂ) (x : α) :
    HasSum (fun n => ‖coeffTerm w p a n x * z^n‖)
      (|w x| * exp (a*p x + ‖z‖ * |p x|)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * |p x|)).mul_left (|w x| * exp (a*p x))
  rw [← Real.exp_eq_exp_ℝ,mul_assoc,← exp_add] at h
  refine h.congr_fun fun n => ?_
  simp only [coeffTerm,norm_mul,norm_div,norm_term,Complex.ofReal_re,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,mul_pow]
  ring

theorem Table.coeff_meas (h : Table μ w p D) (a : ℝ) (n : ℕ) :
    Measurable (coeffTerm w p a n) := by
  have := h.meas a
  have := h.index
  unfold coeffTerm
  fun_prop

theorem Table.coeff_sum (h : Table μ w p D) (a : ℝ) (z : ℂ)
    (lo : a-‖z‖ ∈ D) (hi : a+‖z‖ ∈ D) :
    HasSum (fun n => coeff μ w p a n * z^n) (moment μ w p (a+z)) := by
  let f (n : ℕ) (x : α) := coeffTerm w p a n x * z^n
  have hF : ∀ n, AEStronglyMeasurable (f n) μ :=
    fun n => ((h.coeff_meas a n).mul measurable_const).aestronglyMeasurable
  have I : Integrable (fun x => ∑' n, ‖f n x‖) μ := by
    simp_rw [f,(majorant_at w p a z _).tsum_eq]
    exact h.integrable_abs lo hi
  have s := hasSum_integral_of_dominated_convergence (F:=f) (fun n x => ‖f n x‖) hF
    (fun n => Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun x => (majorant_at w p a z x).summable)
    I (Eventually.of_forall (series_at w p a z))
  exact s.congr_fun fun n => (integral_mul_const _ _).symm

theorem Table.expand (h : Table μ w p D) (hr : Set.Ioo (a-r) (a+r) ⊆ D) :
    Expanded (moment μ w p) a r := by
  refine ⟨coeff μ w p a,fun z hz => h.coeff_sum _ _ (hr ?_) (hr ?_)⟩ <;>
    constructor <;> linarith [norm_nonneg z]

theorem Table.entire (h : Table μ w p Set.univ) (a : ℝ) (z : ℂ) :
    HasSum (fun n => coeff μ w p a n * z^n) (moment μ w p (a+z)) :=
  h.coeff_sum _ _ (Set.mem_univ _) (Set.mem_univ _)

end ElementaryRH.Moments
