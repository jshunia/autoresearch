import ElementaryRH.Densities.Sliding

noncomputable section
open Real MeasureTheory Set Filter

namespace ElementaryRH

variable {R A : ℝ} {w : ℝ → ℝ}

theorem mem_slide {n : ℕ} (hn : 0 < n) (y u : ℝ) :
    n ∈ Finset.Ioc ⌊exp (y+u)⌋₊ ⌊2*exp (y+u)⌋₊ ↔
      u ∈ Ico (log n-y-c) (log n-y) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Finset.mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (by positivity),
    ← lt_log_iff_exp_lt hp, ← exp_c, ← exp_add, ← log_le_iff_le_exp hp, mem_Ico]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem slide_expand (g : Density R A w) (y u : ℝ) :
    w u * F (y+u) = (∑ n ∈ Finset.Ioc 0 ⌊exp (y+R+c)⌋₊, weight n *
      (Ico (log n-y-c) (log n-y)).indicator w u) - w u * c := by
  by_cases hu : R < |u|
  · have h := g.off u hu
    simp [h,indicator]
  have he : 2*exp (y+u) ≤ exp (y+R+c) := by
    rw [← exp_c,← exp_add,exp_le_exp]
    linarith [(abs_le.mp (le_of_not_gt hu)).2]
  have sub : Finset.Ioc ⌊exp (y+u)⌋₊ ⌊2*exp (y+u)⌋₊ ⊆ Finset.Ioc 0 ⌊exp (y+R+c)⌋₊ := by
    intro n hn
    obtain ⟨l,r⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨Nat.zero_lt_of_lt l,r.trans (Nat.floor_mono he)⟩
  rw [F,mul_sub,Finset.mul_sum]
  congr 1
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [indicator_of_mem ((mem_slide (Finset.mem_Ioc.mp (sub hn)).1 y u).mp hn),mul_comm]
  · intro n hn no
    rw [indicator_of_notMem (mt (mem_slide (Finset.mem_Ioc.mp hn).1 y u).mpr no),mul_zero]

theorem integral_slide (g : Density R A w) (y : ℝ) :
    (∫ u, w u * F (y+u)) = sample (slide w) y - c := by
  have hi (n : ℕ) : Integrable (fun u =>
      weight n * (Ico (log n-y-c) (log n-y)).indicator w u) :=
    (g.int.indicator measurableSet_Ico).const_mul _
  have cut (n : ℕ) (h : ⌊exp (y+R+c)⌋₊ < n) : slide w (log n-y) = 0 := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
    have hl := (lt_log_iff_exp_lt hn).mpr ((Nat.floor_lt (exp_pos _).le).mp h)
    exact slide_vanishes g _ ((by linarith : R+c < log n-y).trans_le (le_abs_self _))
  simp_rw [slide_expand g]
  rw [integral_sub (integrable_finsetSum _ fun n _ => hi n) (g.int.mul_const c),
    integral_finsetSum _ (fun n _ => hi n), integral_mul_const, g.mass, one_mul, sample_eq cut]
  simp_rw [integral_const_mul,integral_indicator measurableSet_Ico,slide]

theorem mixture_lemma (pnt : PrimeNumberTheorem) (D₀ : ℝ) (hd : 0 < D₀) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K A : ℝ, 0 < K → 0 < A →
      ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ → ℝ, Density (2*K) A w →
      volume {h ∈ Icc (-D₀) D₀ |
        C₀ * ((1+Y)^809 * exp (-Y/2)) < ∫ u, w u * F (Y+h+u)} ≤
        ENNReal.ofReal (2*exceptionCap) := by
  obtain ⟨C,hc,grid⟩ := grid_mixture pnt D₀ hd.le
  refine ⟨2*C,by positivity,fun K A _ _ => ?_⟩
  have hl : ∀ᶠ Y : ℝ in atTop, 2*A*decay Y < 1 :=
    (decay_tendsto.const_mul (2*A)).eventually_lt_const (by simp)
  filter_upwards [eventually_ge_atTop 0,grid (2*K+c),hl] with Y hy h elt
  intro w g
  refine le_trans (measure_mono ?_) (h _ _ (slide_grid g))
  intro x hx
  obtain ⟨hi,hu⟩ := hx
  rw [integral_slide g] at hu
  change (2*C)*baseRate Y < sample (slide w) (Y+x) - c at hu
  refine ⟨hi,lt_of_le_of_lt ?_ hu⟩
  calc
    _ ≤ C*baseRate Y*2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hc (baseRate_pos hy)).le
    _ = _ := by ring

end ElementaryRH
