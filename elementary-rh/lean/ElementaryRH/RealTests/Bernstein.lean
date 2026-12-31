import ElementaryRH.RealTests.Polynomial

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

open Polynomial

variable {F : ℕ → ℝ → ℝ} {k : ℝ → ℝ} {A : ℝ}

theorem polynomials (hk : Continuous k) (hb : ∀ u, 0 ≤ k u ∧ k u ≤ A) :
    ∃ q : ℕ → ℝ[X], (∀ n, ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ (q n).eval u ∧ (q n).eval u ≤ A+2)
      ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => (q n).eval u) atTop (𝓝 (k u)) := by
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have p (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have m (n : ℕ) : ε n ≤ 1 := by unfold ε; rw [div_le_iff₀ (by positivity)]; simp
  choose P h using fun n => exists_polynomial_near_of_continuousOn 0 1 k hk.continuousOn _ (p n)
  refine ⟨fun n => P n + C (ε n),?_,?_⟩
  · intro n u hu
    rw [eval_add,eval_C]
    obtain ⟨l,r⟩ := abs_lt.mp (h n u hu)
    constructor <;> linarith [hb u,m n]
  · intro u hu
    have l : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have r : Tendsto (fun n => (P n).eval u) atTop (𝓝 (k u)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [l.eventually (gt_mem_nhds hδ)] with n hn
      rw [Real.dist_eq]
      exact (h n u hu).trans hn
    simpa only [eval_add,eval_C,add_zero] using r.add l

theorem Converges.positive_test (h : Converges F f) (hf : Continuous f)
    (hn : ∀ᶠ l in atTop, ∀ x : ℝ, 0 ≤ x → 0 ≤ F l x)
    (hk : Continuous k) (hb : ∀ u, 0 ≤ k u ∧ k u ≤ A) :
    0 ≤ Test f k := by
  obtain ⟨q,hq,hlim⟩ := polynomials hk hb
  have hi := (h.target 1 zero_lt_one).int
  have u : Tendsto (fun n => Test f (q n).eval) atTop (𝓝 (Test f k)) := by
    unfold Test lap
    refine tendsto_integral_of_dominated_convergence
      (fun x => (A+2)*|f x*exp (-1*x)|) ?_ (hi.abs.const_mul _) ?_ ?_
    · intro n
      apply Continuous.aestronglyMeasurable
      unfold unit
      have := (q n).continuous
      fun_prop
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      obtain ⟨l,g⟩ := hq n _ (unit_mem hx)
      rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_nonneg l]
      exact mul_le_mul_of_nonneg_right g (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      exact ((hlim _ (unit_mem hx)).mul_const _).mul_const _
  exact ge_of_tendsto u (Eventually.of_forall fun n =>
    h.polynomial_nonneg hn _ fun t ht => (hq n t ht).1)

theorem unit_inv (x : ℝ) : -log (unit x)/2 = x := by
  rw [unit,log_exp]
  ring

theorem negative_bump (hf : Continuous f) (hy : f y < 0) :
    ∃ (k : ℝ → ℝ) (A : ℝ), Continuous k ∧ (∀ u, 0 ≤ k u ∧ k u ≤ A) ∧
    0 < k (unit y) ∧ ∀ x, 0 < k (unit x) → f x < 0 := by
  have p : unit y ≠ 0 := (exp_pos _).ne'
  have e : ContinuousAt (fun u => f (-log u/2)) (unit y) :=
    hf.continuousAt.comp ((continuousAt_log p).neg.div_const _)
  have v : ∀ᶠ u in 𝓝 (unit y), f (-log u/2) < 0 :=
    e.eventually (gt_mem_nhds (by simpa only [unit_inv] using hy : f (-log (unit y)/2) < 0))
  obtain ⟨δ,hδ,d⟩ := Metric.eventually_nhds_iff.mp v
  refine ⟨fun u => max 0 (δ-dist u (unit y)),δ,by fun_prop,
    fun u => ⟨le_max_left ..,max_le hδ.le (sub_le_self _ dist_nonneg)⟩,?_,?_⟩
  · simp [hδ]
  · intro x hx
    have l : dist (unit x) (unit y) < δ :=
      sub_pos.mp ((lt_max_iff.mp hx).resolve_left (lt_irrefl _))
    simpa only [unit_inv] using d l

theorem Converges.nonneg (h : Converges F f) (hf : Continuous f)
    (hn : ∀ᶠ l in atTop, ∀ x : ℝ, 0 ≤ x → 0 ≤ F l x) (hy : 0 < y) : 0 ≤ f y := by
  by_contra! e
  obtain ⟨k,A,hk,hb,hp,hs⟩ := negative_bump hf e
  have v := h.positive_test hf hn hk hb
  let w (x : ℝ) := -(k (unit x) * f x * exp (-1*x))
  have wc : Continuous w := by unfold w unit; fun_prop
  have wn : 0 ≤ w := by
    intro x
    change 0 ≤ -(k (unit x) * f x * exp (-1*x))
    rcases (hb (unit x)).1.eq_or_lt with d|d
    · simp [← d]
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos d.le (hs x d).le) (exp_pos _).le)
  have wp : w y ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp.ne' e.ne) (exp_pos _).ne')
  have wi : IntegrableOn w (Set.Ici 0) := by
    apply ((h.target 1 zero_lt_one).int.abs.const_mul A).mono' wc.aestronglyMeasurable
    filter_upwards with x
    unfold w
    rw [norm_neg,Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_nonneg (hb _).1]
    exact mul_le_mul_of_nonneg_right (hb _).2 (abs_nonneg _)
  have q : 0 < ∫ x in Set.Ici 0, w x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall wn) wi).mpr
    apply Measure.measure_pos_of_mem_nhds volume (x:=y)
    exact inter_mem (wc.continuousAt.eventually_ne wp) (le_mem_nhds hy)
  unfold w at q
  rw [integral_neg] at q
  exact (neg_nonpos.mpr v).not_gt q

theorem Converges.bounds (h : Converges F f) (hf : Continuous f) (hg : Valid g)
    (hc : Continuous g) (hb : ∀ᶠ l in atTop, ∀ x : ℝ, 0 ≤ x → |F l x| ≤ g x)
    (hy : 0 < y) : |f y| ≤ g y := by
  have r := ((fixed hg).sub h).nonneg (hc.sub hf)
    (hb.mono fun _ hi x hx => sub_nonneg.mpr (abs_le.mp (hi x hx)).2) hy
  have s := (h.sub (fixed (hg.scale (-1)))).nonneg
    (hf.sub (continuous_const.mul hc))
    (hb.mono fun _ hi x hx => sub_nonneg.mpr (by simpa using (abs_le.mp (hi x hx)).1)) hy
  exact abs_le.mpr ⟨by linarith,sub_nonneg.mp r⟩

end ElementaryRH.Laplace
