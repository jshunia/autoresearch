import ElementaryRH.Positivity.Positive

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Set
variable {f : ℝ → ℝ} {B K a D C R M q y ξ : ℝ} {w : ℂ}

def PositiveTests (K y C : ℝ) : Prop := ∀ a, 0 ≤ a → a ≤ 1 → ∀ ξ, ∃ h, |h| ≤ radius ∧
  ‖Z F K a (y+h) ξ‖ ≤ C*baseRate y + 4*‖Z F K a (y+h) 0‖

theorem positive_tests (pnt : PrimeNumberTheorem) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, PositiveTests K y C := by
  obtain ⟨C,hc,mix⟩ := mixture_lemma pnt _ radius_pos
  refine ⟨8 * C * exp K, by positivity, ?_⟩
  filter_upwards [mix _ _ hk (glowHeight_pos hk),eventually_ge_atTop 0] with y h hy
  intro a hl hu ξ
  let bad (w : ℂ) := {t ∈ Icc (-radius) radius |
    C * baseRate y < ∫ u, glowDensity K a ξ w u * F (y+t+u)}
  obtain ⟨t,ht,good⟩ := same_shift bad (fun w hw => h _ (glow_density hk hl hu hw ξ))
  have key (i : Fin 4) : (axes i * Z F K a (y+t) ξ).re ≤
      2*(C*baseRate y * (2*exp K) + ‖Z F K a (y+t) 0‖) := by
    have h₁ : (∫ u, glowDensity K a ξ (axes i) u * F (y+t+u)) ≤ C * baseRate y :=
      le_of_not_gt fun a' => good i ⟨abs_le.mp ht,a'⟩
    rw [signal_F.glow_average hk hl hu (axes_norm i)] at h₁
    have l := (div_le_iff₀ (glow_mass_pos hk hl hu (axes_norm i) ξ)).mp h₁
    have b := l.trans (mul_le_mul_of_nonneg_left (glow_mass hk hl hu (axes_norm i) ξ).2
      (mul_pos hc (baseRate_pos hy)).le)
    rw [mul_left_comm (C * baseRate y)] at b
    have d := (mul_le_mul_iff_right₀ hk).mp b
    linarith [(neg_le_abs _).trans (Complex.abs_re_le_norm (Z F K a (y+t) 0))]
  exact ⟨t,ht,(axes_bound key).trans_eq (by ring)⟩

theorem Fits.recover (hk : Fits K radius) (hs : Scaled F K R 0 M) (hm : 0 ≤ M)
    (hy : K ≤ y) (hc : 0 ≤ C) (h : PositiveTests K y C) (ξ : ℝ) :
    ‖Z F K (slope K R 0 y) y ξ‖ ≤
      (2*exp radius*C+4*constantCost K+M/2)*gauge K R 0 y := by
  let a := slope K R 0 y
  obtain ⟨hl,hu⟩ := slope_bounds K R 0 y
  obtain ⟨t,ht,b⟩ := h _ hl hu ξ
  have h₁ := (abs_le.mp (hk.translate hs signal_F hm ht y ξ)).1
  have h₂ := (abs_le.mp (hk.translate hs signal_F hm ht y 0)).2
  have h₃ := hk.zero hs hm hy
  have h₀ := hk.pos.le.trans hy
  have p : baseRate y ≤ 2*gauge K R 0 y := by
    simpa only [zero_mul,add_zero,mul_one,baseRate,decay] using gauge_lower hk.one R 0 h₀
  have r := mul_le_mul (shift_exp hl hu ht) (mul_le_mul_of_nonneg_left p hc)
    (mul_nonneg hc (baseRate_pos h₀).le) (exp_pos _).le
  have s := mul_le_mul_of_nonneg_left b (exp_pos (slope K R 0 y*t)).le
  linarith only [h₁,h₂,h₃,r,s,mul_nonneg hm (gauge_pos hk.pos R 0 y).le]

theorem F_scaled (pnt : PrimeNumberTheorem) (hk : Fits K radius) :
    ∃ M : ℝ, 0 < M ∧ ∀ R, Scaled F K R 0 M := by
  obtain ⟨C,hc,h⟩ := positive_tests pnt hk.pos
  obtain ⟨Y,hy⟩ := eventually_atTop.1 ((eventually_ge_atTop K).and h)
  have t := (hy Y le_rfl).1
  have p := constantCost_pos K
  refine ⟨2*(exp K * 12 * (2*exp Y) + (2*exp radius*C+4*constantCost K)), by positivity, ?_⟩
  apply signal_F.absorb hk.one le_rfl (by norm_num) (by norm_num) (hk.pos.le.trans t) (by positivity)
  exact fun _ _ hm hs y hY => hk.recover hs hm (hy y hY).1 hc.le (hy y hY).2

end ElementaryRH
