import ElementaryRH.Elementary.Mass

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

variable {x y t h d A T : ℝ} {k n : ℕ}

theorem mass_blocks (ha : 3*d ≤ A) (hd : 0 < d) (hy : 0 ≤ y)
    (hb : 676 ≤ reserve (width d)*y) {L : ℝ} (hl : 0 < L)
    (small : ∀ x, 0 ≤ x → ∃ u, x ≤ u ∧ u + width d ≤ x+L ∧
      ∀ t ∈ Set.Icc u (u+width d), |resid t| ≤ 2*d)
    (n : ℕ) (hn : n*L ≤ y/2) :
    n*(d*(reserve (width d)*y)) ≤ deficitSum A y y - deficitSum A y (y-n*L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,hu,hu',h⟩ := small (n*L) (by positivity)
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have e := deficit_block ha hd (width_pos hd) hy hb (hu'.trans hn) h
    have l := deficitSum_mono A y (show y-u ≤ y-n*L by linarith)
    have b := deficitSum_mono A y (show y-(n*L+L) ≤ y-(u+width d) by linarith)
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    linarith only [e,l,b,ih (by linarith : (n:ℝ)*L ≤ y/2)]

theorem mass_density (hd : 0 < d) (hu : d ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y : ℝ in atTop, ∀ A : ℝ, 3*d ≤ A →
      δ * y^2 ≤ avg mass (gap A) y := by
  obtain ⟨L,hl,small⟩ := small_interval hd hu
  have hr := reserve_pos (width_pos hd)
  refine ⟨d*reserve (width d)/(4*L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*L),eventually_ge_atTop (676/reserve (width d))] with
    y hv hw
  intro A ha
  have hy : 0 ≤ y := by linarith
  let n := ⌊y/(2*L)⌋₊
  have hn : (n:ℝ)*L ≤ y/2 := by
    have p := (le_div_iff₀ (show 0 < 2*L by positivity)).mp
      (Nat.floor_le (show 0 ≤ y/(2*L) by positivity))
    unfold n
    linarith
  have lo : y/(4*L) ≤ (n:ℝ) := by
    have p := (div_lt_iff₀ (show 0 < 2*L by positivity)).mp (Nat.lt_floor_add_one (y/(2*L)))
    apply (div_le_iff₀ (by positivity : 0 < 4*L)).mpr
    unfold n
    linarith
  have hb : 676 ≤ reserve (width d)*y := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hw
  calc
    _ = y/(4*L)*(d*(reserve (width d)*y)) := by ring
    _ ≤ n*(d*(reserve (width d)*y)) := mul_le_mul_of_nonneg_right lo (by positivity)
    _ ≤ _ := (mass_blocks ha hd hy hb hl small n hn).trans (sub_le_self _ (deficitSum_nn ..))

theorem improve (hd : 0 < d) (hu : d ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A, 4*d ≤ A → (∀ᶠ y : ℝ in atTop, |resid y| ≤ A) →
      ∀ᶠ y : ℝ in atTop, |resid y| ≤ A-δ := by
  obtain ⟨δ,hδ,m⟩ := mass_density hd hu
  refine ⟨δ/2,by positivity,fun A ha he => ?_⟩
  obtain ⟨T,he⟩ := eventually_atTop.mp he
  have a : 0 ≤ A := by linarith
  have p := cost_nn a T
  filter_upwards [m,eventually_ge_atTop 6,eventually_ge_atTop (6*cost A T/δ)] with y hm hy hy'
  have u := (hm A (by linarith)).trans (mass_gap a he (by linarith))
  have k := (div_le_iff₀ hδ).mp hy'
  have h : cost A T*(2*y+6) ≤ δ*y^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy p,mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ y)]
  have g : δ/2 ≤ gap A y := by
    apply (mul_le_mul_iff_left₀ (by nlinarith : 0 < y^2)).mp
    linarith only [h,u]
  rcases le_max_iff.mp g with b|b
  · linarith
  · linarith

end ElementaryRH.Selberg
