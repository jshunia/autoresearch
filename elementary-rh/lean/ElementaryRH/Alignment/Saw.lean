import ElementaryRH.Shunia.Rows

noncomputable section
open MeasureTheory Real Filter Finset Chebyshev Asymptotics
open scoped Topology Classical ArithmeticFunction
namespace ElementaryRH.Comparison

variable {a b t x y ε : ℝ} {N n m p : ℕ}

def frac (h : ℝ) (i : ℕ) := h*i - ⌊h*i⌋₊
def potential (h : ℝ) (i : ℕ) := frac h i ^ 2 - frac h i
def centered (h : ℝ) (i : ℕ) := frac h i - 1/2
def step (h : ℝ) (i : ℕ) : ℝ := ⌊h*i⌋₊

variable {h : ℝ} {i j : ℕ}

theorem frac_bounds (hh : 0 ≤ h) (i : ℕ) : 0 ≤ frac h i ∧ frac h i < 1 := by
  rw [frac]
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),by linarith [Nat.lt_floor_add_one (h*i)]⟩

theorem potential_bounds (hh : 0 ≤ h) (i : ℕ) :
    -1 ≤ potential h i ∧ potential h i ≤ 0 := by
  obtain ⟨l,u⟩ := frac_bounds hh i
  rw [potential]
  constructor <;> nlinarith [sq_nonneg (frac h i)]

theorem next_step (hl : 0 ≤ h) (hu : h ≤ 1) (i : ℕ) :
    step h (i+1) = step h i ∨ step h (i+1) = step h i+1 := by
  have a : ⌊h*i⌋₊ ≤ ⌊h*↑(i+1:ℕ)⌋₊ := Nat.floor_mono (by push_cast; nlinarith)
  have b : ⌊h*↑(i+1:ℕ)⌋₊ < ⌊h*i⌋₊+2 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    linarith [Nat.lt_floor_add_one (h*i)]
  have d : ⌊h*↑(i+1:ℕ)⌋₊ = ⌊h*i⌋₊ ∨ ⌊h*↑(i+1:ℕ)⌋₊ = ⌊h*i⌋₊+1 := by omega
  unfold step
  exact_mod_cast d

theorem saw_step (hl : 0 ≤ h) (hu : h ≤ 1) (i : ℕ) :
    let e := 2*h*centered h i - (potential h (i+1)-potential h i) + h^2
    0 ≤ e ∧ e ≤ 2*h*(step h (i+1)-step h i) := by
  have l := (frac_bounds hl (i+1)).1
  have u := (frac_bounds hl i).2
  have f : frac h (i+1) = frac h i + h - (step h (i+1) - step h i) := by
    unfold frac step
    push_cast
    ring
  dsimp only [potential,centered]
  rcases next_step hl hu i with e|e
  · rw [f,e]
    constructor <;> apply le_of_eq <;> ring
  · rw [f,e] at l ⊢
    constructor <;> linarith

theorem saw_sum (hl : 0 < h) (hu : h ≤ 1) (hij : i ≤ j) :
    |∑ k ∈ Ico i j, centered h k| ≤ 1/h + h*j := by
  let e k := 2*h*centered h k - (potential h (k+1)-potential h k) + h^2
  have b : ∑ k ∈ Ico i j, e k ≤ ∑ k ∈ Ico i j, 2*h*(step h (k+1)-step h k) :=
    sum_le_sum fun k _ => (saw_step hl.le hu k).2
  have a : 0 ≤ ∑ k ∈ Ico i j, e k := sum_nonneg fun k _ => (saw_step hl.le hu k).1
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum] at a b
  have bp := sum_Ico_sub (potential h) hij
  have bs := sum_Ico_sub (step h) hij
  rw [sum_sub_distrib] at bp bs
  rw [bp,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hij] at a b
  rw [bs] at b
  have q : step h j ≤ h*j := Nat.floor_le (by positivity)
  have r : 0 ≤ step h i := Nat.cast_nonneg _
  have v : h*(1/h+h*j) = 1+h^2*j := by field_simp
  have s := potential_bounds hl.le i
  have t := potential_bounds hl.le j
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hl
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sq_nonneg h),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg h)]
  · apply le_of_mul_le_mul_left _ hl
    have d : 0 ≤ (j-i:ℝ)*h^2 := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) (sq_nonneg h)
    linarith [mul_le_mul_of_nonneg_left q hl.le,mul_nonneg hl.le r]

end ElementaryRH.Comparison
