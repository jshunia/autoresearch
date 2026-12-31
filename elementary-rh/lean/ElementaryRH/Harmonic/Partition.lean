import ElementaryRH.Harmonic.Hat

noncomputable section
open MeasureTheory Real Finset FourierTransform
open scoped Classical

namespace ElementaryRH

def offsets : Finset ℝ := {-2, -1, 0, 1, 2}

theorem offsets_card : offsets.card = 5 := by norm_num [offsets]

theorem mem_offsets {i : ℝ} (hi : i ∈ offsets) : |i| ≤ 2 := by
  simp only [offsets,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem hat_partition {x : ℝ} (hx : |x| ≤ 2) : (∑ i ∈ offsets, hat (x-i)) = 1 := by
  have lo (v : ℝ) (h : x-v ≤ -1) : hat (x-v) = 0 :=
    hat_off ((by linarith : 1 ≤ -(x-v)).trans (neg_le_abs _))
  have hi (v : ℝ) (h : 1 ≤ x-v) : hat (x-v) = 0 := hat_off (h.trans (le_abs_self _))
  have adj (v : ℝ) (h : x-v ∈ Set.Icc 0 1) : hat (x-v) + hat (x-(v+1)) = 1 := by
    rw [← sub_sub,hat_pair_sum h]
  rw [show (∑ i ∈ offsets, hat (x-i)) = hat (x-(-2)) +
    (hat (x-(-1)) + (hat (x-0) + (hat (x-1) + hat (x-2)))) by norm_num [offsets]]
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases le_or_gt x (-1) with h|h
  · rw [lo 0 (by linarith),lo 1 (by linarith),lo 2 (by linarith)]
    have e := adj (-2) ⟨by linarith,by linarith⟩
    rw [show (-2:ℝ)+1 = -1 by norm_num] at e
    linarith
  rw [hi (-2) (by linarith)]
  rcases le_or_gt x 0 with q|q
  · rw [lo 1 (by linarith), lo 2 (by linarith)]
    have e := adj (-1) ⟨by linarith,by linarith⟩
    rw [neg_add_cancel] at e
    linarith
  rw [hi (-1) (by linarith)]
  rcases le_or_gt x 1 with r|r
  · rw [lo 2 (by linarith)]
    have e := adj 0 ⟨by linarith,by linarith⟩
    rw [zero_add] at e
    linarith
  rw [hi 0 (by linarith)]
  have e := adj 1 ⟨by linarith,by linarith⟩
  rw [one_add_one_eq_two] at e
  linarith

theorem multiplier_sum {ι : Type} (s : Finset ι) (g : ι → ℝ → ℂ) (C : ι → ℝ)
    (h : ∀ i ∈ s, Multiplier (g i) (C i)) :
    Multiplier (fun x => ∑ i ∈ s, g i x) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : 𝓕 (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by funext t; simp [ft_eq]
    simp only [sum_empty]
    refine ⟨continuous_const,integrable_zero _ _ _,?_,?_⟩ <;> simp [e]
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

def guardExp (d x : ℝ) : ℂ := ∑ i ∈ offsets, ↑(exp (d*i)) * tiltedHat d (x-i)

theorem guardExp_eq (d : ℝ) {x : ℝ} (hx : |x| ≤ 2) : guardExp d x = ↑(exp (d*x)) := by
  have aux (i : ℝ) : (exp (d*i):ℂ)*tiltedHat d (x-i) =
      (hat (x-i):ℂ) * ↑(exp (d*x)) := by
    unfold tiltedHat
    rw [mul_left_comm,← Complex.ofReal_mul,← exp_add,show d*i+d*(x-i)=d*x by ring]
  unfold guardExp
  simp_rw [aux,← sum_mul,← Complex.ofReal_sum,hat_partition hx,Complex.ofReal_one,one_mul]

theorem guardExp_mult (d : ℝ) : Multiplier (guardExp d) (20*exp (3*|d|)) := by
  have step (i : ℝ) (hi : i ∈ offsets) :
      Multiplier (fun x => (exp (d*i):ℂ)*tiltedHat d (x-i)) (4*exp (3*|d|)) := by
    refine (((tiltedHat_mult d).shift i).mul_const (exp (d*i))).mono ?_
    have h : d*i ≤ |d| * 2 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mem_offsets hi) (abs_nonneg _))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  refine (multiplier_sum offsets _ _ step).mono ?_
  rw [sum_const,offsets_card,nsmul_eq_mul]
  norm_num
  linarith

end ElementaryRH
