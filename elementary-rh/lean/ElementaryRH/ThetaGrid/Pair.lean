import ElementaryRH.ThetaGrid.Projection

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Binomial

variable {r L m n k d : ℕ}

def ratio (L d : ℕ) := ((2*L).choose (L+d):ℝ) / L.centralBinom
def oddSize (m : ℕ) := 2*m+1
def cosine (m L j : ℕ) :=
  if j < m then cos (angle (oddSize m) (j+1))^(2*L) else 0
def middle (r L : ℕ) := (4:ℝ)^L / ((r:ℝ)*L.centralBinom)

theorem ratio_off (h : L < d) : ratio L d = 0 := by
  rw [ratio,Nat.choose_eq_zero_of_lt (by omega : 2*L < L+d)]
  simp

theorem picked_positive (hr : 0 < r) (L : ℕ) :
    (∑ k ∈ range L, pick r L (L+(k+1))) =
      ∑ j ∈ range L, ((2*L).choose (L+r*(j+1)):ℝ) := by
  let s := (range L).filter fun j => r*(j+1) ≤ L
  have e : (∑ j ∈ s, ((2*L).choose (L+r*(j+1)):ℝ)) =
      ∑ j ∈ range L, ((2*L).choose (L+r*(j+1)):ℝ) := by
    refine sum_subset (filter_subset ..) ?_
    intro j hj h
    have d : L < r*(j+1) := lt_of_not_ge fun u => h (mem_filter.mpr ⟨hj,u⟩)
    rw [Nat.choose_eq_zero_of_lt (by omega : 2*L < L+r*(j+1)),Nat.cast_zero]
  rw [← e]
  simp only [pick,high_iff hr]
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => r*(j+1)-1) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_,h⟩ := mem_filter.mp hj
    have p : 0 < r*(j+1) := by positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel p]; exact Nat.dvd_mul_right ..⟩
  · intro i _ j _ e
    have q := Nat.le_mul_of_pos_left (i+1) hr
    have t := Nat.le_mul_of_pos_left (j+1) hr
    have a := Nat.eq_of_mul_eq_mul_left hr (by omega : r*(i+1) = r*(j+1))
    omega
  · intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    obtain ⟨u,hu⟩ := h
    have p : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
    have j := Nat.le_mul_of_pos_left u hr
    have l := mem_range.mp hk
    refine ⟨u-1, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rw [Nat.sub_add_cancel p,← hu]; omega
    · rw [Nat.sub_add_cancel p,← hu]; omega
  · intro j _
    rw [Nat.sub_add_cancel (show 1 ≤ r*(j+1) from Nat.mul_pos hr (Nat.succ_pos _))]

theorem picked_eq (hr : 0 < r) (L : ℕ) :
    (∑ k ∈ range (2*L+1), pick r L k) =
      L.centralBinom * (1 + 2 * ∑' j : ℕ, ratio L (r*(j+1))) := by
  rw [pick_halves hr,picked_positive hr,tsum_eq_sum (s:=range L)]
  · simp only [ratio,← sum_div]
    have p : (L.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero L
    field_simp
  · intro j hj
    apply ratio_off
    exact lt_of_lt_of_le (by simp only [mem_range,not_lt] at hj; omega : L < j+1)
      (Nat.le_mul_of_pos_left _ hr)

theorem cosine_pair (m L : ℕ) :
    (∑ a ∈ range (oddSize m), cos (angle (oddSize m) a)^(2*L)) =
      1 + 2 * ∑' j : ℕ, cosine m L j := by
  let f (a : ℕ) := cos (angle (oddSize m) a)^(2*L)
  have e : (∑ k ∈ range m, f (m+k+1)) = ∑ k ∈ range m, f (k+1) := by
    rw [← sum_range_reflect (fun k => f (k+1))]
    refine sum_congr rfl fun k hk => ?_
    have h : m+k+1+(m-1-k+1) = oddSize m := by unfold oddSize; simp only [mem_range] at hk; omega
    have p : (oddSize m:ℝ) ≠ 0 := by unfold oddSize; positivity
    have s : angle (oddSize m) (m+k+1) = π - angle (oddSize m) (m-1-k+1) := by
      have d : (↑(m+k+1):ℝ) + ↑(m-1-k+1) = oddSize m := by exact_mod_cast h
      unfold angle
      rw [eq_sub_iff_add_eq,← add_div,← mul_add,d,mul_div_cancel_right₀ _ p]
    unfold f
    rw [s,cos_pi_sub,pow_mul, neg_sq, ← pow_mul]
  have t : (∑' j : ℕ, cosine m L j) = ∑ k ∈ range m, f (k+1) := by
    rw [tsum_eq_sum (s:=range m) (fun j hj => by simp [cosine,show ¬ j < m from mt mem_range.mpr hj])]
    exact sum_congr rfl fun _ hk => by simp [cosine,mem_range.mp hk,f]
  change (∑ a ∈ range (2*m+1), f a) = _
  rw [t,sum_range_succ',two_mul m,sum_range_add (fun i => f (i+1)),e]
  have z : f 0 = 1 := by simp [f,angle]
  rw [z]
  ring

theorem binomial_fourier (m L : ℕ) :
    middle (oddSize m) L * (1 + 2*∑' j : ℕ, cosine m L j) =
      1 + 2*∑' j : ℕ, ratio L (oddSize m*(j+1)) := by
  have p : 0 < oddSize m := Nat.succ_pos _
  have b := projection p L
  rw [cosine_pair,picked_eq p] at b
  unfold middle
  rw [div_mul_eq_mul_div,b,← mul_assoc]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.mul_pos p (Nat.centralBinom_pos L)).ne')

end ElementaryRH.Binomial
