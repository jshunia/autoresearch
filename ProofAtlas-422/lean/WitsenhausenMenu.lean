import Mathlib

/-! A countable family of first controlled states. A menu lists a finite
set of rational levels and rational fees. The first controller chooses the
least level minimizing effort plus fee. The empty menu returns zero. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ProofGraph.Witsenhausen

abbrev Menu := Finset (ℚ × ℚ)

def price (k x : ℝ) (p : ℚ × ℚ) : ℝ := k * ((p.1 : ℝ) - x)^2 + p.2

def state (k : ℝ) (L : Menu) (x : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ p ∈ L, (p.1 : ℝ) = t ∧ ∀ q ∈ L, price k x p ≤ price k x q}

def menu (n : ℕ) : Menu := (Encodable.decode n : Option Menu).getD ∅

def policy (k : ℝ) (n : ℕ) : ℝ → ℝ := state k (menu n)

theorem menu_encode (L : Menu) : menu (Encodable.encode L) = L := by
  simp [menu]

theorem state_empty (k : ℝ) : state k ∅ = fun _ => 0 := by
  funext x
  simp [state]

theorem state_spec (k : ℝ) {L : Menu} (hne : L.Nonempty) (x : ℝ) :
    ∃ p ∈ L, (p.1 : ℝ) = state k L x ∧ ∀ q ∈ L, price k x p ≤ price k x q := by
  let s := {t : ℝ | ∃ p ∈ L, (p.1 : ℝ) = t ∧ ∀ q ∈ L, price k x p ≤ price k x q}
  have hs : s.Nonempty := by
    obtain ⟨p,hp,hm⟩ := L.exists_min_image (price k x) hne
    exact ⟨_, p, hp, rfl, hm⟩
  have hf : s.Finite := by
    refine (L.finite_toSet.image fun p => (p.1 : ℝ)).subset ?_
    rintro t ⟨p,hp,ht,-⟩
    exact ⟨p,hp,ht⟩
  exact hs.csInf_mem hf

theorem state_mono {k : ℝ} (hk : 0 < k) (L : Menu) : Monotone (state k L) := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · rw [state_empty]; exact monotone_const
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨p,hp,he,hm⟩ := state_spec k hne x
  obtain ⟨q,hq,hf,hn⟩ := state_spec k hne y
  rw [← he, ← hf]
  by_contra! h
  have ha := hm q hq
  have hb := hn p hp
  unfold price at ha hb
  linarith only [ha, hb, mul_pos (mul_pos hk (sub_pos.mpr hlt)) (sub_pos.mpr h)]

theorem policy_mono {k : ℝ} (hk : 0 < k) (n : ℕ) : Monotone (policy k n) :=
  state_mono hk (menu n)

theorem rational_menu (k : ℝ) (R : ℝ → ℝ) {L : Finset ℚ} (hne : L.Nonempty)
    {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ x : ℝ, ∀ t ∈ L,
      k * (policy k n x - x)^2 + R (policy k n x) ≤ k * ((t:ℝ) - x)^2 + R t + ε := by
  have hfee : ∀ t : ℚ, ∃ b : ℚ, R t < b ∧ (b:ℝ) < R t + ε :=
    fun t => exists_rat_btwn (lt_add_of_pos_right _ hε)
  choose b hb using hfee
  let M : Menu := L.image (fun t => (t, b t))
  have hm : M.Nonempty := hne.image _
  refine ⟨Encodable.encode M, ?_⟩
  unfold policy
  rw [menu_encode]
  intro x t ht
  obtain ⟨p,hp,he,hw⟩ := state_spec k hm x
  obtain ⟨s,-,rfl⟩ := Finset.mem_image.mp hp
  have ha := hw (t,b t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  simp only [price] at ha
  rw [← he]
  linarith only [ha,(hb s).1,(hb t).2]

end ProofGraph.Witsenhausen
