import Mathlib

/-!
Convergence of the first surviving prefix in a hierarchy of finite score tables.
At each level the code is the index of the cell, ordered by concatenating
refinement bits. The code space may contain several codes for the same object.
-/

open Filter Topology Set

namespace ProofGraph.PrefixSelection

structure Tables (X : Type*) [TopologicalSpace X] where
  code : ℕ → X → ℕ
  locally_constant : ∀ i, Continuous (code i)
  refine : ∀ i n, i ≤ n → ∀ x y, code n x ≤ code n y → code i x ≤ code i y
  separate : ∀ x y, (∀ i, code i x = code i y) → x = y
  cost : X → ℝ
  cost_continuous : Continuous cost
  score : ℕ → ℕ → ℝ
  err : ℕ → ℝ
  vanish : Tendsto err atTop (𝓝 0)
  enclose : ∀ n x, |score n (code n x) - cost x| ≤ err n

variable {X : Type*} [TopologicalSpace X] (t : Tables X)

/-- All tests are on the score tables alone. At each depth only the finite
image of the corresponding code map matters when X is compact. -/
def Passes (n : ℕ) (x : X) : Prop :=
  ∀ i ≤ n, ∀ y : X, t.score i (t.code i x) ≤ t.score i (t.code i y) + 2 * t.err i

def Wins (n : ℕ) (x : X) : Prop :=
  Passes t n x ∧ ∀ y, Passes t n y → t.code n x ≤ t.code n y

theorem optimal_passes {x : X} (hx : ∀ y, t.cost x ≤ t.cost y) (n : ℕ) :
    Passes t n x := by
  intro i _ y
  linarith [(abs_le.mp (t.enclose i x)).2, (abs_le.mp (t.enclose i y)).1, hx y]

theorem survivor_bound {n : ℕ} {x : X} (hx : Passes t n x) (y : X) :
    t.cost x ≤ t.cost y + 4 * t.err n := by
  linarith [(abs_le.mp (t.enclose n x)).1, (abs_le.mp (t.enclose n y)).2, hx n le_rfl y]

theorem optimal_iff_passes (x : X) :
    (∀ y, t.cost x ≤ t.cost y) ↔ ∀ n, Passes t n x := by
  refine ⟨fun h n => optimal_passes t h n, ?_⟩
  intro h y
  have ht : Tendsto (fun n => t.cost y + 4 * t.err n) atTop (𝓝 (t.cost y)) := by
    simpa using (t.vanish.const_mul 4).const_add (t.cost y)
  exact ge_of_tendsto' ht (fun n => survivor_bound t (h n) y)

theorem score_minimum_bound {n : ℕ} {x y : X}
    (hx : ∀ z, t.cost x ≤ t.cost z)
    (hy : ∀ z, t.score n (t.code n y) ≤ t.score n (t.code n z)) :
    |t.score n (t.code n y) - t.cost x| ≤ t.err n := by
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (t.enclose n y)).1, hx y]
  · linarith [(abs_le.mp (t.enclose n x)).2, hy x]

theorem cluster_matches {u : ℕ → X} {x : X} (hx : MapClusterPt x atTop u)
    (i : ℕ) : ∃ n ≥ i, t.code i (u n) = t.code i x := by
  have h : ∀ᶠ y in 𝓝 x, t.code i y = t.code i x := by
    have hlim := (t.locally_constant i).tendsto x
    exact hlim.eventually (show ∀ᶠ j in 𝓝 (t.code i x), j = t.code i x by simp [nhds_discrete])
  exact frequently_atTop.mp (hx.frequently h) i

theorem cluster_optimal {u : ℕ → X} (hu : ∀ n, Wins t n (u n))
    {x : X} (hx : MapClusterPt x atTop u) : ∀ y, t.cost x ≤ t.cost y := by
  apply (optimal_iff_passes t x).mpr
  intro n i _ y
  obtain ⟨m, hm, he⟩ := cluster_matches t hx i
  rw [← he]
  exact (hu m).1 i hm y

theorem cluster_first {u : ℕ → X} (hu : ∀ n, Wins t n (u n))
    {x : X} (hx : MapClusterPt x atTop u)
    {y : X} (hy : ∀ z, t.cost y ≤ t.cost z) (i : ℕ) :
    t.code i x ≤ t.code i y := by
  obtain ⟨m, hm, he⟩ := cluster_matches t hx i
  rw [← he]
  exact t.refine i m hm _ _ ((hu m).2 y (optimal_passes t hy m))

variable [CompactSpace X]

theorem winner_exists [Nonempty X] (n : ℕ) : ∃ x, Wins t n x := by
  classical
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty t.cost_continuous.continuousOn
  have h : ∃ j, ∃ x, Passes t n x ∧ t.code n x = j :=
    ⟨_, a, optimal_passes t (fun y => ha (mem_univ y)) n, rfl⟩
  obtain ⟨x, hx, hj⟩ := Nat.find_spec h
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hj]
  exact Nat.find_min' h ⟨y, hy, rfl⟩

/-- The whole sequence converges. Neither uniqueness of the minimizer
nor convergence of arbitrary approximate minimizers is required. -/
theorem first_survivor_converges {u : ℕ → X} (hu : ∀ n, Wins t n (u n)) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ (∀ y, t.cost x ≤ t.cost y) ∧
      ∀ y, (∀ z, t.cost y ≤ t.cost z) → ∀ i, t.code i x ≤ t.code i y := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_mapClusterPt
    (u := u) (f := atTop) (by simp)
  refine ⟨x, ?_, cluster_optimal t hu hx, fun _ hy i => cluster_first t hu hx hy i⟩
  apply tendsto_nhds_of_unique_mapClusterPt
  intro y hy
  apply t.separate
  intro i
  exact le_antisymm (cluster_first t hu hy (cluster_optimal t hu hx) i)
    (cluster_first t hu hx (cluster_optimal t hu hy) i)

end ProofGraph.PrefixSelection
