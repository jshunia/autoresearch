import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Preorder.Finite

namespace ProofGraph.DynamicalSpecial

open Function Set

/-- A commuting affine map with a finite nonempty fiber over a fixed origin
must send a nonzero periodic point to the origin if its linear part kills a
nonzero periodic point. This includes maps with a translation term. -/
theorem nonzero_periodic_preimage_of_zero {A : Type*} [AddGroup A]
    (F : A → A) (H : A →+ A) (q T : A) (hF : F 0 = 0)
    (hcomm : Function.Commute F (fun x => H x + q))
    (hfin : {x | H x + q = 0}.Finite) (hne : {x | H x + q = 0}.Nonempty)
    (hT : T ≠ 0) (hker : H T = 0) (hperiod : T ∈ periodicPts F) :
    ∃ x : A, x ≠ 0 ∧ H x + q = 0 ∧ x ∈ periodicPts F := by
  by_cases hq : q = 0
  · exact ⟨T, hT, by simp [hker, hq], hperiod⟩
  have stable : MapsTo F {x | H x + q = 0} {x | H x + q = 0} := by
    intro x hx
    change H x + q = 0 at hx
    change H (F x) + q = 0
    calc
      H (F x) + q = F (H x + q) := (hcomm x).symm
      _ = 0 := by rw [hx, hF]
  obtain ⟨y, hy⟩ := hne
  have stays (k : ℕ) : F^[k] y ∈ {x | H x + q = 0} := stable.iterate k hy
  obtain ⟨i, j, hij, hrepeat⟩ := hfin.exists_lt_map_eq_of_forall_mem stays
  have hpre : H (F^[i] y) + q = 0 := stays i
  refine ⟨F^[i] y, ?_, hpre, j - i, Nat.sub_pos_of_lt hij, ?_⟩
  · intro hz
    exact hq (by simpa [hz] using hpre)
  · change F^[j - i] (F^[i] y) = F^[i] y
    rwa [← iterate_add_apply, Nat.sub_add_cancel hij.le, eq_comm]

end ProofGraph.DynamicalSpecial
