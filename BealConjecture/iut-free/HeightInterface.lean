import P.M51623

/- A one-step arithmetic interface from Alpöge–Anonymous–Claude project 11.
   The section construction and its application are paper arguments in height.md.
   This file specializes the actual internal arithmetic theorem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

namespace BealHeight
open MvPolynomial w439130 w357961 w357961.w560388.w846893

noncomputable section

def bound (k : ℕ) : ℕ :=
  w873140.w761092 w873140.w257939 6 1 2 k

abbrev Variables := Fin 6
abbrev Marks := Fin 3
abbrev FieldAt (p : ℕ) [Fact p.Prime] := w080701.w702044 p
abbrev depth (_ : Variables) := 2

def small (k : ℕ) (J : ℝ) (f : MvPolynomial Variables ℤ) : Prop :=
  f.totalDegree ≤ k ∧ ∀ m, (bound k : ℝ) * v023688 (f.coeff m) ≤ J

/-- The hypotheses ask for a low-cost nonzero section at every allowed prime.
    In each mark the section must have a representation by a multiple of the
    base power or by high-weight terms in the discrepancy, or a sum of both.
    The final factor also has bounded degree. -/
def sectionExists (k : ℕ) (z : Variables → ℤ) (ρ : MvPolynomial Variables ℤ)
    (u : Marks → MvPolynomial Variables ℤ) (g : Marks → ℕ)
    (τ : Variables → ℝ) (γ : ℝ) (p : ℕ) [Fact p.Prime] : Prop :=
  let K := FieldAt p
  let low := w271546 p depth K 1 k
  let discrepancy := w783971 p K 2 k (fun _ : Unit =>
    aeval (w317477 p depth K) ρ)
  ∃ F, F ∈ low ∧ F ∈ w271546 p depth K τ γ ∧
    (∀ i, F ∈ (Submodule.span K
        {w199037 p depth K (MvPolynomial.map (Int.castRingHom K) (u i)) ^ g i}
        ⊔ discrepancy) * low) ∧
    ev K depth (w664217 p K z) F ≠ 0

theorem one_step (k : ℕ) (hk : 6 ≤ k)
    (J : ℝ) (z : Variables → ℤ) (ρ : MvPolynomial Variables ℤ)
    (u : Marks → MvPolynomial Variables ℤ) (g : Marks → ℕ)
    (τ : Variables → ℝ) (γ : ℝ) (M : ℤ)
    (hz : ∀ i, v023688 (z i) ≤ τ i * J ∧ τ i ≤ 1/4)
    (hρ : small k J ρ ∧ eval z ρ = 0)
    (hu : ∀ i, small k J (u i) ∧ g i ≤ k ∧ 0 < eval z (u i) ∧
      v023688 (eval z (u i)) ≤ J / 4)
    (hpair : Pairwise fun i j => IsCoprime (eval z (u i)) (eval z (u j)))
    (hγ : 0 ≤ γ)
    (hgap : γ + 1 / (k : ℝ) ≤ ∑ i, (g i : ℝ) * (v023688 (eval z (u i)) / J))
    (hM : M ≠ 0) (hsize : v023688 M ≤ k * J)
    (hsec : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ M → k < p →
      sectionExists k z ρ u g τ γ p) :
    J < (bound k : ℝ) := by
  by_contra! h
  have arith : v285448 Variables Unit Marks 2 1 k (bound k) (bound k) :=
    w873140.w794403 Variables Unit Marks 2 1 6 k
      (by simp [Variables]) (by simp) (by simp [Marks]) (by decide)
      hk (by decide) (by omega) (by omega)
  obtain ⟨p, hp, hpm, hkp, vanishes⟩ :=
    arith J z (fun _ => ρ) (fun _ => u) (fun _ => g) τ (fun _ => γ) M h hz
      (fun _ => hρ) (fun _ _ => ⟨hu, hpair, hγ, hgap⟩) hM hsize
  let _ : Fact p.Prime := hp
  obtain ⟨F, hlow, hcost, hrep, hne⟩ := hsec p hpm hkp
  apply hne
  apply vanishes
  simp only [null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨hlow, hcost⟩, hrep⟩

end
end BealHeight

#print axioms w439130.w873140.w794403
#print axioms BealHeight.one_step
