import Mathlib

namespace ProofGraph.Kinetic

open MeasureTheory Set
open scoped Topology

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ → Phase → ℝ
abbrev EM := ℝ → Vec → Vec

noncomputable def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i 1)
noncomputable def dx (f : Vec → ℝ) (i : Fin 3) (x : Vec) := fderiv ℝ f x (basis i)
noncomputable def dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ) :=
  derivWithin f (Ici 0) t
noncomputable def div (F : Vec → Vec) (x : Vec) := ∑ i, dx (fun y => F y i) i x
noncomputable def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![dx (fun y => F y 2) 1 x - dx (fun y => F y 1) 2 x,
    dx (fun y => F y 0) 2 x - dx (fun y => F y 2) 0 x,
    dx (fun y => F y 1) 0 x - dx (fun y => F y 0) 1 x]
noncomputable def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1*b 2 - a 2*b 1, a 2*b 0 - a 0*b 2, a 0*b 1 - a 1*b 0]

noncomputable def momentumEnergy (p : Vec) : ℝ := Real.sqrt (1 + ‖p‖^2)
noncomputable def velocity (p : Vec) : Vec := (momentumEnergy p)⁻¹ • p
noncomputable def density (f : Phase → ℝ) (x : Vec) := 4 * Real.pi * ∫ p : Vec, f (x,p)
noncomputable def current (f : Phase → ℝ) (x : Vec) : Vec :=
  (4 * Real.pi) • ∫ p : Vec, f (x,p) • velocity p

structure Datum where
  f : Phase → ℝ
  E : Vec → Vec
  B : Vec → Vec

def FiniteEnergy (d : Datum) :=
  Integrable (fun z : Phase => momentumEnergy z.2 * d.f z) ∧
  MemLp d.E 2 volume ∧ MemLp d.B 2 volume

def Constraints (d : Datum) :=
  (∀ z, 0 ≤ d.f z) ∧ (∀ x, Integrable (fun p : Vec => d.f (x,p))) ∧
  ∀ x, div d.E x = density d.f x ∧ div d.B x = 0

structure RVMFlow where
  f : Particle
  E : EM
  B : EM

def FiniteEnergyClassical (I : Set ℝ) (d : Datum) (s : RVMFlow) :=
  ContDiffOn ℝ 1 (Function.uncurry s.f) (I ×ˢ univ) ∧
  ContDiffOn ℝ 1 (Function.uncurry s.E) (I ×ˢ univ) ∧
  ContDiffOn ℝ 1 (Function.uncurry s.B) (I ×ˢ univ) ∧
  s.f 0 = d.f ∧ s.E 0 = d.E ∧ s.B 0 = d.B ∧ ∀ t ∈ I,
  FiniteEnergy ⟨s.f t,s.E t,s.B t⟩ ∧ Constraints ⟨s.f t,s.E t,s.B t⟩ ∧ ∀ x,
    dt (fun τ => s.E τ x) t = curl (s.B t) x - current (s.f t) x ∧
    dt (fun τ => s.B τ x) t = -curl (s.E t) x ∧ ∀ p,
    dt (fun τ => s.f τ (x,p)) t + (∑ i, velocity p i * dx (fun y => s.f t (y,p)) i x) +
      (∑ i, (s.E t x + cross (velocity p) (s.B t x)) i *
        dx (fun q => s.f t (x,q)) i p) = 0

/-- The source does not fix a Sobolev exponent for 'sufficiently regular'.
Local finite-energy classical solvability captures that threshold without requiring compact tails. -/
def RVMGlobal : Prop :=
  ∀ d : Datum, FiniteEnergy d → Constraints d →
    (∃ (T : ℝ) (s : RVMFlow), 0 < T ∧ FiniteEnergyClassical (Ico 0 T) d s) →
    ∃ s : RVMFlow, FiniteEnergyClassical (Ici 0) d s

end ProofGraph.Kinetic
