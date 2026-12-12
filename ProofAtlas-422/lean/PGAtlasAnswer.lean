import Mathlib
import ProofAtlasControlAndEnergies
set_option autoImplicit false
namespace PGAtlasAnswer
noncomputable def accepts : (ProofGraph.ControlAndEnergies.ControlAnswer) → Prop := ProofGraph.ControlAndEnergies.optimalControl
theorem specification (x : ProofGraph.ControlAndEnergies.ControlAnswer) : accepts x ↔ (ProofGraph.ControlAndEnergies.optimalControl) x := Iff.rfl
end PGAtlasAnswer
