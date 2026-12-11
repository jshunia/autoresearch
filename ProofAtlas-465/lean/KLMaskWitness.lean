import Mathlib
import KLCoxeterLetters
import KLLabelWitness

namespace ProofGraph.KLLabels

open ProofGraph.KLTransfer
open ProofGraph.KLRoots

set_option maxHeartbeats 850000
local macro (name := proveKLMaskWitness) "auto_prove" : tactic =>
  `(tactic| first
    | (rfl; done)
    | (assumption; done)
    | (trivial; done)
    | (contradiction; done)
    | (ac_rfl; done)
    | (decide; done)
    | (norm_num; done)
    | (omega; done)
    | (ring; done)
    | (ring_nf; done)
    | (abel; done)
    | (group; done)
    | (noncomm_ring; done)
    | (linarith; done)
    | (nlinarith; done)
    | (positivity; done)
    | (gcongr; done)
    | (bound; done)
    | (finiteness; done)
    | (tauto; done)
    | ((try push_cast); (try field_simp); ring; done)
    | ((try push_cast); norm_num; done)
    | (simp; done)
    | (simp_all; done)
    | (aesop; done)
    | (grind; done)
    | (simp_all; grind; done)
    | ((try simp_all); omega; done)
    | (decide +kernel; done))

/- Words, masks and defect vectors all read last entry first.
The last selected letter, if any, is undone by right multiplication.
Defect membership is tested on the resulting preceding product. -/
variable {I W R K : Type} [Group W] {M : CoxeterMatrix I}
    {cs : CoxeterSystem M W} [CommRing R] [DistribMulAction W R]
    [IsDomain R] [CharZero R] [DecompositionMonoid R]
    [AddCommGroup K] [Module R K]

def predecessor (cs : CoxeterSystem M W) (i : I) (t : W) (b : Bool) : W :=
  if b then t * cs.simple i else t

def IsMask (cs : CoxeterSystem M W) : List I → W → List Bool → List Bool → Prop
  | [], t, [], [] => t = 1
  | i :: w, t, d :: a, b :: bs =>
    let u := predecessor cs i t b
    (d = true ↔ cs.length (u * cs.simple i) < cs.length u) ∧ IsMask cs w u a bs
  | _, _, _, _ => False

/-- A selection by position sets. The edge property explicitly requires
the edge label to annihilate the target of the separating forms. -/
structure MaskRule (K : Type) [AddCommGroup K] [Module R K] (cs : CoxeterSystem M W)
    (E : W → W → R → Prop) (rev : List I) where
  accepts : W → List Bool → Prop
  sound : ∀ t a, accepts t a → ∃! b, IsMask cs rev t a b
  down : ∀ x y r, E x y r → (∀ z : K, r • z = 0) → ∀ a, accepts y a → accepts x a

variable (D : RootData cs R)

/-- Evaluation in ordinary word order for a word supplied last letter first. -/
noncomputable def atWord (rev : List I) : EndpointTable D.Edge :=
  evaluateWord 1 (by
    rintro _ _ ⟨r,⟨_,hr⟩,_⟩
    simp at hr) (rev.map D.letter).reverse

/-- All earlier position columns and an arbitrary common set of relations
must vanish under the same form. The common set may be the image of one
generic transfer. It may even be empty. -/
noncomputable def maskRule (K : Type) [AddCommGroup K] [Module R K] (rev : List I)
    (relations : Set (atWord D rev).V) : MaskRule K cs D.Edge rev := by
  classical
  let C : Columns K 1 (rev.map D.letter) (atWord D rev) :=
    wordColumns K 1 (by
      rintro _ _ ⟨r,⟨_,hr⟩,_⟩
      simp at hr) (rev.map D.letter)
  let accepts := fun t a => ∃ φ : (atWord D rev).V →ₗ[R] K,
    Separates (rev := rev.map D.letter) (atWord D rev) C.col t a φ ∧
      ∀ f ∈ relations, φ f = 0
  -- The reconstruction works on every path reaching the origin.
  have read (w : List I) (t : W) (a : List Bool)
      (h : reaches 1 (w.map D.letter) t a) : ∃! b, IsMask cs w t a b := by
    induction w generalizing t a with
    | nil =>
      cases a with
      | nil =>
        refine ⟨[], h, ?_⟩
        rintro (_|_) h'
        · rfl
        · exact False.elim h'
      | cons d a => exact False.elim h
    | cons i w ih =>
      cases a with
      | nil => exact False.elim h
      | cons d a =>
        -- For a fixed endpoint the descent tests for the two
        -- possible preceding products give opposite answers.
        let b := d ^^ decide (cs.length (t * cs.simple i) < cs.length t)
        have turn : cs.length t < cs.length (t * cs.simple i) ↔
            ¬ cs.length (t * cs.simple i) < cs.length t := by
          have := cs.length_mul_simple_ne t i
          omega
        have bit (c : Bool) :
            (d = true ↔ cs.length (predecessor cs i t c * cs.simple i) <
              cs.length (predecessor cs i t c)) ↔ c = b := by
          cases d <;> cases c <;> simp [predecessor, b, turn]
        have step : reaches 1 (w.map D.letter) (predecessor cs i t b) a := by
          have hlo : (D.letter i).lo t =
              if cs.length (t * cs.simple i) < cs.length t then t * cs.simple i else t := rfl
          have hhi : (D.letter i).hi t =
              if cs.length (t * cs.simple i) < cs.length t then t else t * cs.simple i := rfl
          cases d <;> by_cases ht : cs.length (t * cs.simple i) < cs.length t <;>
            simpa [reaches, b, predecessor, ht, hlo, hhi] using h
        obtain ⟨u,hu,huniq⟩ := ih _ _ step
        refine ⟨b :: u, ⟨(bit b).mpr rfl,hu⟩, ?_⟩
        rintro (_|⟨c,v⟩) h'
        · exact False.elim h'
        · rw [IsMask] at h'
          have : c = b := (bit c).mp h'.1
          subst c
          exact congrArg (List.cons b) (huniq v h'.2)
  refine { accepts := accepts
           sound := ?_
           down := ?_ }
  · rintro t a ⟨φ,hφ,_⟩
    exact read rev t a (C.detect t a φ hφ)
  · rintro x y r hxy hr a ⟨φ,⟨hz,hk,he,hn⟩,kill⟩
    refine ⟨φ,⟨hz, ?_,he,hn⟩,kill⟩
    intro f hf
    obtain ⟨g,hg⟩ := (atWord D rev).divide x y r hxy f hf
    have h := hk (f - r • g) (by rw [map_sub, map_smul, hg, sub_self])
    rwa [map_sub, map_smul, hr, sub_zero] at h

attribute [local aesop unsafe apply, local grind →] MaskRule.sound
attribute [local aesop unsafe apply] MaskRule.down

/- Any label selected by the common separation test corresponds to exactly one binary mask at that endpoint. -/
theorem uniqueSelectedMask (K : Type) [AddCommGroup K] [Module R K] (rev : List I)
    (relations : Set (atWord D rev).V) (t : W) (a : List Bool)
    (ha : (maskRule D K rev relations).accepts t a) :
    ∃! b, IsMask cs rev t a b := by
  auto_prove

/- Selection is preserved along every downward reflection whose root annihilates the target module. -/
theorem selectionDescends (K : Type) [AddCommGroup K] [Module R K] (rev : List I)
    (relations : Set (atWord D rev).V) (x y : W) (r : R) (edge : D.Edge x y r)
    (hr : ∀ z : K, r • z = 0) (a : List Bool)
    (ha : (maskRule D K rev relations).accepts y a) :
    (maskRule D K rev relations).accepts x a := by
  auto_prove

end ProofGraph.KLLabels
