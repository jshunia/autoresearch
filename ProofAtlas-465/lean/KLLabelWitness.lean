import Mathlib
import KLWordDivision

namespace ProofGraph.KLLabels

open ProofGraph.KLTransfer

set_option maxHeartbeats 850000
local macro (name := proveKLLabelWitness) "auto_prove" : tactic =>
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

/- Labels and letters are stored last position first. A true bit
means membership in a proposed defect set. Read a true bit by taking
the higher prefix, a false bit by taking the lower one. -/
variable {R W K : Type} [CommRing R] {E : W → W → R → Prop}
    [AddCommGroup K] [Module R K]

def before : List Bool → List Bool → Prop
  | true :: _, false :: _ => True
  | true :: b, true :: a => before b a
  | false :: b, false :: a => before b a
  | _, _ => False

def reaches (o : W) : List (EdgeLetter E) → W → List Bool → Prop
  | [], t, [] => t = o
  | s :: rest, t, true :: a => reaches o rest (s.hi t) a
  | s :: rest, t, false :: a => reaches o rest (s.lo t) a
  | _, _, _ => False

/-- The conditions imposed on a form, including its scalar action. -/
def Separates {rev : List (EdgeLetter E)} (L : EndpointTable E)
    (col : List Bool → L.V) (t : W) (a : List Bool) (φ : L.V →ₗ[R] K) : Prop :=
  (∀ s ∈ rev, ∀ x, ∀ z : K, s.shift x • z = 0) ∧
  (∀ f, L.ev t f = 0 → φ f = 0) ∧
  (∀ b, before b a → φ (col b) = 0) ∧ φ (col a) ≠ 0

/-- A full family of columns and a support guarantee for their
separating linear forms. The module K is usually the residue field
with a field extension for the parameters. -/
structure Columns (K : Type) [AddCommGroup K] [Module R K] (o : W)
    (rev : List (EdgeLetter E)) (L : EndpointTable E) where
  col : List Bool → L.V
  complete : ∀ φ : L.V →ₗ[R] K, (∀ a, φ (col a) = 0) → ∀ f, φ f = 0
  detect : ∀ t a (φ : L.V →ₗ[R] K), Separates (rev := rev) L col t a φ → reaches o rev t a

variable {o : W} {rev : List (EdgeLetter E)} {L : EndpointTable E}

noncomputable def emptyColumns [IsDomain R] [DecompositionMonoid R]
    (o : W) (bottom : ∀ x a, ¬ E x o a) : Columns K o [] (emptyTable o bottom) := by
  classical
  let col : List Bool → R := fun a => if a = [] then 1 else 0
  refine { col := col
           complete := ?_
           detect := ?_ }
  · intro φ h f
    change R →ₗ[R] K at φ
    change R at f
    have h1 : φ 1 = 0 := by simpa [col] using (show φ (col []) = 0 from h [])
    have hf : φ f = 0 := by simpa [h1, smul_eq_mul] using φ.map_smul f (1 : R)
    exact hf
  · rintro t a φ ⟨_,hk,_,hn⟩
    cases a with
    | nil =>
      change t = o
      by_contra ht
      exact hn (hk _ (by simp [emptyTable, ht]; rfl))
    | cons b a =>
      exact False.elim (hn (by change φ (0 : R) = 0; exact map_zero φ))

/-- Splitting columns into those omitting or containing the last
position. The two forms used in the proof are just the restrictions
of the given form to the two coefficient spaces. -/
noncomputable def appendColumns (C : Columns K o rev L) (s : EdgeLetter E) :
    Columns K o (s :: rev) (extendTable L s) := by
  let col : List Bool → L.V × L.V
    | [] => 0
    | false :: a => (C.col a, 0)
    | true :: a => (0, C.col a)
  have pair (t : W) (p q : L.V) :
      (extendTable L s).ev t (p,q) =
        (L.ev (s.lo t) (p + s.shift t • q),
         L.ev (s.hi t) (p + (s.shift t - s.root t) • q)) := rfl
  refine { col := col
           complete := ?_
           detect := ?_ }
  · intro φ h f
    change (L.V × L.V) →ₗ[R] K at φ
    change L.V × L.V at f
    have h₀ := C.complete (φ.comp (LinearMap.inl R L.V L.V)) (fun a => h (false :: a))
    have h₁ := C.complete (φ.comp (LinearMap.inr R L.V L.V)) (fun a => h (true :: a))
    obtain ⟨p,q⟩ := f
    have hf : φ (p,q) = 0 := by
      rw [show (p,q) = (p,0) + (0,q) by simp, map_add,
          show φ (p,0) = 0 from h₀ p, show φ (0,q) = 0 from h₁ q, add_zero]
    exact hf
  · rintro t a φ ⟨hz,hk,he,hn⟩
    change (L.V × L.V) →ₗ[R] K at φ
    let φ₀ := φ.comp (LinearMap.inl R L.V L.V)
    let φ₁ := φ.comp (LinearMap.inr R L.V L.V)
    have split (p q : L.V) : φ (p,q) = φ₀ p + φ₁ q := by
      rw [show (p,q) = (p,0) + (0,q) by simp, map_add]
      rfl
    have hd := hz s (by simp) t
    have hp : ∀ u ∈ rev, ∀ y, ∀ z : K, u.shift y • z = 0 :=
      fun u hu => hz u (List.mem_cons_of_mem s hu)
    cases a with
    | nil => exact False.elim (hn (map_zero φ))
    | cons bit a =>
      cases bit with
      | false =>
        -- Every column containing the last position is earlier.
        have allq : ∀ q, φ₁ q = 0 :=
          C.complete φ₁ (fun b => he (true :: b) (by trivial))
        refine C.detect (s.lo t) a φ₀ ⟨hp, ?_, fun b h => he (false :: b) h, hn⟩
        intro p h
        obtain ⟨q,hq⟩ := L.divide _ _ _ (s.link t) p h
        -- Choose a correction making both evaluations vanish.
        have e : p - s.shift t • q + (s.shift t - s.root t) • q = p - s.root t • q := by
          rw [sub_smul]
          abel
        have k := hk (p - s.shift t • q, q) (by
          rw [pair, sub_add_cancel, h, e, map_sub, hq, map_smul, sub_self]
          rfl)
        change φ (p - s.shift t • q, q) = 0 at k
        rw [split, map_sub, map_smul, hd, allq, sub_zero, add_zero] at k
        exact k
      | true =>
        -- The shift is killed in K. Subtract it to annul the lower part.
        refine C.detect (s.hi t) a φ₁ ⟨hp, ?_, fun b h => he (true :: b) h, hn⟩
        intro q h
        have e : -(s.shift t • q) + (s.shift t - s.root t) • q = -(s.root t • q) := by
          rw [sub_smul]
          abel
        have k := hk (-(s.shift t • q), q) (by
          rw [pair, neg_add_cancel, map_zero, e, map_neg, map_smul, h, smul_zero, neg_zero]
          rfl)
        change φ (-(s.shift t • q), q) = 0 at k
        rw [split, map_neg, map_smul, hd, neg_zero, zero_add] at k
        exact k

/-- The position monomials in the evaluation table of the forward word. -/
noncomputable def wordColumns [IsDomain R] [DecompositionMonoid R]
    (K : Type) [AddCommGroup K] [Module R K]
    (o : W) (bottom : ∀ x a, ¬ E x o a) (rev : List (EdgeLetter E)) :
    Columns K o rev (evaluateWord o bottom rev.reverse) := by
  induction rev with
  | nil => exact emptyColumns o bottom
  | cons s rev ih =>
    simp only [List.reverse_cons, evaluateWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact appendColumns ih s

attribute [local aesop unsafe apply, local grind →] Columns.detect

/- Every column with a separating form at an endpoint reconstructs a label path reaching the identity. -/
theorem separationReachesOrigin [IsDomain R] [DecompositionMonoid R]
    (o : W) (bottom : ∀ x a, ¬ E x o a) (rev : List (EdgeLetter E))
    (t : W) (a : List Bool)
    (φ : (evaluateWord o bottom rev.reverse).V →ₗ[R] K)
    (h : Separates (rev := rev) (evaluateWord o bottom rev.reverse)
      (wordColumns K o bottom rev).col t a φ) :
    reaches o rev t a := by
  auto_prove

end ProofGraph.KLLabels
