import Mathlib
import KLWordDivision

namespace ProofGraph.KLRoots

open ProofGraph.KLTransfer

set_option maxHeartbeats 850000
local macro (name := proveKLCoxeterLetters) "auto_prove" : tactic =>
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

/- Positive roots in the coefficient ring, indexed by reflections. The
action is needed only on the additive group. The local sign assumption
concerns one simple generator and another root. There is no exchange
or length criterion among the hypotheses. -/
variable {I W R : Type} [Group W] {M : CoxeterMatrix I}
    {cs : CoxeterSystem M W} [CommRing R] [DistribMulAction W R]

structure RootData (cs : CoxeterSystem M W) (R : Type) [CommRing R]
    [DistribMulAction W R] where
  root : W → R
  nz : ∀ r, cs.IsReflection r → root r ≠ 0
  coprime : ∀ r t, cs.IsReflection r → cs.IsReflection t → r ≠ t →
    IsRelPrime (root r) (root t)
  congr : ∀ r, cs.IsReflection r → ∀ u : R, root r ∣ r • u - u
  own : ∀ r, cs.IsReflection r → r • root r = -root r
  other : ∀ i r, cs.IsReflection r → r ≠ cs.simple i →
    cs.simple i • root r = root (cs.simple i * r * cs.simple i)

variable (D : RootData cs R)

def RootData.Edge (x y : W) (a : R) : Prop :=
  ∃ r, cs.IsLeftInversion y r ∧ x = r*y ∧ a = D.root r

/-- Convert a simple generator into a letter for binary endpoint evaluation. -/
noncomputable def RootData.letter [IsDomain R] [CharZero R] (i : I) :
    EdgeLetter D.Edge := by
  classical
  -- On any word, absence from the inversion sequence forces positive sign.
  have pos (w : List I) (r : W) (hr : cs.IsReflection r)
      (h : r ∉ cs.leftInvSeq w) :
      (cs.wordProd w)⁻¹ • D.root r =
        D.root ((cs.wordProd w)⁻¹ * r * cs.wordProd w) := by
    induction w generalizing r with
    | nil => simp
    | cons j w ih =>
      rw [CoxeterSystem.leftInvSeq, List.mem_cons, not_or] at h
      let t := cs.simple j * r * cs.simple j
      have ht : cs.IsReflection t := by simpa [t] using hr.conj (cs.simple j)
      have hm : t ∉ cs.leftInvSeq w := by
        intro hm
        apply h.2
        exact List.mem_map.mpr ⟨t, hm, by simp [MulAut.conj, t, mul_assoc]⟩
      rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, mul_smul, D.other j r hr h.1,
          ih t ht hm]
      simp only [t, mul_assoc]
  -- Use the one direction of exchange in Mathlib on a reduced word.
  have asc (w r : W) (hr : cs.IsReflection r)
      (h : ¬ cs.length (r*w) < cs.length w) :
      w⁻¹ • D.root r = D.root (w⁻¹ * r * w) := by
    obtain ⟨v,hv,rfl⟩ := cs.exists_isReduced w
    exact pos v r hr (fun hm => h (cs.isLeftInversion_of_mem_leftInvSeq hv hm).2)
  -- For a descent, apply the ascent case at the opposite endpoint.
  have desc (w r : W) (hr : cs.IsReflection r)
      (h : cs.length (r*w) < cs.length w) :
      w⁻¹ • D.root r = -D.root (w⁻¹ * r * w) := by
    have h' := asc (r*w) r hr (by rw [← mul_assoc, hr.mul_self, one_mul]; exact not_lt_of_ge h.le)
    rw [mul_inv_rev, hr.inv, mul_smul, D.own r hr, smul_neg, mul_assoc w⁻¹ r r,
        hr.mul_self, mul_one, ← mul_assoc] at h'
    exact neg_eq_iff_eq_neg.mp h'
  let s := cs.simple i
  let cross := fun t : W => t * s * t⁻¹
  let down := fun t : W => cs.length (t*s) < cs.length t
  let β := fun t => D.root (cross t)
  let lo := fun t => if down t then t*s else t
  let hi := fun t => if down t then t else t*s
  let d := fun t => if down t then β t else 0
  have hs : cs.IsReflection s := cs.isReflection_simple i
  have cr (t : W) : cs.IsReflection (cross t) := hs.conj t
  have cr' (t : W) : cross (t*s) = cross t := by
    simp only [cross, mul_inv_rev, hs.inv, ← mul_assoc, s, cs.simple_mul_simple_cancel_right]
  have sw (t : W) : cross t * t = t*s := by simp only [cross, inv_mul_cancel_right]
  have sw' (t : W) : cross t * (t*s) = t := by rw [← mul_assoc, sw, mul_assoc, hs.mul_self, mul_one]
  -- The value on the selected last bit is the negative translate of the root.
  have selected (t : W) : (if down t then β t else -β t) = -(t • D.root s) := by
    have h : cs.length (s*t⁻¹) = cs.length (t*s) := by
      rw [← cs.length_inv (t*s), mul_inv_rev, hs.inv]
    by_cases ht : down t
    · have q := desc t⁻¹ s hs (by rw [h, cs.length_inv]; exact ht)
      rw [inv_inv] at q
      rw [if_pos ht, q, neg_neg]
    · have q := asc t⁻¹ s hs (by rw [h, cs.length_inv]; exact ht)
      rw [inv_inv] at q
      rw [if_neg ht, q]
  -- A different inversion persists when multiplying on the right by s.
  have keep (y r : W) (hr : cs.IsReflection r) (hy : cs.length (r*y) < cs.length y)
      (hn : r ≠ cross y) : cs.length (r*(y*s)) < cs.length (y*s) := by
    by_contra h
    let u := y⁻¹ * r * y
    have hu : cs.IsReflection u := by simpa [u] using hr.conj y⁻¹
    have hne : u ≠ s := by
      intro he
      exact hn (by rw [show cross y = y * s * y⁻¹ from rfl, ← he]; simp [u, mul_assoc])
    have k := asc (y*s) r hr h
    rw [mul_inv_rev, hs.inv, mul_smul, desc y r hr hy, smul_neg, D.other i u hu hne] at k
    have heq : s * y⁻¹ * r * (y*s) = cs.simple i * u * cs.simple i := by simp [s,u,mul_assoc]
    rw [heq] at k
    have htwo : (2:R) * D.root (cs.simple i * u * cs.simple i) = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero.mp k]
    exact (D.nz _ (by simpa [s] using hu.conj s)) ((mul_eq_zero.mp htwo).resolve_left (by norm_num))
  refine { lo := lo
           hi := hi
           root := β
           shift := d
           nz := fun t => D.nz _ (cr t)
           link := ?_
           step := ?_ }
  · intro t
    refine ⟨cross t, ⟨cr t, ?_⟩, ?_, rfl⟩
    · by_cases ht : down t
      · simpa only [hi, if_pos ht, sw] using (show cs.length (t*s) < cs.length t from ht)
      · simp only [hi, if_neg ht, sw']
        exact lt_of_le_of_ne' (le_of_not_gt ht) (cs.length_mul_simple_ne t i)
    · by_cases ht : down t <;> simp only [lo,hi,ht,↓reduceIte,sw,sw']
  · rintro _ y _ ⟨r,⟨hr,hy⟩,rfl,rfl⟩
    by_cases hr' : r = cross y
    · left
      rw [hr', sw] at hy ⊢
      have h₁ : down y := hy
      have h₂ : ¬ down (y*s) := by
        simp only [down,mul_assoc,hs.mul_self,mul_one]
        exact not_lt_of_ge hy.le
      simp [lo, hi, d, β, h₁, h₂, cr', mul_assoc, hs.mul_self]
    · right
      have h₀ : D.Edge (r*y) y (D.root r) := ⟨r,⟨hr,hy⟩,rfl,rfl⟩
      have h₁ : D.Edge (r*y*s) (y*s) (D.root r) :=
        ⟨r,⟨hr,keep y r hr hy hr'⟩,mul_assoc _ _ _,rfl⟩
      have hd : D.root r ∣ (if down y then β y else -β y) -
          (if down (r*y) then β (r*y) else -β (r*y)) := by
        rw [selected, selected, mul_smul, neg_sub_neg]
        exact D.congr r hr _
      refine ⟨D.coprime _ _ (cr y) hr (Ne.symm hr'), ?_⟩
      by_cases p : down y <;> by_cases q : down (r*y) <;>
        simp only [lo, hi, d, p, q, ↓reduceIte, sub_self, zero_sub, sub_zero] at hd ⊢
      · exact ⟨Or.inl ⟨h₁,hd⟩,Or.inr ⟨h₀,dvd_zero _⟩⟩
      · exact ⟨Or.inr ⟨h₁,hd⟩,Or.inl ⟨h₀,dvd_zero _⟩⟩
      · exact ⟨Or.inr ⟨h₀,dvd_zero _⟩,Or.inl ⟨h₁,hd⟩⟩
      · exact ⟨Or.inl ⟨h₀,dvd_zero _⟩,Or.inr ⟨h₁,hd⟩⟩

noncomputable def RootData.table [IsDomain R] [CharZero R] [DecompositionMonoid R]
    (word : List I) : EndpointTable D.Edge :=
  evaluateWord 1 (by
    rintro x a ⟨r,⟨_,hr⟩,_⟩
    simp at hr) (word.map D.letter)

attribute [local aesop unsafe apply] EndpointTable.divide

/- Division along every downward reflection of a Coxeter system with positive roots as specified above, on any word. -/
theorem coxeterWordDivision [IsDomain R] [CharZero R] [DecompositionMonoid R]
    (word : List I) (x y : W) (a : R) (hedge : D.Edge x y a)
    (f : (D.table word).V) (h : (D.table word).ev x f = 0) :
    ∃ g, (D.table word).ev y f = a • (D.table word).ev y g := by
  auto_prove

end ProofGraph.KLRoots
