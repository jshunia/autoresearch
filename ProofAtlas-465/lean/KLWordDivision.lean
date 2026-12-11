import Mathlib

namespace ProofGraph.KLTransfer

set_option maxHeartbeats 850000
local macro (name := proveKLWordDivision) "auto_prove" : tactic =>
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

/- A letter gives the two prefix endpoints, in increasing order, and
the two possible values d and d - β of the new position variable.
E x y a says that a lower reflection edge from y to x has root a.
All the conditions on a letter are local. None refers to a word. -/
variable {R W : Type} [CommRing R]

structure EdgeLetter (E : W → W → R → Prop) where
  lo : W → W
  hi : W → W
  root : W → R
  shift : W → R
  nz : ∀ y, root y ≠ 0
  link : ∀ y, E (lo y) (hi y) (root y)
  step : ∀ x y a, E x y a →
    (lo x = lo y ∧ hi x = hi y ∧ root x = root y ∧ shift y = shift x + a) ∨
    (IsRelPrime (root y) a ∧
     (E (lo x) (lo y) a ∧ a ∣ shift y - shift x ∨
      E (hi x) (lo y) a ∧ a ∣ shift y - (shift x - root x)) ∧
     (E (lo x) (hi y) a ∧ a ∣ (shift y - root y) - shift x ∨
      E (hi x) (hi y) a ∧ a ∣ (shift y - root y) - (shift x - root x)))

/-- The domain is the module of polynomial coefficients. The codomain
uses the same binary tree for all endpoints, padding missing rows by zero.
Both cancellation and division give witnesses in the domain. -/
structure EndpointTable (E : W → W → R → Prop) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module R V]
  ev : W → V →ₗ[R] V
  cancel : ∀ b : R, b ≠ 0 → ∀ u v : V, b • u = b • v → u = v
  coprime : ∀ t (a b : R), b ≠ 0 → IsRelPrime b a → ∀ f g,
    a • ev t f = b • ev t g → ∃ w, ev t f = b • ev t w
  divide : ∀ x y a, E x y a → ∀ f, ev x f = 0 → ∃ w, ev y f = a • ev y w

attribute [instance] EndpointTable.add EndpointTable.mod

variable {E : W → W → R → Prop}

/-- Empty word. Only the identity has a nonzero image. -/
noncomputable def emptyTable [IsDomain R] [DecompositionMonoid R]
    (one : W) (bottom : ∀ x a, ¬ E x one a) : EndpointTable E := by
  classical
  refine { V := R
           ev := fun t => if t = one then LinearMap.id else 0
           cancel := ?_
           coprime := ?_
           divide := ?_ }
  · intro b hb u v h
    exact mul_left_cancel₀ hb h
  · intro t a b _ hab f g h
    by_cases ht : t = one
    · simp [ht, smul_eq_mul] at h ⊢
      exact hab.dvd_of_dvd_mul_left ⟨g, h⟩
    · exact ⟨0, by simp [ht]⟩
  · intro x y a h f _
    have hy : y ≠ one := fun he => bottom x a (he ▸ h)
    exact ⟨0, by simp [hy]⟩

/-- On appending a letter, evaluate p + z q on the two prefix fibres.
The first entry sees z = d. The second sees z = d - β. -/
def lastEval (L : EndpointTable E) (s : EdgeLetter E) (t : W) :
    (L.V × L.V) →ₗ[R] (L.V × L.V) :=
  let evalAt (y : W) (u : R) :=
    (L.ev y).comp (LinearMap.fst R L.V L.V + u • LinearMap.snd R L.V L.V)
  (evalAt (s.lo t) (s.shift t)).prod (evalAt (s.hi t) (s.shift t - s.root t))

/-- The induction step. The kernel over the lower part is exactly β times
the higher prefix image. This gives both required division operations. -/
def extendTable (L : EndpointTable E) (s : EdgeLetter E) : EndpointTable E := by
  let F := lastEval L s
  have pair (t : W) (v : L.V × L.V) :
      F t v = (L.ev (s.lo t) (v.1 + s.shift t • v.2),
               L.ev (s.hi t) (v.1 + (s.shift t - s.root t) • v.2)) := rfl
  have constPair (t : W) (p : L.V) :
      F t (p, 0) = (L.ev (s.lo t) p, L.ev (s.hi t) p) := by simp [pair]
  have kernel (t : W) (v : L.V × L.V) (h : (F t v).1 = 0) :
      ∃ z, (F t v).2 = s.root t • L.ev (s.hi t) z := by
    obtain ⟨z, hz⟩ := L.divide _ _ _ (s.link t) (v.1 + s.shift t • v.2) h
    refine ⟨z - v.2, ?_⟩
    change L.ev (s.hi t) (v.1 + (s.shift t - s.root t) • v.2) = _
    rw [map_sub, smul_sub, ← hz, sub_smul, ← add_sub_assoc, map_sub, map_smul]
  have lift (t : W) (u z : L.V) :
      F t (u + s.shift t • z, -z) =
        (L.ev (s.lo t) u, L.ev (s.hi t) u + s.root t • L.ev (s.hi t) z) := by
    rw [pair]
    simp only [smul_neg, sub_smul, map_add, map_neg, map_smul, map_sub, Prod.mk.injEq]
    constructor <;> abel
  refine { V := L.V × L.V
           ev := F
           cancel := ?_
           coprime := ?_
           divide := ?_ }
  · intro b hb u v h
    exact Prod.ext (L.cancel b hb _ _ (congrArg Prod.fst h))
      (L.cancel b hb _ _ (congrArg Prod.snd h))
  · intro t a b hb hab f g h
    -- Divide the lower projection first and subtract its common lift.
    obtain ⟨u, hu⟩ := L.coprime (s.lo t) a b hb hab
      (f.1 + s.shift t • f.2) (g.1 + s.shift t • g.2) (congrArg Prod.fst h)
    let k : L.V × L.V := (u, 0)
    have hl : (F t f).1 = b • (F t k).1 := by
      simpa only [k, constPair] using (show (F t f).1 = b • L.ev (s.lo t) u from hu)
    have hl' : (F t g).1 = a • (F t k).1 := by
      apply L.cancel b hb
      rw [smul_comm b a, ← hl]
      exact (congrArg Prod.fst h).symm
    obtain ⟨v, hv⟩ := kernel t (f - b • k) (by simp [hl])
    obtain ⟨w, hw⟩ := kernel t (g - a • k) (by simp [hl'])
    simp only [map_sub, map_smul, Prod.snd_sub] at hv hw
    change (F t f).2 - b • (F t k).2 = _ at hv
    change (F t g).2 - a • (F t k).2 = _ at hw
    -- The common β factor cancels on the remaining higher parts.
    have high : a • L.ev (s.hi t) v = b • L.ev (s.hi t) w := by
      apply L.cancel _ (s.nz t)
      rw [smul_comm (s.root t) a, smul_comm (s.root t) b, ← hv, ← hw,
          smul_sub, smul_sub, smul_comm a b]
      exact congrArg (fun z : L.V => z - b • a • (F t k).2) (congrArg Prod.snd h)
    obtain ⟨z, hz⟩ := L.coprime (s.hi t) a b hb hab v w high
    refine ⟨(u + s.shift t • z, -z), ?_⟩
    rw [lift]
    apply Prod.ext
    · exact hu
    · rw [hz, smul_comm (s.root t) b] at hv
      rw [sub_eq_iff_eq_add] at hv
      change (F t f).2 = b • (L.ev (s.hi t) u + s.root t • L.ev (s.hi t) z)
      rw [hv, add_comm, smul_add]
      simp only [k, constPair]
  · intro x y a h v h0
    rcases s.step x y a h with ⟨hlo,hhi,hroot,hshift⟩ | ⟨hab,hlo,hhi⟩
    · -- The reflection is the one interchanging the two prefixes.
      refine ⟨(v.2,0), ?_⟩
      rw [pair, hlo, hhi, hroot, Prod.mk_eq_zero] at h0
      rw [pair, constPair, hshift, add_sub_right_comm]
      apply Prod.ext
      · simp only [add_smul, ← add_assoc, map_add, map_smul, Prod.smul_mk] at h0 ⊢
        rw [h0.1, zero_add]
      · simp only [add_smul, ← add_assoc, map_add, map_smul, Prod.smul_mk] at h0 ⊢
        rw [h0.2, zero_add]
    · -- Otherwise both prefixes descend, possibly in the opposite order.
      rw [pair, Prod.mk_eq_zero] at h0
      have along (t z : W) (r d : R) (he : E z t a)
          (hd : a ∣ r - d) (hv : L.ev z (v.1 + d • v.2) = 0) :
          ∃ u, L.ev t (v.1 + r • v.2) = a • L.ev t u := by
        obtain ⟨p, hp⟩ := L.divide _ _ _ he _ hv
        obtain ⟨k, hk⟩ := hd
        have hr : r = d + a*k := by rw [← hk]; abel
        refine ⟨p + k • v.2, ?_⟩
        rw [hr, add_smul, ← add_assoc, map_add, hp, mul_smul, map_smul, map_add, smul_add]
      have low : ∃ u, (F y v).1 = a • L.ev (s.lo y) u := by
        rcases hlo with ⟨he,hd⟩ | ⟨he,hd⟩
        · exact along _ _ _ _ he hd h0.1
        · exact along _ _ _ _ he hd h0.2
      have high : ∃ w, (F y v).2 = a • L.ev (s.hi y) w := by
        rcases hhi with ⟨he,hd⟩ | ⟨he,hd⟩
        · exact along _ _ _ _ he hd h0.1
        · exact along _ _ _ _ he hd h0.2
      obtain ⟨u, hu⟩ := low
      obtain ⟨w, hw⟩ := high
      -- Glue the divided projections. Their difference belongs to the
      -- higher module multiplied by β, even after division by a.
      obtain ⟨g,hg⟩ := kernel y (v - a • (u,0)) (by simp [constPair, hu])
      rw [map_sub, map_smul, constPair, Prod.snd_sub, hw] at hg
      change a • L.ev (s.hi y) w - a • L.ev (s.hi y) u = _ at hg
      rw [← smul_sub, ← map_sub] at hg
      obtain ⟨z, hz⟩ := L.coprime (s.hi y) a (s.root y) (s.nz y) hab _ g hg
      rw [map_sub, sub_eq_iff_eq_add] at hz
      refine ⟨(u + s.shift y • z, -z), ?_⟩
      rw [lift]
      apply Prod.ext
      · exact hu
      · rw [hz,add_comm] at hw
        exact hw

/-- The actual binary evaluation recursion, starting at the empty word. -/
noncomputable def evaluateWord [IsDomain R] [DecompositionMonoid R]
    (one : W) (bottom : ∀ x a, ¬ E x one a) (word : List (EdgeLetter E)) : EndpointTable E :=
  word.foldl extendTable (emptyTable one bottom)

attribute [local aesop unsafe apply] EndpointTable.divide EndpointTable.coprime

/- For every finite word of letters obeying the local reflection rules, divide inside the actual endpoint image. -/
theorem divideAlongWord [IsDomain R] [DecompositionMonoid R]
    (one : W) (bottom : ∀ x a, ¬ E x one a) (word : List (EdgeLetter E))
    (x y : W) (a : R) (edge : E x y a)
    (f : (evaluateWord one bottom word).V) (h : (evaluateWord one bottom word).ev x f = 0) :
    ∃ g, (evaluateWord one bottom word).ev y f = a • (evaluateWord one bottom word).ev y g := by
  auto_prove

/- Coprime cancellation holds inside the same image, without a basis hypothesis. -/
theorem cancelAlongWord [IsDomain R] [DecompositionMonoid R]
    (one : W) (bottom : ∀ x a, ¬ E x one a) (word : List (EdgeLetter E))
    (y : W) (a b : R) (hb : b ≠ 0) (hab : IsRelPrime b a)
    (f g : (evaluateWord one bottom word).V)
    (h : a • (evaluateWord one bottom word).ev y f = b • (evaluateWord one bottom word).ev y g) :
    ∃ u, (evaluateWord one bottom word).ev y f = b • (evaluateWord one bottom word).ev y u := by
  auto_prove

end ProofGraph.KLTransfer
