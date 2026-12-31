import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

def lap (t : ℝ) (f : ℝ → ℝ) := ∫ x in Set.Ici 0, f x * exp (-t*x)

structure Transform (t : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop where
  int : IntegrableOn (fun x => f x * exp (-t*x)) (Set.Ici 0)
  eq : lap t f = v

theorem Transform.add (hf : Transform t f u) (hg : Transform t g v) :
    Transform t (fun x => f x + g x) (u+v) := by
  constructor
  · simp_rw [add_mul]
    exact hf.int.add hg.int
  · rw [← hf.eq,← hg.eq]
    simp_rw [lap,add_mul,integral_add hf.int hg.int]

theorem Transform.sub (hf : Transform t f u) (hg : Transform t g v) :
    Transform t (fun x => f x - g x) (u-v) := by
  constructor
  · simp_rw [sub_mul]
    exact hf.int.sub hg.int
  · rw [← hf.eq,← hg.eq]
    simp_rw [lap,sub_mul,integral_sub hf.int hg.int]

theorem Transform.scale (hf : Transform t f u) (a : ℝ) :
    Transform t (fun x => a*f x) (a*u) := by
  constructor
  · simp_rw [mul_assoc]
    exact hf.int.const_mul _
  · rw [← hf.eq]
    simp_rw [lap,mul_assoc,integral_const_mul]

theorem Transform.sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ} {y : ι → ℝ}
    (h : ∀ i ∈ s, Transform t (F i) (y i)) :
    Transform t (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, y i) := by
  have j := fun i hi => (h i hi).int
  constructor
  · simp_rw [sum_mul]
    exact integrable_finsetSum s j
  · simp_rw [lap,sum_mul]
    rw [integral_finsetSum s j]
    exact sum_congr rfl fun i hi => (h i hi).eq

theorem transform_exp (ht : 0 < t+a) :
    Transform t (fun x => exp (-a*x)) (1/(t+a)) := by
  have e : ∀ x, exp (-a*x) * exp (-t*x) = exp (-(t+a)*x) := by
    intro x
    rw [← exp_add]
    congr 1
    ring
  constructor
  · simp_rw [e]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) _)
  · simp_rw [lap,e,integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
    rw [mul_zero,exp_zero,neg_div_neg_eq]

theorem transform_const (ht : 0 < t) (a : ℝ) : Transform t (fun _ => a) (a/t) := by
  simpa [div_eq_mul_inv] using (transform_exp (by simpa : 0 < t+0)).scale a

def Odd (n : ℕ) : ℝ := 1+2*n

theorem odd_pos (n : ℕ) : 0 < Odd n := by unfold Odd; positivity

def Valid (f : ℝ → ℝ) := ∀ t : ℝ, 0 < t → Transform t f (lap t f)

theorem valid_of_transform {h : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < t → Transform t f (h t)) :
    Valid f := fun t ht => ⟨(hf t ht).int,rfl⟩

theorem Valid.sub (hf : Valid f) (hg : Valid g) : Valid (fun x => f x - g x) :=
  fun t ht => ⟨((hf t ht).sub (hg t ht)).int,rfl⟩

theorem Valid.add (hf : Valid f) (hg : Valid g) : Valid (fun x => f x + g x) :=
  fun t ht => ⟨((hf t ht).add (hg t ht)).int,rfl⟩

theorem Valid.scale (hf : Valid f) (a : ℝ) : Valid (fun x => a*f x) :=
  fun t ht => ⟨((hf t ht).scale a).int,rfl⟩

theorem valid_const (a : ℝ) : Valid (fun _ => a) :=
  fun _ ht => ⟨(transform_const ht a).int,rfl⟩

theorem valid_exp (ha : 0 ≤ a) : Valid (fun x => exp (-a*x)) :=
  fun t ht => ⟨(transform_exp (show 0 < t+a by linarith)).int,rfl⟩

end ElementaryRH.Laplace
