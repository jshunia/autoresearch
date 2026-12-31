import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Moments

def Expanded (F : ℂ → ℂ) (a r : ℝ) : Prop :=
  ∃ c : ℕ → ℂ, ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => c n * z^n) (F (a+z))

variable {F G : ℂ → ℂ} {a r : ℝ}

theorem Expanded.const (w : ℂ) : Expanded (fun _ => w) a r := by
  refine ⟨fun n => if n = 0 then w else 0, fun z _ => ?_⟩
  have e (n : ℕ) : (if n = 0 then w else 0) * z^n = if n = 0 then w else 0 := by
    split <;> simp_all
  simp_rw [e]
  exact hasSum_ite_eq 0 w

theorem Expanded.id : Expanded (fun z => z) a r := by
  have h := Expanded.const (a:=a) (r:=r) a
  obtain ⟨c,hc⟩ := h
  refine ⟨fun n => c n + if n = 1 then 1 else 0,fun z hz => ?_⟩
  have e (n : ℕ) : (c n+(if n = 1 then 1 else 0))*z^n = c n*z^n + (if n = 1 then z else 0) := by
    by_cases hn : n = 1 <;> simp [hn,add_mul]
  simp_rw [e]
  exact (hc z hz).add (hasSum_ite_eq 1 z)

theorem Expanded.add (h : Expanded F a r) (k : Expanded G a r) :
    Expanded (fun z => F z + G z) a r := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨fun n => c n + d n,fun z hz => by simpa only [add_mul] using (hc z hz).add (hd z hz)⟩

theorem Expanded.sub (h : Expanded F a r) (k : Expanded G a r) :
    Expanded (fun z => F z - G z) a r := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨fun n => c n - d n,fun z hz => by simpa only [sub_mul] using (hc z hz).sub (hd z hz)⟩

set_option maxHeartbeats 900000 in
theorem Expanded.mul (h : Expanded F a r) (k : Expanded G a r) :
    Expanded (fun z => F z * G z) a r := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨fun n => ∑ j ∈ range (n+1), c j * d (n-j),fun z hz => ?_⟩
  have q := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr (hc z hz).summable)
    (summable_norm_iff.mpr (hd z hz).summable)
  rw [(hc z hz).tsum_eq,(hd z hz).tsum_eq] at q
  refine q.congr_fun ?_
  intro n
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_mul_mul_comm (c j) (z^j),← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem Expanded.reflect (h : Expanded F (1-a) r) :
    Expanded (fun s => F (1-s)) a r := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun n => c n * (-1)^n, fun z hz => ?_⟩
  have t := hc (-z) (by rwa [norm_neg])
  rw [Complex.ofReal_sub,Complex.ofReal_one,← sub_eq_add_neg,sub_sub] at t
  simpa only [mul_assoc,← mul_pow,neg_one_mul] using t

end ElementaryRH.Moments
