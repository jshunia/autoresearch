import ElementaryRH.RealTests.Linear

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

open Polynomial

def unit (x : ℝ) := exp (-2*x)

theorem unit_mem (hx : 0 ≤ x) : unit x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by nlinarith)⟩

theorem unit_power (n : ℕ) (x : ℝ) : unit x ^ n * exp (-1*x) = exp (-(Odd n)*x) := by
  rw [unit,← exp_nat_mul,← exp_add,Odd]
  congr 1
  ring

def Test (f k : ℝ → ℝ) := lap 1 (fun x => k (unit x) * f x)

theorem test_poly (hf : Valid f) (p : ℝ[X]) :
    Test f p.eval = ∑ n ∈ range (p.natDegree+1), p.coeff n * lap (Odd n) f := by
  have e (x : ℝ) : p.eval (unit x)*f x*exp (-1*x) =
      ∑ n ∈ range (p.natDegree+1), p.coeff n * (f x * exp (-(Odd n)*x)) := by
    rw [eval_eq_sum_range,sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [← unit_power]
    ring
  simp_rw [Test,lap,e]
  rw [integral_finsetSum _ (fun n _ => (hf _ (odd_pos n)).int.const_mul (p.coeff n))]
  simp_rw [integral_const_mul]

structure Converges (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  source : ∀ l, Valid (F l)
  target : Valid f
  limit : ∀ n, Tendsto (fun l => lap (Odd n) (F l)) atTop (𝓝 (lap (Odd n) f))

variable {F G : ℕ → ℝ → ℝ}

theorem fixed (hf : Valid f) : Converges (fun _ => f) f :=
  ⟨fun _ => hf,hf,fun _ => tendsto_const_nhds⟩

theorem Converges.sub (h : Converges F f) (k : Converges G g) :
    Converges (fun l x => F l x - G l x) (fun x => f x - g x) := by
  refine ⟨fun l => (h.source l).sub (k.source l),h.target.sub k.target,fun n => ?_⟩
  have e := odd_pos n
  have q := h.limit n
  rw [((h.target _ e).sub (k.target _ e)).eq]
  exact (q.sub (k.limit n)).congr (fun l => (((h.source l _ e).sub (k.source l _ e)).eq).symm)

theorem Converges.test (h : Converges F f) (p : ℝ[X]) :
    Tendsto (fun l => Test (F l) p.eval) atTop (𝓝 (Test f p.eval)) := by
  simp_rw [test_poly h.target,test_poly (h.source _)]
  exact tendsto_finsetSum _ fun n _ => (h.limit n).const_mul _

theorem Converges.polynomial_nonneg (h : Converges F f)
    (hn : ∀ᶠ l in atTop, ∀ x : ℝ, 0 ≤ x → 0 ≤ F l x)
    (p : ℝ[X]) (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ p.eval t) : 0 ≤ Test f p.eval := by
  apply ge_of_tendsto (h.test p)
  filter_upwards [hn] with l hl
  exact setIntegral_nonneg measurableSet_Ici fun x hx =>
    mul_nonneg (mul_nonneg (hp _ (unit_mem hx)) (hl x hx)) (exp_pos _).le

end ElementaryRH.Laplace
