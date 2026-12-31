import ElementaryRH.Waves.Correction
import ElementaryRH.Waves.Bound
import ElementaryRH.Primitive.Band

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace ElementaryRH.Laplace

variable {f g : ℝ → ℝ} {t u v a b x y : ℝ}

open Spectral Moments
variable {r : ℕ → FiniteRoots}

theorem even_value (ht : 0 < t) : Moments.R (t+1+2) - Moments.D (t+1) = psiMoment (t+1) - 1/t := by
  rw [R_shift (by linarith : 0 < t+1),D_real log_central_gcd (by linarith : 1 < t+1),add_sub_cancel_right]
  ring

def model (r : ℕ → FiniteRoots) (l : ℕ) (x : ℝ) :=
  correction l x - oscillatory (r l) x
def offset (r : ℕ → FiniteRoots) (l : ℕ) := base/2 - (r l).mass/4
def shift := base/2 - (2*(Pdot 1).re)/4
def envelope (x : ℝ) := 1/20*exp (-(1/2)*x) + (|base|+2)*exp (-2*x)

theorem model_converges
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun l => (r l).total t) atTop (𝓝 (Moments.D (1/2+t)))) :
    Converges (model r) smooth := by
  refine ⟨fun l t ht => ⟨((correction_lap ht l).sub (oscillatory_lap ht (r l))).int,rfl⟩,
    fun t ht => ⟨(smooth_lap ht).int,rfl⟩,?_⟩
  intro n
  have e := odd_pos n
  have d := h (Odd n+1/2) (by linarith)
  rw [show 1/2+(Odd n+1/2) = Odd n+1 by ring] at d
  rw [(smooth_lap e).eq,← even_value e]
  apply (((correction_limit n).sub d).div_const _).congr
  intro l
  rw [sub_div]
  exact ((correction_lap e l).sub (oscillatory_lap e (r l))).eq.symm

theorem offset_converges
    (h : Tendsto (fun l => (r l).mass) atTop (𝓝 (2*(Pdot 1).re))) :
    Converges (fun l _ => offset r l) (fun _ => shift) := by
  refine ⟨fun l => valid_const _,valid_const _,fun n => ?_⟩
  simp_rw [(transform_const (odd_pos n) _).eq]
  exact ((h.div_const _).const_sub _).div_const _

theorem model_bound {l : ℕ} (hm : (r l).mass < 1/20) (hx : 0 ≤ x) :
    |model r l x - offset r l| ≤ envelope x := by
  rw [model,offset,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  apply (add_le_add (correction_bound l hx) (oscillatory_bound (r l) x)).trans
  have e := mul_le_mul_of_nonneg_right hm.le
    (show 0 ≤ exp (-(1/2)*x) + exp (-2*x) by positivity)
  unfold envelope
  linarith [exp_pos (-2*x)]

theorem smooth_bound (hx : 0 < x) : |smooth x - shift| ≤ envelope x := by
  obtain ⟨r,h,g,b⟩ := spectral_bound
  have q := (model_converges h).sub (offset_converges g)
  have p : Valid envelope := ((valid_exp (by norm_num : (0:ℝ) ≤ 1/2)).scale (1/20)).add
    ((valid_exp (by norm_num : (0:ℝ) ≤ 2)).scale (|base|+2))
  exact q.bounds (smooth_cont.sub continuous_const) p (by unfold envelope; fun_prop)
    (b.mono fun l h x hx => model_bound h hx) hx

end ElementaryRH.Laplace
