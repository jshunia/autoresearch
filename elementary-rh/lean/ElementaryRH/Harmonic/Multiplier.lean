import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology

namespace ElementaryRH

def phase (x ξ : ℝ) := Complex.exp (↑(-2*π*x*ξ) * Complex.I)

@[simp] theorem norm_phase (x ξ : ℝ) : ‖phase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero (x : ℝ) : phase x 0 = 1 := by simp [phase]

theorem phase_add (x s ξ : ℝ) : phase (x+s) ξ = phase x ξ * phase s ξ := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_sub (x s ξ : ℝ) : phase (x-s) ξ = phase x ξ * phase (-s) ξ := by
  rw [sub_eq_add_neg, phase_add]

theorem phase_pair (x ξ t : ℝ) : phase x ξ * phase t (-x) = phase x (ξ-t) := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem ft_eq (f : ℝ → ℂ) (ξ : ℝ) : 𝓕 f ξ = ∫ x, phase x ξ * f x := by
  rw [fourier_real_eq_integral_exp_smul]
  rfl

variable {f g : ℝ → ℂ} {C M : ℝ}

theorem ft_cont (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem phase_int (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x => phase x ξ * f x) := by
  exact hf.bdd_mul (c := 1) (by unfold phase; fun_prop)
    (Eventually.of_forall fun x => (norm_phase _ _).le)

theorem ft_shift (f : ℝ → ℂ) (s ξ : ℝ) :
    𝓕 (fun x => f (x-s)) ξ = phase s ξ * 𝓕 f ξ := by
  rw [ft_eq,ft_eq,← integral_add_right_eq_self (fun x => phase x ξ * f (x-s)) s,
    ← integral_const_mul]
  simp_rw [add_sub_cancel_right,phase_add]
  congr 1
  ext1
  ring

theorem ft_add (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x => f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp_rw [ft_eq,mul_add]
  exact integral_add (phase_int hf _) (phase_int hg _)

theorem ft_sub (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp_rw [ft_eq,mul_sub]
  exact integral_sub (phase_int hf _) (phase_int hg _)

theorem ft_mul_const (a : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun x => a * f x) ξ = a * 𝓕 f ξ := by
  simp_rw [ft_eq, mul_left_comm (phase _ _) a, integral_const_mul]

open scoped Convolution in
theorem ft_convolution (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ = 𝓕 f ξ * 𝓕 g ξ := by
  let u (x : ℝ) := phase x ξ * f x
  let v (x : ℝ) := phase x ξ * g x
  have e (x : ℝ) :
      phase x ξ * (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x =
      (u ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x := by
    rw [convolution_def,convolution_def,← integral_const_mul]
    congr 1
    funext t
    unfold u v
    have eq : phase t ξ * phase (x-t) ξ = phase x ξ := by rw [← phase_add,add_sub_cancel]
    rw [ContinuousLinearMap.mul_apply',ContinuousLinearMap.mul_apply',← eq]
    ring
  rw [ft_eq,ft_eq,ft_eq]
  simp_rw [e]
  exact integral_convolution (ContinuousLinearMap.mul ℂ ℂ) (show Integrable u from phase_int hf _)
    (show Integrable v from phase_int hg _)

structure Multiplier (g : ℝ → ℂ) (C : ℝ) : Prop where
  cont : Continuous g
  int : Integrable g
  fourier : Integrable (𝓕 g)
  bound : (∫ t, ‖𝓕 g t‖) ≤ C

theorem Multiplier.mono {D : ℝ} (hg : Multiplier g C) (h : C ≤ D) : Multiplier g D :=
  ⟨hg.cont,hg.int,hg.fourier,hg.bound.trans h⟩

theorem Multiplier.shift (hg : Multiplier g C) (s : ℝ) :
    Multiplier (fun x => g (x-s)) C := by
  have hc : Continuous (fun x => g (x-s)) := hg.cont.comp (continuous_id.sub continuous_const)
  have he (t : ℝ) : ‖𝓕 (fun x => g (x-s)) t‖ = ‖𝓕 g t‖ := by rw [ft_shift,norm_mul,norm_phase,one_mul]
  refine ⟨hc,hg.int.comp_sub_right _,
    hg.fourier.norm.mono' (ft_cont (hg.int.comp_sub_right _)).aestronglyMeasurable
      (Eventually.of_forall fun t => (he t).le),?_⟩
  simp_rw [he]
  exact hg.bound

theorem Multiplier.mul_const (hg : Multiplier g C) (a : ℂ) :
    Multiplier (fun x => a*g x) (‖a‖ * C) := by
  have he (t : ℝ) : ‖𝓕 (fun x => a*g x) t‖ = ‖a‖ * ‖𝓕 g t‖ := by rw [ft_mul_const,norm_mul]
  refine ⟨continuous_const.mul hg.cont, hg.int.const_mul _,
    (hg.fourier.norm.const_mul ‖a‖).mono' (ft_cont (hg.int.const_mul _)).aestronglyMeasurable
      (Eventually.of_forall fun t => (he t).le),?_⟩
  simp_rw [he,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hg.bound (norm_nonneg _)

theorem Multiplier.add {D : ℝ} (hf : Multiplier f C) (hg : Multiplier g D) :
    Multiplier (fun x => f x+g x) (C+D) := by
  have hf' : Integrable (fun x => f x + g x) := hf.int.add hg.int
  have hi : Integrable (𝓕 (fun x => f x + g x)) := by
    rw [show 𝓕 (fun x => f x + g x) = fun ξ => 𝓕 f ξ + 𝓕 g ξ from funext (ft_add hf.int hg.int)]
    exact hf.fourier.add hg.fourier
  refine ⟨hf.cont.add hg.cont,hf',hi,?_⟩
  refine (integral_mono hi.norm (hf.fourier.norm.add hg.fourier.norm) ?_).trans ?_
  · intro t
    simp only [ft_add hf.int hg.int,Pi.add_apply]
    exact norm_add_le _ _
  · rw [integral_add' hf.fourier.norm hg.fourier.norm]
    exact add_le_add hf.bound hg.bound

theorem Multiplier.small_shift (hg : Multiplier g C) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, |s| ≤ η →
    Multiplier (fun x => g (x-s)-g x) ε := by
  let d (s x : ℝ) := g (x-s) - g x
  have di (s : ℝ) : Integrable (d s) := (hg.int.comp_sub_right s).sub hg.int
  have eq (s t : ℝ) : 𝓕 (d s) t = phase s t * 𝓕 g t - 𝓕 g t := by
    unfold d
    rw [ft_sub (hg.int.comp_sub_right s) hg.int,ft_shift]
  have bd (s t : ℝ) : ‖𝓕 (d s) t‖ ≤ 2 * ‖𝓕 g t‖ := by
    rw [eq, two_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_phase,one_mul]
  have ft (s : ℝ) : Integrable (𝓕 (d s)) :=
    (hg.fourier.norm.const_mul 2).mono' (ft_cont (di s)).aestronglyMeasurable
      (Eventually.of_forall (bd s))
  have lim : Tendsto (fun s => ∫ t, ‖𝓕 (d s) t‖) (𝓝 0) (𝓝 0) := by
    have h : (∫ _t : ℝ, (0:ℝ)) = 0 := integral_zero _ _
    conv_rhs => rw [← h]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ‖𝓕 g t‖)
    · exact Eventually.of_forall fun s => (ft s).norm.aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bd s t
    · exact hg.fourier.norm.const_mul 2
    · refine Eventually.of_forall fun t => ?_
      simp_rw [eq]
      have hc : Continuous (fun s => ‖phase s t * 𝓕 g t - 𝓕 g t‖) := by unfold phase; fun_prop
      simpa [phase] using hc.tendsto 0
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (lim.eventually_lt_const hε)
  refine ⟨δ/2,by positivity,fun s hs => ⟨((hg.shift s).cont.sub hg.cont), di s, ft s,?_⟩⟩
  exact (h (y:=s) (by rw [Real.dist_eq,sub_zero]; linarith)).le

end ElementaryRH
