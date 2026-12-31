import ElementaryRH.RealKernel.Product
import ElementaryRH.Harmonic.Cutoff

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

structure Signal (f : ℝ → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ B

variable {f : ℝ → ℝ} {B K a b y s M : ℝ}

theorem Signal.nonneg (hf : Signal f B) : 0 ≤ B := (abs_nonneg _).trans (hf.bound 0)

def wave (f : ℝ → ℝ) (K a y x : ℝ) : ℂ := ↑(exp (a*K*x)) * ↑(f (y+K*x))
def packet (f : ℝ → ℝ) (K a y x : ℝ) : ℂ := ↑(hat x) * wave f K a y x
def Z (f : ℝ → ℝ) (K a y : ℝ) := 𝓕 (packet f K a y)

theorem packet_eq (f : ℝ → ℝ) (K a y x : ℝ) :
    packet f K a y x = tiltedHat (a*K) x * ↑(f (y+K*x)) := by
  rw [packet,wave,tiltedHat,← mul_assoc (↑(hat x):ℂ)]

theorem Signal.packet_int (hf : Signal f B) (K a y : ℝ) : Integrable (packet f K a y) := by
  simp_rw [funext (packet_eq f K a y)]
  apply (tiltedHat_int _).mul_bdd (c := B)
  · have h := hf.meas
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact Eventually.of_forall fun x => by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hf.bound _

theorem Signal.norm_packet (hf : Signal f B) (K a y x : ℝ) :
    ‖packet f K a y x‖ ≤ hat x * (exp |a*K| * B) := by
  rw [packet,wave,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (hat_le x).1, Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  rcases le_total 1 |x| with hx|hx
  · simp [hat_off hx]
  have h : a*K*x ≤ |a*K| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (exp_le_exp.mpr h) (hf.bound _) (abs_nonneg _)
    (exp_pos _).le) (hat_le _).1

theorem Signal.norm_Z (hf : Signal f B) (K a y ξ : ℝ) :
    ‖Z f K a y ξ‖ ≤ exp |a*K| * B := by
  rw [Z,ft_eq]
  refine (norm_integral_le_of_norm_le (hat_int.mul_const (exp |a*K| * B)) ?_).trans_eq ?_
  · exact Eventually.of_forall fun x => by rw [norm_mul,norm_phase,one_mul]; exact hf.norm_packet ..
  · rw [integral_mul_const,hat_mass,one_mul]

theorem Signal.tilt (hf : Signal f B) (hm : 0 ≤ M) (h : ∀ ξ, ‖Z f K b y ξ‖ ≤ M) (a ξ : ℝ) :
    ‖Z f K a y ξ‖ ≤ 20*exp (3*|(a-b)*K|)*M := by
  have e : packet f K a y = fun x => guardExp ((a-b)*K) x * packet f K b y x := by
    funext x
    rcases le_total 1 |x| with hx|hx
    · simp [packet,hat_off hx]
    rw [guardExp_eq _ (hx.trans (by norm_num)),packet,wave,packet,wave,
      mul_left_comm (↑(exp _) : ℂ) (↑(hat x)),← mul_assoc (↑(exp _) : ℂ) (↑(exp _)),
      ← Complex.ofReal_mul (exp _) (exp _),← exp_add,show (a-b)*K*x+b*K*x=a*K*x by ring]
  rw [Z,e]
  exact (guardExp_mult _).apply_real (hf.packet_int K b y) hm h ξ

def translatedPacket (f : ℝ → ℝ) (K a y s x : ℝ) := (hat (x-s):ℂ) * wave f K a y x

theorem translated_eq (f : ℝ → ℝ) (K a y s : ℝ) :
    translatedPacket f K a y s = fun x => ↑(exp (a*(K*s))) * packet f K a (y+K*s) (x-s) := by
  funext x
  rw [translatedPacket,packet,wave,wave,show y+K*s+K*(x-s) = y+K*x by ring,
      mul_left_comm (↑(exp _) : ℂ) (↑(hat _)),← mul_assoc (↑(exp _) : ℂ) (↑(exp _)),
      ← Complex.ofReal_mul (exp _) (exp _),← exp_add,show a*(K*s)+a*K*(x-s)=a*K*x by ring]

theorem Signal.translated_int (hf : Signal f B) (K a y s : ℝ) :
    Integrable (translatedPacket f K a y s) := by
  rw [translated_eq]
  exact ((hf.packet_int K a _).comp_sub_right _).const_mul _

theorem translated_ft (f : ℝ → ℝ) (K a y s ξ : ℝ) :
    𝓕 (translatedPacket f K a y s) ξ =
      ↑(exp (a*(K*s))) * (phase s ξ * Z f K a (y+K*s) ξ) := by
  rw [translated_eq,ft_mul_const,ft_shift,Z]

end ElementaryRH
