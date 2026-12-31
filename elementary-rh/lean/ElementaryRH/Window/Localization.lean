import ElementaryRH.Window.Packet

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Finset

variable {f : ℝ → ℝ} {B K a b y s M : ℝ}

def NearBound (f : ℝ → ℝ) (K a y M : ℝ) : Prop :=
  ∀ h, |h| ≤ 2*K → ∀ ξ, exp (a*h) * ‖Z f K a (y+h) ξ‖ ≤ M

theorem Signal.localize (hf : Signal f B) (hk : 0 < K) (hm : 0 ≤ M)
    (hb : NearBound f K a y M) {g : ℝ → ℂ} {C : ℝ} (hg : Multiplier g C)
    (hs : ∀ x, 2 ≤ |x| → g x = 0) (ξ : ℝ) :
    ‖𝓕 (fun x => g x * wave f K a y x) ξ‖ ≤ C * (5*M) := by
  let p := translatedPacket f K a y
  have hp : Integrable (fun x => ∑ i ∈ offsets, p i x) :=
    integrable_finsetSum _ fun i _ => hf.translated_int ..
  have h (t : ℝ) : ‖𝓕 (fun x => ∑ i ∈ offsets, p i x) t‖ ≤ 5*M := by
    rw [ft_eq]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum offsets (f:=fun i x => phase x t * p i x)
      (fun i _ => phase_int (hf.translated_int ..) _)]
    refine (norm_sum_le_of_le offsets (n:=fun _ => M) ?_).trans_eq ?_
    · intro i hi
      rw [← ft_eq,translated_ft,norm_mul,norm_mul,norm_phase,one_mul,
        Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
      apply hb
      rw [abs_mul,abs_of_pos hk,mul_comm K]
      exact mul_le_mul_of_nonneg_right (mem_offsets hi) hk.le
    · simp [offsets_card]
  have e : (fun x => g x * wave f K a y x) = fun x => g x * ∑ i ∈ offsets, p i x := by
    funext x
    rcases le_total 2 |x| with hx|hx
    · simp [hs x hx]
    simp only [p,translatedPacket,← sum_mul,← Complex.ofReal_sum,hat_partition hx,
      Complex.ofReal_one,one_mul]
  rw [e]
  exact hg.apply_real hp (by positivity) h ξ

def ShiftCost (η ε : ℝ) : Prop :=
  0 < η ∧ η ≤ 1 ∧ ∀ s : ℝ, |s| ≤ η →
    Multiplier (fun x => (hat (x-s):ℂ) - ↑(hat x)) ε

theorem shiftCost {ε : ℝ} (he : 0 < ε) : ∃ η, ShiftCost η ε := by
  obtain ⟨η,hη,h⟩ := hat_mult.small_shift he
  exact ⟨min η 1,lt_min hη one_pos,min_le_right ..,fun s hs => h s (hs.trans (min_le_left ..))⟩

theorem Signal.recenter (hf : Signal f B) (hk : 0 < K) (hm : 0 ≤ M)
    (hb : NearBound f K a y M) {η ε : ℝ} (he : ShiftCost η ε)
    {h : ℝ} (hh : |h| ≤ η*K) (ξ : ℝ) :
    ‖(exp (a*h):ℂ) * (phase (h/K) ξ * Z f K a (y+h) ξ) - Z f K a y ξ‖ ≤ ε * (5*M) := by
  have hs : |h/K| ≤ η := by rw [abs_div,abs_of_pos hk]; exact (div_le_iff₀ hk).mpr hh
  have off (x : ℝ) (hx : 2 ≤ |x|) : (hat (x-h/K):ℂ) - ↑(hat x) = 0 := by
    have d := abs_sub_abs_le_abs_sub x (h/K)
    rw [hat_off (show 1 ≤ |x-h/K| by linarith [he.2.1]),
      hat_off (show 1 ≤ |x| by linarith),sub_self]
  have H := hf.localize hk hm hb (he.2.2 _ hs) off ξ
  have e : (fun x => ((hat (x-h/K):ℂ)-↑(hat x))*wave f K a y x) =
      fun x => translatedPacket f K a y (h/K) x - packet f K a y x :=
    funext fun _ => sub_mul ..
  rw [e,ft_sub (hf.translated_int ..) (hf.packet_int ..),translated_ft,
    mul_div_cancel₀ h hk.ne'] at H
  exact H

theorem Signal.recenter_norm (hf : Signal f B) (hk : 0 < K) (hm : 0 ≤ M)
    (hb : NearBound f K a y M) {η ε : ℝ} (he : ShiftCost η ε)
    {h : ℝ} (hh : |h| ≤ η*K) (ξ : ℝ) :
    |exp (a*h) * ‖Z f K a (y+h) ξ‖ - ‖Z f K a y ξ‖| ≤ ε * (5*M) := by
  have hh' := (abs_norm_sub_norm_le _ _).trans (hf.recenter hk hm hb he hh ξ)
  rwa [norm_mul,norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le] at hh'

end ElementaryRH
