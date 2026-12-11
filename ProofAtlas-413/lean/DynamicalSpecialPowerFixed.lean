import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Aesop

namespace ProofGraph.DynamicalSpecial

set_option maxHeartbeats 200000
macro "auto_prove" : tactic =>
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
    | (apply_rules [deriv_pow, pow_succ]; done)
    | (grind [deriv_pow, pow_succ]; done)
    | ((try simp_all [deriv_pow, pow_succ]); grind; done)
    | (simp_all [deriv_pow, pow_succ]; done)
    | ((try simp_all [deriv_pow, pow_succ]); omega; done)
    | (decide +kernel; done))

attribute [local simp] mul_eq_right₀

theorem multiplier_at_nonzero_fixed_point_of_power (k : ℕ) (z : ℂ) (hz : z ≠ 0) (hfix : z ^ (k + 1) = z) :
    deriv (fun w : ℂ => w ^ (k + 1)) z = ((k + 1 : ℕ) : ℂ) := by
  auto_prove

end ProofGraph.DynamicalSpecial
