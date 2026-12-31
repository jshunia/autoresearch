import RH.Digits.Parameters.OneParameters
import ElementaryRH.PrimeTests.BinaryMeasure

namespace ElementaryRH

theorem threshold_iff (J t : ℕ) :
    UniformDigits.OneParameters.threshold J ≤ t ↔ 200 ≤ t ∧ J ≤ 2^(t/16) := by
  rw [UniformDigits.OneParameters.threshold, max_le_iff,
    ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

end ElementaryRH
