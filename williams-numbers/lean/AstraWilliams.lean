import Mathlib

namespace AstraShunia

/-- At one factor of a Williams number choose s = 1 or -1 with p = s mod 4.
    Then k = (n-s)/(p-s) is integral. The two Williams divisibilities
    give the full product exactly when k is odd. -/
theorem williams_quotient {n p s k : ℤ} (hs : s ^ 2 = 1) (hp : p ≠ s)
    (hm : 4 ∣ p - s) (hk : n - s = (p - s) * k) (hc : p + s ∣ n + s) :
    (p ^ 2 - 1 ∣ n - p) ↔ Odd k := by
  obtain ⟨u, hu⟩ := hm
  let b := 2 * u + s
  have hb : p + s = 2 * b := by dsimp [b]; linarith
  have hprod : p ^ 2 - 1 = (p - s) * (2 * b) := by
    rw [← hb]
    linear_combination hs
  rw [hprod]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨b * w, ?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hp)
    linear_combination hw - hk
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv⟩ := hc
    have hdiff : n - p = 2 * (p - s) * j := by
      linear_combination hk + (p - s) * hj
    have hcancel : (p - s) * j = b * (v - 1) := by
      rw [hb] at hv
      linarith [hdiff, hb]
    have hbez : b * (b - 4 * u) + (p - s) * u = 1 := by
      dsimp [b]
      linear_combination hs + u * hu
    have hjb : j = b * ((b - 4 * u) * j + u * (v - 1)) := by
      linear_combination u * hcancel - j * hbez
    refine ⟨(b - 4 * u) * j + u * (v - 1), ?_⟩
    linear_combination hdiff + 2 * (p - s) * hjb

end AstraShunia
