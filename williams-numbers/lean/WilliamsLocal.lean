import Mathlib

/-!
# Necessary conditions for Williams numbers

The factors are an arbitrary finite set of distinct odd primes. The proofs
below use the two Williams divisibilities as hypotheses. For the full
condition there is a separate parity proof by the common gcd.
-/

namespace Williams.Local

open Finset

structure Ordinary (s : Finset ℕ) (n : ℕ) : Prop where
  product : n = ∏ p ∈ s, p
  many : 1 < s.card
  prime : ∀ p ∈ s, Nat.Prime p
  odd : ∀ p ∈ s, Odd p
  minus : ∀ p ∈ s, p-1 ∣ n-1
  plus : ∀ p ∈ s, p+1 ∣ n+1

variable {s : Finset ℕ} {n m a : ℕ}

theorem even_const_product {f : ℕ → ℕ} (he : Even s.card)
    (hc : ∀ p ∈ s, f p ≡ a [MOD m]) (ha : a^2 ≡ 1 [MOD m]) :
    (∏ p ∈ s, f p) ≡ 1 [MOD m] := by
  have h := Nat.ModEq.prod (g := fun _ => a) hc
  rw [prod_const] at h
  obtain ⟨k, hk⟩ := he
  rw [hk, ← two_mul, pow_mul] at h
  exact h.trans (by simpa using ha.pow k)

theorem square_mod {p d : ℕ} (hp : 1 ≤ p) (hd : d ∣ p^2-1) :
    p^2 ≡ 1 [MOD d] := by
  apply Nat.ModEq.symm
  exact (Nat.modEq_iff_dvd' (by simpa using Nat.pow_le_pow_left hp 2)).mpr hd

theorem prod_neighbors {p : ℕ} (hp : 1 ≤ p) : (p-1)*(p+1) = p^2-1 := by
  have h := Nat.sub_add_cancel hp
  have hf : (p-1+1)^2 = (p-1)*(p-1+1+1)+1 := by ring
  rw [h] at hf
  omega

/-- If the full congruence holds, even length would make every p equal to
one modulo g, the gcd of p²-1. Then 2g would divide all p²-1. -/
theorem full_odd (hs : s.Nonempty) (hn : n = ∏ p ∈ s, p)
    (hgt : ∀ p ∈ s, 1 < p) (ho : ∀ p ∈ s, Odd p)
    (hf : ∀ p ∈ s, n ≡ p [MOD p^2-1]) : Odd s.card := by
  let g := s.gcd (fun p => p^2-1)
  have hd (p : ℕ) (hp : p ∈ s) : g ∣ p^2-1 := gcd_dvd hp
  have heq (p : ℕ) (hp : p ∈ s) : n ≡ p [MOD g] :=
    Nat.ModEq.of_dvd (hd p hp) (hf p hp)
  obtain ⟨p, hp⟩ := hs
  have hpp := hgt p hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hd p hp)
    (Nat.sub_pos_of_lt (by nlinarith))
  have hsq : n^2 ≡ 1 [MOD g] :=
    ((heq p hp).pow 2).trans (square_mod hpp.le (hd p hp))
  apply Nat.not_even_iff_odd.mp
  intro he
  have h1 : n ≡ 1 [MOD g] := by
    conv_lhs => rw [hn]
    exact even_const_product he (fun q hq => (heq q hq).symm) hsq
  have h2 : 2*g ∣ g := by
    apply Finset.dvd_gcd
    intro q hq
    have hq1 : g ∣ q-1 :=
      (Nat.modEq_iff_dvd' (hgt q hq).le).mp (h1.symm.trans (heq q hq))
    have hodd := Nat.odd_iff.mp (ho q hq)
    rw [← prod_neighbors (hgt q hq).le, Nat.mul_comm 2]
    exact Nat.mul_dvd_mul hq1 (by omega)
  have := Nat.le_of_dvd hg h2
  omega

theorem Ordinary.pos (h : Ordinary s n) : 0 < n := by
  rw [h.product]
  exact prod_pos (fun p hp => (h.prime p hp).pos)

theorem Ordinary.no_three (h : Ordinary s n) : ¬3 ∣ n := by
  obtain ⟨q, hq, hne⟩ := exists_mem_ne h.many 3
  have h3 : ¬3 ∣ q := by
    rw [Nat.dvd_prime (h.prime q hq)]
    omega
  have hq' := (h.prime q hq).two_le
  by_cases hqm : 3 ∣ q-1
  · have := hqm.trans (h.minus q hq)
    have := h.pos
    omega
  have := Dvd.dvd.trans (show 3 ∣ q+1 by omega) (h.plus q hq)
  omega

theorem Ordinary.mod_twelve (h : Ordinary s n) (p : ℕ) (hp : p ∈ s) :
    p ≡ n [MOD 12] := by
  have hn := h.pos
  have ho := Nat.odd_iff.mp (h.odd p hp)
  have h3 : ¬3 ∣ p := by
    intro hd
    apply h.no_three
    rw [h.product]
    exact hd.trans (dvd_prod_of_mem (fun t => t) hp)
  have hminus (d : ℕ) (hd : d ∣ p-1) : d ∣ n-1 := hd.trans (h.minus p hp)
  have hplus (d : ℕ) (hd : d ∣ p+1) : d ∣ n+1 := hd.trans (h.plus p hp)
  have hc3 : p%3 = n%3 := by
    clear ho
    have hp2 := (h.prime p hp).two_le
    by_cases hc : 3 ∣ p-1
    · have := hminus 3 hc
      omega
    have := hplus 3 (by omega)
    omega
  have hc4 : p%4 = n%4 := by
    by_cases hc : 4 ∣ p-1
    · have := hminus 4 hc
      omega
    have := hplus 4 (by omega)
    omega
  change p%12 = n%12
  omega

theorem Ordinary.even_mod_twelve (h : Ordinary s n) (he : Even s.card) :
    n%12 = 1 := by
  obtain ⟨p,hp,_⟩ := exists_mem_ne h.many 3
  have hc : p%12 = n%12 := h.mod_twelve p hp
  have ho := Nat.odd_iff.mp (h.odd p hp)
  have h3 := h.no_three
  have hsq : n^2 ≡ 1 [MOD 12] := by
    change n^2%12 = 1
    rw [Nat.pow_mod]
    have hr : n%12 = 1 ∨ n%12 = 5 ∨ n%12 = 7 ∨ n%12 = 11 := by omega
    rcases hr with hr|hr|hr|hr <;> rw [hr]
  have hg : n ≡ 1 [MOD 12] := by
    conv_lhs => rw [h.product]
    exact even_const_product he h.mod_twelve hsq
  exact hg

theorem Ordinary.even_mod_twenty_four (h : Ordinary s n) (he : Even s.card) :
    n%24 = 1 := by
  have hn := h.even_mod_twelve he
  by_cases h5 : n%8 = 5
  · have hc (p : ℕ) (hp : p ∈ s) : p ≡ 5 [MOD 8] := by
      have hh : p%12 = n%12 := h.mod_twelve p hp
      have hno : ¬8 ∣ p-1 := fun hd => by
        have := hd.trans (h.minus p hp)
        omega
      change p%8 = 5
      omega
    have : n%8 = 1 := by
      rw [h.product]
      exact even_const_product he hc (by decide)
    omega
  omega

theorem Ordinary.five_mem (h : Ordinary s n) (hd : 5 ∣ n) : 5 ∈ s := by
  rw [h.product] at hd
  obtain ⟨p, hp, h5⟩ := ((show Nat.Prime 5 by decide).prime.dvd_finsetProd_iff
    (fun p => p)).mp hd
  have heq : 5 = p := ((Nat.dvd_prime (h.prime p hp)).mp h5).resolve_left (by decide)
  exact heq.symm ▸ hp

theorem Ordinary.nonsquare_factors (h : Ordinary s n)
    (hbad : ¬(n%5 = 1 ∨ n%5 = 4)) (p : ℕ) (hp : p ∈ s) (hp5 : p ≠ 5) :
    p^2 ≡ 4 [MOD 5] := by
  have hp2 := (h.prime p hp).two_le
  have hn := h.pos
  have hzero : ¬5 ∣ p := by rw [Nat.dvd_prime (h.prime p hp)]; omega
  have h1 : ¬5 ∣ p-1 := fun hd => by
    have := hd.trans (h.minus p hp)
    omega
  have h4 : ¬5 ∣ p+1 := fun hd => by
    have := hd.trans (h.plus p hp)
    omega
  have hc : p%5=2 ∨ p%5=3 := by omega
  change p^2%5 = 4
  rw [Nat.pow_mod]
  rcases hc with hc|hc <;> rw [hc]

theorem pairs_of_nonsquares {t : Finset ℕ} (he : Even t.card)
    (hsq : ∀ p ∈ t, p^2 ≡ 4 [MOD 5]) :
    (∏ p ∈ t, p)%5 = 1 ∨ (∏ p ∈ t, p)%5 = 4 := by
  have hc : (∏ p ∈ t, p^2) ≡ 1 [MOD 5] :=
    even_const_product he hsq (by decide)
  rw [prod_pow] at hc
  generalize (∏ p ∈ t, p) = r at *
  change r^2%5 = 1 at hc
  rw [Nat.pow_mod] at hc
  have hl := Nat.mod_lt r (by decide : 0 < 5)
  generalize r % 5 = z at hl hc ⊢
  interval_cases z <;> first | contradiction | decide

/-- The restrictions for every ordinary Williams number of even length. -/
theorem Ordinary.even_conditions (h : Ordinary s n) (he : Even s.card) :
    n%24 = 1 ∧ (n%5 = 1 ∨ n%5 = 4) := by
  refine ⟨h.even_mod_twenty_four he, ?_⟩
  by_contra hbad
  have h5 : 5 ∉ s := by
    intro hp
    have hc : 5%12 = n%12 := h.mod_twelve 5 hp
    rw [h.even_mod_twelve he] at hc
    contradiction
  apply hbad
  rw [h.product]
  exact pairs_of_nonsquares he fun p hp =>
    h.nonsquare_factors hbad p hp (fun heq => h5 (heq ▸ hp))

/-- The additional cofactor condition when 5 is prescribed. -/
theorem Ordinary.five_cofactor (h : Ordinary s n) (hd : 5 ∣ n) :
    (n/5)%5 = 1 ∨ (n/5)%5 = 4 := by
  have h5 := h.five_mem hd
  have hne : ¬ Even s.card := by
    intro he
    have := (h.even_conditions he).2
    omega
  have hev : Even (s.erase 5).card := by
    rw [card_erase_of_mem h5, Nat.even_iff]
    rw [Nat.even_iff] at hne
    omega
  have heq : n / 5 = ∏ p ∈ s.erase 5, p := by
    rw [h.product, ← prod_erase_mul _ _ h5, Nat.mul_div_cancel _ (by decide : 0<5)]
  rw [heq]
  apply pairs_of_nonsquares hev
  intro p hp
  exact h.nonsquare_factors (by omega) p (mem_erase.mp hp).2 (mem_erase.mp hp).1

/-- The even-length obstruction if all factors are in one prescribed class. -/
theorem Ordinary.even_common (h : Ordinary s n) (he : Even s.card)
    (ha : ∀ p ∈ s, p ≡ a [MOD m]) : Nat.gcd (a+1) m ∣ 2 := by
  let d := Nat.gcd (a+1) m
  have hc (p : ℕ) (hp : p ∈ s) : p ≡ a [MOD d] :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) (ha p hp)
  have hd : d ∣ a+1 := Nat.gcd_dvd_left _ _
  obtain ⟨p, hp, _⟩ := exists_mem_ne h.many 0
  have hplus : d ∣ p+1 := Nat.modEq_zero_iff_dvd.mp
    (((hc p hp).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hp1 := (h.prime p hp).one_lt
  have hsq : a^2 ≡ 1 [MOD d] := by
    refine ((hc p hp).pow 2).symm.trans (square_mod hp1.le ?_)
    rw [← prod_neighbors hp1.le]
    exact dvd_mul_of_dvd_right hplus _
  have hn : n ≡ 1 [MOD d] := by
    rw [h.product]
    exact even_const_product he hc hsq
  have hzero : n+1 ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (hplus.trans (h.plus p hp))
  exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right 1).symm.trans hzero)

end Williams.Local
