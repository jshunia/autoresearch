import ElementaryRH.Mixture.Grid

noncomputable section
open Finset Real Disk.Binary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes (dLog)
open scoped Classical ArithmeticFunction

namespace ElementaryRH

def pick (J t : ℕ) (W : ℝ → ℝ) (y : ℝ) (p : Nat.Primes) : ℝ :=
  ∑ i, ∑ a, if hit J t y p i a then prob J t W i a else 0

def entry (J t : ℕ) (y : ℝ) (i : Fin (C J t)) (a : Fin (2*t)) : ℝ :=
  ∑ p ∈ primes J t, if hit J t y p i a then dLog p else 0

def average (J t : ℕ) (W : ℝ → ℝ) (y : ℝ) :=
  Choices.mean (prob J t W) (entry J t y)

def maxEntry (J t : ℕ) : ℝ := log (U J t) * ((b t:ℝ)^2 / X J t)

variable {J t : ℕ} {W : ℝ → ℝ} {S L y : ℝ} {p : Nat.Primes}

theorem score_D (hy : |log (X J t)-y| ≤ log (b t)) (x : Fin (C J t) → Fin (2*t)) :
    Choices.score (entry J t y) x = D (shifts J t x) y := by
  rw [D_eq _ (shifts_valid J t x) hy, ← cell_sum, Choices.score]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  rw [hit_iff, cellHit, shift, shifts]
  congr 1

theorem average_eq (J t : ℕ) (W : ℝ → ℝ) (y : ℝ) :
    average J t W y = ∑ p ∈ primes J t, pick J t W y p * dLog p := by
  unfold average Choices.mean Choices.avg entry pick
  simp_rw [mul_sum,sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pick_at {i : Fin (C J t)} {a : Fin (2*t)} (h : hit J t y p i a) :
    pick J t W y p = prob J t W i a := by
  rw [pick, Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single a]
    · exact ite_eq_left h
    · exact fun k hk => ite_eq_right fun e => hk (hit_unique e h).2
  · exact fun k hk => sum_eq_zero fun d _ => ite_eq_right fun e => hk (hit_unique e h).1

theorem pick_estimate (g : GridWeight S L W) (ht : S+c ≤ log (b t)) (y : ℝ) (p : Nat.Primes) :
    (0 ≤ pick J t W y p ∧ pick J t W y p ≤ 1) ∧
    |pick J t W y p - W (log p.val-y)| ≤ L / C J t ∧
    (log (b t) < |log p.val-y| → pick J t W y p = 0 ∧ W (log p.val-y) = 0) := by
  by_cases h : ∃ i a, hit J t y p i a
  · obtain ⟨i,a,ha⟩ := h
    rw [pick_at ha]
    refine ⟨g.bounded _, ?_,fun he => False.elim ((not_lt.mpr (hit_log ha)) he)⟩
    refine (g.lip _ _).trans ?_
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ g.lip_nonneg
    rw [abs_of_neg (sub_neg.mpr ha.1)]
    linarith [(log_width i).2,ha.2]
  · have zero : pick J t W y p = 0 := sum_eq_zero fun i _ =>
      sum_eq_zero fun a _ => ite_eq_right fun e => h ⟨i,a,e⟩
    have h' := le_of_not_gt (mt (hit_exists (p:=p) (y:=y) (t:=t) J) h)
    rw [zero, g.vanishes _ (by linarith [c_pos])]
    simp [div_nonneg g.lip_nonneg (Nat.cast_nonneg (C J t))]

theorem dLog_split (p : Nat.Primes) : dLog p = weight p.val - weight p.val * (1 / p.val) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [dLog, weight, ArithmeticFunction.vonMangoldt_apply_prime p.property]
  field_simp

theorem dLog_bounds (p : Nat.Primes) : 0 ≤ dLog p ∧ dLog p ≤ weight p.val := by
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
  rw [dLog_split]
  have h := weight_nonneg p.val
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right h (one_div_le_one_div_of_le zero_lt_one hp |>.trans
    (by norm_num))),sub_le_self _ (mul_nonneg h (by positivity))⟩

theorem mem_primes {p : Nat.Primes} : p ∈ primes J t ↔ p.val ≤ U J t := by
  erw [primes, mem_subtype, mem_range, Nat.lt_succ_iff]

theorem maxEntry_nonneg (J t : ℕ) : 0 ≤ maxEntry J t :=
  mul_nonneg (log_natCast_nonneg _) (by positivity)

theorem weight_le {n : ℕ} (hn : 0 < n) (hy : |log (X J t)-y| ≤ log (b t))
    (hw : |log n-y| ≤ log (b t)) : weight n ≤ maxEntry J t := by
  obtain ⟨h,hu⟩ := exp_window hn hy hw
  rw [weight, div_eq_mul_one_div]
  exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast hn) (by exact_mod_cast h))) hu
    (by positivity) (log_natCast_nonneg _)

theorem entry_bounds (hy : |log (X J t)-y| ≤ log (b t)) (i : Fin (C J t)) (a : Fin (2*t)) :
    0 ≤ entry J t y i a ∧ entry J t y i a ≤ maxEntry J t := by
  refine ⟨sum_nonneg fun p _ => ite_nonneg (dLog_bounds p).1 le_rfl,?_⟩
  by_cases h : ∃ p ∈ primes J t, hit J t y p i a
  · obtain ⟨p,hp,hitp⟩ := h
    unfold entry
    rw [sum_eq_single_of_mem p hp,ite_eq_left hitp]
    · exact (dLog_bounds p).2.trans (weight_le p.property.pos hy (hit_log hitp))
    · exact fun q _ hq => ite_eq_right fun e => hq (hit_same_prime hy e hitp)
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) (maxEntry_nonneg J t)
    exact fun p hp => ite_eq_right fun e => h ⟨p,hp,e⟩

end ElementaryRH
