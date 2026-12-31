import ElementaryRH.PrimeTests.Parameters
import ElementaryRH.Shunia.Carry
import ElementaryRH.Mixture.Choices

noncomputable section
open Finset Real Disk.Binary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes (dLog)
open scoped Classical

namespace ElementaryRH

def shift {t : ℕ} (a : Fin (2*t)) : ℤ := (a.val:ℤ) - t
def sample (W : ℝ → ℝ) (y : ℝ) := ∑ᶠ n : ℕ, weight n * W (log n - y)

structure GridWeight (S L : ℝ) (W : ℝ → ℝ) : Prop where
  radius : 0 ≤ S
  lip_nonneg : 0 ≤ L
  bounded : ∀ v, 0 ≤ W v ∧ W v ≤ 1
  vanishes : ∀ v, S < |v| → W v = 0
  lip : ∀ u v, |W u - W v| ≤ L * |u-v|
  partition : ∀ t : ℕ, S+c ≤ t*c → ∀ v ∈ Set.Icc 0 c,
    ∑ a : Fin (2*t), W (v + (shift a:ℝ)*c) = 1

variable {J t : ℕ}

theorem shift_range (a : Fin (2*t)) : -(t:ℤ) ≤ shift a ∧ shift a < t := by
  unfold shift
  have := a.isLt
  omega

theorem shift_inj : Function.Injective (shift (t:=t)) := by
  intro a b h
  apply Fin.ext
  unfold shift at h
  omega

theorem log_b (t : ℕ) : log (b t) = t*c := by
  rw [b,Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem log_X (J t : ℕ) : log (X J t) = (2*(J:ℝ)+100)*log (b t) := by
  have hb : (0:ℝ) < b t := by exact_mod_cast b_pos t
  rw [X,m,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  ring

theorem log_U (J t : ℕ) : log (U J t) = log (X J t) + 2*log (b t) := by
  have hb : (0:ℝ) < b t := by exact_mod_cast b_pos t
  have hx : (0:ℝ) < X J t := by exact_mod_cast X_pos J t
  rw [U,Nat.cast_mul,Nat.cast_pow,log_mul hx.ne' (by positivity),log_pow,Nat.cast_ofNat]

theorem T_log (J t : ℕ) : T J t = log (X J t) := by rw [T,X_cast]

theorem log_width (i : Fin (C J t)) :
    log (z J t i.val) ≤ log (z J t (i.val+1)) ∧
    log (z J t (i.val+1)) - log (z J t i.val) ≤ 1 / C J t := by
  have hc : (0:ℝ) < C J t := by exact_mod_cast C_pos J t
  have hz := z_pos J t i.val
  have hi : 1 ≤ z J t i.val := le_add_of_nonneg_right (by positivity)
  have e : z J t (i.val+1) = z J t i.val + 1 / C J t := by
    unfold z
    rw [Nat.cast_add_one,add_div,add_assoc]
  rw [e]
  have hh : 0 < 1 / (C J t:ℝ) := by positivity
  refine ⟨log_le_log hz (le_add_of_nonneg_right hh.le),?_⟩
  rw [← log_div (by positivity) hz.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_div, div_self hz.ne',add_sub_cancel_left]
  exact div_le_self hh.le hi

def prob (J t : ℕ) (W : ℝ → ℝ) (i : Fin (C J t)) (a : Fin (2*t)) :=
  W (log (z J t i.val) + (shift a:ℝ)*c)

theorem prob_sum {W : ℝ → ℝ} {S L : ℝ} (g : GridWeight S L W)
    (ht : S+c ≤ log (b t)) (i : Fin (C J t)) : ∑ a, prob J t W i a = 1 :=
  g.partition t (by rwa [← log_b]) _
    ⟨(log_z_bounds J t i).1, (log_width i).1.trans (log_z_bounds J t i).2⟩

def hit (J t : ℕ) (y : ℝ) (p : Nat.Primes) (i : Fin (C J t)) (a : Fin (2*t)) : Prop :=
  log (z J t i.val) + (shift a:ℝ)*c < log p.val - y ∧
  log p.val - y ≤ log (z J t (i.val+1)) + (shift a:ℝ)*c

theorem hit_iff (y : ℝ) (p : Nat.Primes) (i : Fin (C J t)) (a : Fin (2*t)) :
    hit J t y p i a ↔ cellHit J t i (shift a) (log (X J t)-y) p := by
  rw [cellHit, T_log, sub_add_sub_cancel]
  rfl

variable {y : ℝ} {p q : Nat.Primes} {i k : Fin (C J t)} {a d : Fin (2*t)}

theorem hit_unique (hi : hit J t y p i a) (hk : hit J t y p k d) : i = k ∧ a = d := by
  obtain ⟨r,s⟩ := cellHit_unique J t i _ k _ _ p ((hit_iff ..).mp hi) ((hit_iff ..).mp hk)
  exact ⟨r,shift_inj s⟩

theorem hit_exists (J : ℕ) (ht : |log p.val - y| < log (b t)) :
    ∃ i a, hit J t y p i a := by
  obtain ⟨i,j,h1,h2⟩ := cell_cover J t (log p.val-y)
  rw [log_b] at ht
  have h0 := c_pos
  obtain ⟨hl,hu⟩ := log_z_bounds J t i
  have hj : -(t:ℤ) ≤ j ∧ j < t := by
    have lt : (j:ℝ)*c < (t:ℝ)*c := by unfold c at *; linarith [(abs_lt.mp ht).2]
    have gt : -(t:ℝ)*c < ((j:ℝ)+1)*c := by unfold c at *; linarith [(abs_lt.mp ht).1]
    have he : -(t:ℤ) < j+1 := by exact_mod_cast (mul_lt_mul_iff_left₀ h0).mp gt
    have he' : j < t := by exact_mod_cast (mul_lt_mul_iff_left₀ h0).mp lt
    omega
  let a : Fin (2*t) := ⟨(j+t).toNat, by omega⟩
  have e : shift a = j := by unfold shift a; simp; omega
  exact ⟨i, a, by rw [hit,e]; exact ⟨h1,h2⟩⟩

theorem hit_log (h : hit J t y p i a) : |log p.val - y| ≤ log (b t) := by
  have l : -(t:ℝ) ≤ (shift a:ℝ) := by exact_mod_cast (shift_range a).1
  have u : (shift a:ℝ)+1 ≤ t := by exact_mod_cast (show shift a + 1 ≤ (t:ℤ) by
    have := (shift_range a).2; omega)
  rw [log_b,abs_le]
  obtain ⟨h1,h2⟩ := h
  obtain ⟨lo,hi⟩ := log_z_bounds J t i
  change log _ ≤ c at hi
  constructor
  · linarith [mul_le_mul_of_nonneg_right l c_pos.le]
  · linarith [mul_le_mul_of_nonneg_right u c_pos.le]

theorem exp_window {n : ℕ} (hn : 0 < n)
    (hy : |log (X J t)-y| ≤ log (b t)) (hn' : |log n-y| ≤ log (b t)) :
    n ≤ U J t ∧ 1 / (n:ℝ) ≤ (b t:ℝ)^2 / X J t := by
  have hu : (0:ℝ) < U J t := by exact_mod_cast U_pos J t
  have hb : (0:ℝ) < b t := by exact_mod_cast b_pos t
  have hx : (0:ℝ) < X J t := by exact_mod_cast X_pos J t
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨l,r⟩ := abs_le.mp hy
  obtain ⟨a,b'⟩ := abs_le.mp hn'
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← log_le_log_iff hp hu, log_U]
    linarith
  · rw [div_le_div_iff₀ hp hx,one_mul,← log_le_log_iff hx (by positivity),
      log_mul (by positivity) hp.ne',log_pow,Nat.cast_ofNat]
    linarith

theorem U_lt_C (J : ℕ) (ht : 0 < t) : U J t < C J t := by
  have hb : 1 < b t := one_lt_pow₀ (by decide : (1:ℕ) < 2) ht.ne'
  exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hb (by decide : 2 < 4)) (X_pos J t)

theorem hit_interval (h : hit J t y p i a) :
    z J t i.val * exp ((shift a:ℝ)*c + y) < p.val ∧
    (p.val:ℝ) ≤ z J t (i.val+1) * exp ((shift a:ℝ)*c + y) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have he := exp_pos ((shift a:ℝ)*c+y)
  rw [← log_lt_log_iff (mul_pos (z_pos ..) he) hp, ← log_le_log_iff hp (mul_pos (z_pos ..) he),
    log_mul (z_pos ..).ne' he.ne', log_mul (z_pos ..).ne' he.ne', log_exp]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem hit_same_prime (hy : |log (X J t)-y| ≤ log (b t))
    (h : hit J t y p i a) (h' : hit J t y q i a) : p = q := by
  have near : ∀ r s : Nat.Primes, hit J t y r i a → hit J t y s i a → r.val ≤ s.val := by
    intro r s hr hs
    have hr' := (hit_interval hr).2
    have hs' := (hit_interval hs).1
    let w := exp ((shift a:ℝ)*c+y)
    have hw : 0 < w := exp_pos _
    have hp : w < (s.val:ℝ) :=
      (le_mul_of_one_le_left hw.le (show 1 ≤ z J t i.val from
        le_add_of_nonneg_right (by positivity))).trans_lt hs'
    have hsU := (exp_window s.property.pos hy (hit_log hs)).1
    have ht : 0 < t := by have := a.isLt; omega
    have hc : (0:ℝ) < C J t := by exact_mod_cast C_pos J t
    have lt : w < (C J t:ℝ) := hp.trans (by exact_mod_cast hsU.trans_lt (U_lt_C J ht))
    have e : z J t (i.val+1) = z J t i.val + 1 / C J t := by
      unfold z
      rw [Nat.cast_add_one,add_div,add_assoc]
    rw [e,add_mul,one_div,inv_mul_eq_div] at hr'
    have hdiv : w / C J t < 1 := (div_lt_one hc).mpr lt
    have : (r.val:ℝ) < s.val + 1 := by unfold w at hdiv; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  exact Subtype.ext (Nat.le_antisymm (near p q h h') (near q p h' h))

end ElementaryRH
