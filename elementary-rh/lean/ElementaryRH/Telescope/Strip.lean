import ElementaryRH.Telescope.Dyadic

noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped Topology Classical

namespace ElementaryRH

open Finset
open scoped ArithmeticFunction
variable {y z r v C : ℝ}

def logAccum (t : ℝ) := ∑ n ∈ Ioc 0 ⌊exp t⌋₊, weight n

theorem logAccum_mono : Monotone logAccum := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => weight_nonneg _)
  exact fun _ hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
    (mem_Ioc.mp hn).2.trans (Nat.floor_mono (exp_le_exp.mpr h))⟩

theorem logAccum_diff {a b : ℝ} (h : a ≤ b) :
    logAccum b - logAccum a = weighted (exp a) (exp b) := by
  rw [sub_eq_iff_eq_add,add_comm,logAccum,logAccum,weighted]
  exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono (exp_le_exp.mpr h))).symm

theorem logAccum_bound {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) :
    logAccum b - logAccum a ≤ (exp (b-a)-1+exp (-a))*b := by
  have h' := Nat.floor_mono (exp_le_exp.mpr h)
  rw [logAccum_diff h,weighted]
  calc
    _ ≤ ∑ _n ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, b/exp a := by
      apply sum_le_sum
      intro n hn
      obtain ⟨l,u⟩ := mem_Ioc.mp hn
      have lo := (Nat.floor_lt (exp_pos _).le).mp l
      have hi := (Nat.le_floor_iff (exp_pos _).le).mp u
      exact div_le_div₀ hb (ArithmeticFunction.vonMangoldt_le_log.trans
        ((log_le_iff_le_exp ((exp_pos a).trans lo)).mpr hi)) (exp_pos _) lo.le
    _ ≤ (exp b - exp a + 1) * (b/exp a) := by
      rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub h']
      exact mul_le_mul_of_nonneg_right
        (by linarith [Nat.floor_le (exp_pos b).le,Nat.lt_floor_add_one (exp a)]) (by positivity)
    _ = _ := by
      rw [exp_sub,exp_neg]
      field_simp

theorem strip_exp (hy : 0 ≤ y) {t : ℝ} (hl : y ≤ t) :
    exp (2*decay y)-1+exp (-(t-decay y)) ≤ 3*exp 2 * decay y := by
  have d := decay_le hy
  have p := decay_pos y
  have k := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*decay y))) (exp_pos (2*decay y)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at k
  have h := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (show 2*decay y ≤ 2 by linarith)) p.le
  have s : exp (-(t-decay y)) ≤ exp 2 * decay y := by
    unfold decay at d
    rw [decay,← exp_add,exp_le_exp]
    linarith
  linarith only [k,h,s]

theorem strip_bound (hy : 0 ≤ y) {t : ℝ} (ht : t ∈ Set.Icc y (y+1)) :
    logAccum (t+decay y) - logAccum (t-decay y) ≤ 6*exp 2*rate y := by
  have d := decay_le hy
  have p := decay_pos y
  have e : 0 ≤ t+decay y := by linarith [ht.1]
  have u := logAccum_bound (show t-decay y ≤ t+decay y by linarith) e
  rw [show t+decay y-(t-decay y) = 2*decay y by ring] at u
  refine u.trans ((mul_le_mul (strip_exp hy ht.1) (by linarith [ht.2] : t+decay y ≤ 2*(1+y))
    e (by positivity)).trans ?_)
  have h : 1+y ≤ (1+y)^810 := le_self_pow₀ (by linarith) (by decide)
  rw [show 3*exp 2 * decay y * (2*(1+y)) = 6*exp 2*((1+y)*decay y) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h p.le) (by positivity)

theorem shift_error (hy : 0 ≤ y) {t : ℝ} (ht : t ∈ Set.Icc y (y+1)) (hv : |v| ≤ decay y) :
    |logAccum (t+v)-logAccum t| ≤ 6*exp 2*rate y := by
  have e := strip_bound hy ht
  have d := decay_pos y
  obtain ⟨l,u⟩ := abs_le.mp hv
  rw [abs_le]
  constructor <;> linarith [logAccum_mono (show t-decay y ≤ t by linarith),
    logAccum_mono (show t ≤ t+decay y by linarith),logAccum_mono (show t-decay y ≤ t+v by linarith),
    logAccum_mono (show t+v ≤ t+decay y by linarith)]

theorem logBand_shift_error (hy : 0 ≤ y) (hz : z ∈ Set.Icc 0 c) (hv : |v| ≤ decay y) :
    |logBand (y+v) z - logBand y z| ≤ 12*exp 2*rate y := by
  rw [logBand,logBand,← logAccum_diff (le_add_of_nonneg_right hz.1),
    ← logAccum_diff (le_add_of_nonneg_right hz.1),sub_sub_sub_cancel_right,
    add_right_comm y v z,sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add
    (shift_error hy (t:=y+z) ⟨by linarith [hz.1],by linarith [hz.2,c_le]⟩ hv)
    (shift_error hy (t:=y) ⟨le_rfl,by linarith⟩ hv)).trans_eq (by ring))

end ElementaryRH
