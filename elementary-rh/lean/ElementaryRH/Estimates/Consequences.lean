import ElementaryRH.Estimates.Bounds

noncomputable section
open Real Filter Asymptotics Chebyshev Finset
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped ArithmeticFunction

namespace ElementaryRH

set_option exponentiation.threshold 1024

theorem log_central_error {n : ℕ} (hn : 1 ≤ n) :
    |log (n.centralBinom:ℝ) - (n:ℝ)*log 4| ≤ 3*scale n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : log (2*n + 1) ≤ 3 * scale n := calc
    _ ≤ log (4*n) := log_le_log (by positivity) (by linarith)
    _ = 2*c + log n := by rw [log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0),log_four]
    _ ≤ 3 * growth n := by
      have eg : 1 + log n ≤ growth n := le_self_pow₀ (by linarith [log_nonneg h]) (by decide)
      linarith [log_nonneg h,c_le]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (growth_pos h).le (one_le_sqrt.mpr h)) (by norm_num)
  obtain ⟨l,u⟩ := central_bounds n
  exact abs_le.mpr ⟨by linarith,by linarith [scale_pos h]⟩

theorem weighted_shell (n : ℕ) :
    weighted n (2*n) = H n + ∑ r ∈ Ioc n (2*n) with ¬r.Prime, weight r := by
  have eq : H n = ∑ r ∈ Ioc n (2*n) with r.Prime, weight r := by
    refine sum_congr rfl fun r hr => ?_
    rw [weight,vonMangoldt_apply_prime (mem_filter.mp hr).2]
  rw [weighted,eq, sum_filter_add_sum_filter_not, Nat.floor_natCast,
    show (2:ℝ)*n = ↑(2*n : ℕ) by norm_cast, Nat.floor_natCast]

theorem proper_powers (n : ℕ) :
    0 ≤ (n:ℝ) * (weighted n (2*n) - H n) ∧
    (n:ℝ) * (weighted n (2*n) - H n) ≤ ψ (2*n) - θ (2*n) := by
  rw [weighted_shell,add_sub_cancel_left]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => weight_nonneg _),?_⟩
  rw [psi_sub_theta_eq_sum_not_prime, show (2:ℝ)*n = ↑(2*n : ℕ) by norm_cast, Nat.floor_natCast,
    mul_sum]
  refine le_trans (b := ∑ r ∈ Ioc n (2*n) with ¬r.Prime, Λ r) (sum_le_sum ?_) ?_
  · intro r hr
    have hn := (mem_Ioc.mp (mem_filter.mp hr).1).1
    have hp : (0:ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt hn
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (weight_nonneg r)).trans
    rw [weight,mul_div_cancel₀ _ hp.ne']
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro r hr
    obtain ⟨h,no⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩,no⟩

theorem H_of_band (h : BandBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → |(n:ℝ)*H n - n*c| ≤ C * scale n := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨C+2*|D|, by positivity, fun n hn => ?_⟩
  have he : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have h0 := h n he (2*n) ⟨by linarith,le_rfl⟩
  rw [bandError, log_mul (by norm_num) np.ne',add_sub_cancel_right,le_div_iff₀ np] at h0
  have h1 : |(n:ℝ) * (weighted n (2*n) - c)| ≤ C * scale n := by
    rw [abs_mul,abs_of_pos np,mul_comm]
    exact h0
  have hs : √(2*n) ≤ 2*scale n := by
    have a : √(2*n) ≤ 2*√(n:ℝ) := (sqrt_le_left (by positivity)).mpr
      (by nlinarith [sq_sqrt np.le])
    exact a.trans (mul_le_mul_of_nonneg_left (scale_sqrt (by linarith)) (by norm_num))
  obtain ⟨l,u⟩ := proper_powers n
  have h2 := u.trans ((hd _).trans (mul_le_mul (le_abs_self D) hs (sqrt_nonneg _) (abs_nonneg _)))
  obtain ⟨a,b⟩ := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem log_row_of_band (h : BandBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, 2 ≤ n → m ≤ n →
    |log (row n m) - c*m*n| ≤ 2*n + (m:ℝ) * (C * scale n) := by
  obtain ⟨C,hc,h⟩ := H_of_band h
  refine ⟨C,hc,fun n m hn hm => ?_⟩
  obtain ⟨l,u⟩ := rounding hm
  have a := mul_le_mul_of_nonneg_left (h n hn) (Nat.cast_nonneg (α:=ℝ) m)
  have e : |(m:ℝ) * (n * H n - n*c)| ≤ (m:ℝ) * (C * scale n) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact a
  obtain ⟨a,b⟩ := abs_le.mp e
  exact abs_le.mpr ⟨by linarith [log_Q_le n],by linarith⟩

theorem log_Cprod_of_band (h : BandBound) :
    (fun N : ℕ => log (Cprod N (Nat.sqrt N)) - log 2 * Nat.sqrt N * L N) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2 * (1 + log N)^810) := by
  obtain ⟨C,hc,h⟩ := log_row_of_band h
  let κ : ℝ := 2 * 2^810
  apply IsBigO.of_bound (4+C*κ)
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < growth N := growth_pos hn
  have hκ : 0 < κ := by unfold κ; positivity
  change ‖log (Cprod N (Nat.sqrt N)) - c * Nat.sqrt N * L N‖ ≤
    (4+C*κ)*‖(N:ℝ)^2 * growth N‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^2 * growth N),
    log_Cprod,L,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ico N (2*N), (4+C*κ)*((N:ℝ)*growth N) := by
      refine sum_le_sum fun n h' => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp h'
      have h1 : 1 ≤ (n:ℝ) := hn.trans (Nat.cast_le.mpr hl)
      have h2 : (n:ℝ) ≤ 2*N := by exact_mod_cast hu.le
      have sn : scale n ≤ κ * scale N := (scale_mono h1 h2).trans (scale_double hn)
      have h3 := h n (Nat.sqrt N) (hN.trans hl) ((Nat.sqrt_le_self N).trans hl)
      apply h3.trans
      rw [add_mul]
      apply add_le_add
      · have ht := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) (growth_one hn)
        linarith
      · refine (mul_le_mul nat_sqrt_le_real_sqrt (mul_le_mul_of_nonneg_left sn hc)
          (mul_nonneg hc (scale_pos h1).le) (sqrt_nonneg _)).trans_eq ?_
        unfold scale
        calc
          _ = C*κ * ((√(N:ℝ)*√(N:ℝ))*growth N) := by ring
          _ = _ := by rw [mul_self_sqrt (Nat.cast_nonneg N)]
    _ = _ := by
      rw [sum_const,Nat.card_Ico, show 2*N-N = N by omega,nsmul_eq_mul]
      ring

def logBand (y z : ℝ) : ℝ := weighted (exp y) (exp (y+z)) - z
def rate (y : ℝ) : ℝ := (1+y)^810 * exp (-y/2)
def LogBandBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y : ℝ in atTop, ∀ z ∈ Set.Icc 0 c, |logBand y z| ≤ C * rate y

theorem logBand_bound (y : ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 c) :
    |logBand y z| ≤ 14 := by
  have h0 : 0 ≤ weighted (exp y) (exp (y+z)) := sum_nonneg fun _ _ => weight_nonneg _
  have hu : weighted (exp y) (exp (y+z)) ≤ F y+c := by
    rw [F,sub_add_cancel]
    have he : exp (y+z) ≤ 2 * exp y := by
      rw [← exp_c, ← exp_add,exp_le_exp]
      linarith [hz.2]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nonneg _)
    intro r hr
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hr).1,(mem_Ioc.mp hr).2.trans (Nat.floor_mono he)⟩
  unfold logBand
  exact abs_le.mpr ⟨by linarith [c_le,hz.2], by linarith [c_le,hz.1,(abs_le.mp (F_bound y)).2]⟩

theorem rate_log {x : ℝ} (hx : 0 < x) : rate (log x) = scale x / x := by
  have h : exp (log x / 2) = √x := by
    have hs : exp (log x/2)^2 = x := by
      rw [sq,← exp_add,add_halves,exp_log hx]
    exact (sqrt_eq_iff_eq_sq hx.le (exp_pos _).le).mpr hs.symm |>.symm
  rw [rate,neg_div,exp_neg,h,scale,growth]
  have hp := sqrt_pos_of_pos hx
  field_simp
  rw [sq_sqrt hx.le]

theorem band_of_logBand (h : LogBandBound) : BandBound := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨Y,h⟩ := eventually_atTop.mp h
  refine ⟨C+14*exp Y, by positivity, fun x hx t ht => ?_⟩
  have hp : 0 < x := by linarith
  have ht' := hp.trans_le ht.1
  have hz : log t - log x ∈ Set.Icc 0 c := by
    have e := log_le_log ht' ht.2
    rw [log_mul (by norm_num) hp.ne'] at e
    exact ⟨sub_nonneg.mpr (log_le_log hp ht.1),by unfold c; linarith⟩
  have eq : bandError x t = logBand (log x) (log t - log x) := by
    rw [logBand,add_sub_cancel, exp_log hp,exp_log ht']; rfl
  rw [eq]
  have hs := scale_one (by linarith : 1 ≤ x)
  by_cases hY : Y ≤ log x
  · have h1 := h _ hY _ hz
    rw [rate_log hp, ← mul_div_assoc] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [exp_pos Y]) (by linarith)) hp.le)
  · have e : x ≤ exp Y := (log_le_iff_le_exp hp).mp (le_of_not_ge hY)
    refine (logBand_bound _ hz).trans ((le_div_iff₀ hp).mpr ?_)
    nlinarith [exp_pos Y]

end ElementaryRH
