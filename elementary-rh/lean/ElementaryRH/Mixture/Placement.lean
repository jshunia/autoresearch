import ElementaryRH.Mixture.Grid

noncomputable section
open Real Filter Disk.Binary Asymptotics

namespace ElementaryRH

private def Fits (Y D : ℝ) (t : ℕ) :=
  ∃ J : ℕ, 100000 ≤ J ∧ J ≤ 2^(t/16) ∧ |log (X J t) - Y| + D ≤ log (b t)

private theorem odd_edge {Y D : ℝ} {t : ℕ} (ht : 1 ≤ t*c)
    (hy : 200102*(t*c) ≤ Y) (hb : Y ≤ (2:ℝ)^(t/16)) (no : ¬ Fits Y D t) :
    ∃ k : ℕ, |Y-(2*k+1)*(t*c)| < D := by
  let r := ⌊(Y+t*c)/(2*(t*c))⌋₊
  have ht' : 0 < 2*(t*c) := by linarith
  have low : 100050 ≤ r := by
    apply Nat.le_floor
    rw [le_div_iff₀ ht']
    norm_num
    linarith
  have l : (r:ℝ)*(2*(t*c)) ≤ Y+t*c :=
    (le_div_iff₀ ht').mp (Nat.floor_le (by exact div_nonneg (by linarith) ht'.le))
  have u : Y+t*c < (r+1)*(2*(t*c)) :=
    (div_lt_iff₀ ht').mp (Nat.lt_floor_add_one _)
  have r0 : 100050 ≤ (r:ℝ) := by exact_mod_cast low
  have rY : (r:ℝ) ≤ Y := by nlinarith
  have small : r-50 ≤ 2^(t/16) := by
    exact (Nat.sub_le r 50).trans (by exact_mod_cast rY.trans hb)
  have bad : t*c < |2*r*(t*c)-Y| + D := by
    by_contra! h
    apply no
    refine ⟨r-50,by omega,small,?_⟩
    rw [log_X,log_b,Nat.cast_sub (by omega : 50 ≤ r)]
    norm_num
    convert h using 1
    ring_nf
  by_cases e : 2*r*(t*c) ≤ Y
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at bad
    exact ⟨r,abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_pos (by linarith : 0 < 2*r*(t*c)-Y)] at bad
    refine ⟨r-1,?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem odd_separate {d : ℕ} {D Y : ℝ} (hd : 2*D < d*c) (n : ℕ)
    (e₁ : ∃ k : ℕ, |Y-(2*k+1)*((↑(n*d):ℝ)*c)| < D)
    (e₂ : ∃ l : ℕ, |Y-(2*l+1)*((↑((n+1)*d):ℝ)*c)| < D) : False := by
  obtain ⟨k,hk⟩ := e₁
  obtain ⟨l,hl⟩ := e₂
  let a := (2*k+1)*n
  let b' := (2*l+1)*(n+1)
  have ne : a ≠ b' := by
    intro E
    have h : Even a ↔ Even b' := by rw [E]
    simp only [a,b',Nat.even_mul, Nat.even_add_one] at h
    tauto
  have ha : |Y-(a:ℝ)*(d*c)| < D := by push_cast at hk; unfold a; push_cast; convert hk using 1; ring_nf
  have he : |Y-(b':ℝ)*(d*c)| < D := by push_cast at hl; unfold b'; push_cast; convert hl using 1; ring_nf
  obtain ⟨u,v⟩ := abs_lt.mp ha
  obtain ⟨w,z⟩ := abs_lt.mp he
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h : (a:ℝ)+1 ≤ b' := by exact_mod_cast lt
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (d:ℝ)*c)]
  · have h : (b':ℝ)+1 ≤ a := by exact_mod_cast gt
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (d:ℝ)*c)]

structure Placement (Y D S Z : ℝ) (J t : ℕ) : Prop where
  center : 1 ≤ Y
  scale : Y ≤ Z
  delay : 0 ≤ D
  large : 100000 ≤ J
  depth : 200 ≤ t
  valid : J ≤ 2^(t/16)
  width : S+c ≤ log (b t)
  cost : (b t : ℝ) ≤ Z^16
  cover : ∀ h ∈ Set.Icc (-D) D, |log (X J t)-(Y+h)| ≤ log (b t)

theorem placement (D : ℝ) (hd : 0 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : ℝ, ∀ᶠ Y : ℝ in atTop,
      ∃ J t, Placement Y D S (K * (1+Y)) J t := by
  obtain ⟨d,ld⟩ := exists_nat_gt (2*D/c)
  have dist : 2*D < (d:ℝ)*c := (div_lt_iff₀ c_pos).mp ld
  have dp : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    rw [this,Nat.cast_zero,zero_mul] at dist
    linarith
  let K := exp ((16+2*(d:ℝ))*c)
  have cp := c_pos
  have hK : 1 ≤ K := one_le_exp_iff.mpr (by positivity)
  refine ⟨K,hK,fun S => ?_⟩
  have slow := ((Real.isLittleO_log_id_atTop.const_mul_left 16).add
    (isLittleO_const_id_atTop ((16+2*(d:ℝ))*c))).bound (by norm_num : (0:ℝ)<1/200102)
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 200 (S+c))), slow] with Y hy hy' he
  have yp : 0 < Y := by linarith
  have lg := log_nonneg hy
  have sm : 16 * log Y + (16+2*(d:ℝ))*c ≤ 1/200102 * Y := by
    simp only [id_eq,Real.norm_eq_abs,abs_of_pos yp] at he
    exact (le_abs_self _).trans he
  let l := ⌈log Y/c⌉₊
  have hl : log Y ≤ (l:ℝ)*c := (div_le_iff₀ cp).mp (Nat.le_ceil _)
  have hu : (l:ℝ)*c < log Y + c := by
    have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg lg cp.le)) cp
    rw [add_mul,div_mul_cancel₀ _ cp.ne',one_mul] at e
    exact e
  let n := (16*l)/d+1
  have lower : 16*l ≤ n*d := by
    rw [show n*d = 16*l/d*d + d by unfold n; rw [Nat.succ_mul]]
    exact (Nat.lt_div_mul_add dp).le
  have upper : (n+1)*d ≤ 16*l+2*d := by
    unfold n
    rw [Nat.succ_mul,Nat.succ_mul]
    have := Nat.div_mul_le_self (16*l) d
    omega
  have all (t : ℕ) (lo : n*d ≤ t) (hi : t ≤ (n+1)*d) :
      (∃ J, Placement Y D S (K * (1+Y)) J t) ∨
      (∃ k : ℕ, |Y-(2*k+1)*(t*c)| < D) := by
    have tl : 16*l ≤ t := lower.trans lo
    have tl' : 16*(l:ℝ) ≤ t := by exact_mod_cast tl
    have tu' : (t:ℝ) ≤ 16*l + 2*d := by exact_mod_cast hi.trans upper
    have a : 16*log Y ≤ (t:ℝ)*c := by nlinarith
    have z : (t:ℝ)*c ≤ 16 * log Y + (16+2*(d:ℝ))*c := by nlinarith
    have h0 : 1 ≤ (t:ℝ)*c := by linarith [(le_max_left _ _).trans hy']
    have ht : 200 ≤ t := by
      have g : 200 ≤ (t:ℝ) := by
        have := mul_le_mul_of_nonneg_left c_le (Nat.cast_nonneg (α:=ℝ) t)
        linarith [(le_max_left _ _).trans hy']
      exact_mod_cast g
    have hY : 200102*(t*c) ≤ Y := by linarith
    have hb : Y ≤ (2:ℝ)^(t/16) := by
      have hl' : l ≤ t/16 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hl')
      rw [← exp_c, ← Real.exp_nat_mul]
      exact (log_le_iff_le_exp yp).mp hl
    by_cases ok : Fits Y D t
    · obtain ⟨J,hJ,hj,H⟩ := ok
      left
      have ys : Y ≤ K*(1+Y) := by nlinarith
      refine ⟨J,hy,ys,hd,hJ,ht,hj,?_,?_,?_⟩
      · rw [log_b]
        linarith [(le_max_right _ _).trans hy']
      · have eb : (b t:ℝ) ≤ Y^16*K := by
          have p : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
          have e := (exp_le_exp.mpr z)
          rw [← log_b,exp_log p,exp_add,show (16:ℝ) * log Y = ↑(16:ℕ) * log Y by norm_num,
            exp_nat_mul,exp_log yp] at e
          exact e
        rw [mul_pow,mul_comm (K^16)]
        exact eb.trans (mul_le_mul (pow_le_pow_left₀ yp.le (by linarith) _)
          (le_self_pow₀ hK (by decide)) (by linarith) (by positivity))
      · intro h hh
        rw [← sub_sub]
        exact (abs_sub _ _).trans ((add_le_add_right (abs_le.mpr hh) _).trans H)
    · exact Or.inr (odd_edge h0 hY hb ok)
  have o : n*d ≤ (n+1)*d := Nat.mul_le_mul_right _ (by omega)
  rcases all _ le_rfl o with good|bad
  · exact ⟨good.choose,_,good.choose_spec⟩
  rcases all _ o le_rfl with good|bad'
  · exact ⟨good.choose,_,good.choose_spec⟩
  exact (odd_separate dist n bad bad').elim

end ElementaryRH
