import ElementaryRH.Shunia.Carry

noncomputable section
open MeasureTheory Real Filter Chebyshev Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction (vonMangoldt_nonneg)
namespace ElementaryRH.Selberg

def inds (x : ℝ) := Ioc 0 ⌊x⌋₊
def total (f : ℕ → ℝ) (x : ℝ) := ∑ n ∈ inds x, f n
def invSum (f : ℕ → ℝ) (x : ℝ) := ∑ n ∈ inds x, f n / n

variable {x y : ℝ} {n m : ℕ}

theorem mem_inds (hx : 0 ≤ x) : n ∈ inds x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  rw [inds,mem_Ioc,Nat.le_floor_iff hx]

theorem inds_pos (hn : n ∈ inds x) : 0 < (n:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1

theorem inds_le (hx : 0 ≤ x) (hn : n ∈ inds x) : (n:ℝ) ≤ x := ((mem_inds hx).mp hn).2

theorem inds_div (hx : 0 ≤ x) (hn : n ∈ inds x) : 1 ≤ x/n :=
  (one_le_div (inds_pos hn)).mpr (inds_le hx hn)

theorem inds_card (x : ℝ) : (inds x).card = ⌊x⌋₊ := by simp [inds,Nat.card_Ioc]

theorem mem_outer (hx : 0 ≤ x) {d k : ℕ} :
    d ∈ inds x ∧ k ∈ inds (x / d) ↔ 0 < d ∧ 0 < k ∧ (d:ℝ)*k ≤ x := by
  rw [mem_inds hx,mem_inds (by positivity)]
  constructor
  · rintro ⟨⟨hd,hu⟩,hk,h⟩
    rw [le_div_iff₀ (by positivity),mul_comm] at h
    exact ⟨hd,hk,h⟩
  · rintro ⟨hd,hk,h⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ⟨⟨hd,(le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans h⟩,hk,h⟩

theorem rearrange (hx : 0 ≤ x) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ inds x, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
    ∑ d ∈ inds x, ∑ k ∈ inds (x/d), f d k := by
  rw [sum_sigma' (σ:=fun _:ℕ => ℕ × ℕ) (inds x) (fun n => n.divisorsAntidiagonal) (fun _ p => f p.1 p.2),
    sum_sigma' (σ:=fun _:ℕ => ℕ) (inds x) (fun d => inds (x/d)) f]
  refine sum_bij' (fun a _ => ⟨a.2.1,a.2.2⟩) (fun a _ => ⟨a.1*a.2,(a.1,a.2)⟩)
    ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨n,d,k⟩ ha
    rw [mem_sigma,mem_outer hx]
    obtain ⟨hn,hp⟩ := mem_sigma.mp ha
    obtain ⟨e,ne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    change d*k = n at e
    subst n
    obtain ⟨hd,hk⟩ := mul_ne_zero_iff.mp ne
    exact ⟨Nat.pos_of_ne_zero hd,Nat.pos_of_ne_zero hk,by simpa using inds_le hx hn⟩
  · rintro ⟨d,k⟩ ha
    obtain ⟨hd,hk,h⟩ := (mem_outer hx).mp (mem_sigma.mp ha)
    exact mem_sigma.mpr ⟨(mem_inds hx).mpr ⟨by exact Nat.mul_pos hd hk,by simpa using h⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.mul_pos hd hk).ne'⟩⟩
  · rintro ⟨n,d,k⟩ ha
    have e : d*k = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
    subst n
    rfl

theorem raw_sum (hx : 0 ≤ x) (f g : ArithmeticFunction ℝ) (a : ℕ → ℝ) :
    (∑ n ∈ inds x, (f*g) n * a n) = ∑ d ∈ inds x, ∑ k ∈ inds (x/d), f d * g k * a (d*k) := by
  refine Eq.trans ?_ (rearrange hx (fun d k => f d * g k * a (d*k)))
  refine sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.mul_apply,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

theorem total_mul (hx : 0 ≤ x) (f g : ArithmeticFunction ℝ) :
    total (f*g : ArithmeticFunction ℝ) x = ∑ d ∈ inds x, f d * total g (x/d) := by
  simpa only [total,mul_sum,mul_one] using raw_sum hx f g (fun _ => 1)

theorem invSum_mul (hx : 0 ≤ x) (f g : ArithmeticFunction ℝ) :
    invSum (f*g : ArithmeticFunction ℝ) x = ∑ d ∈ inds x, (f d/d) * invSum g (x/d) := by
  simpa only [invSum,mul_sum,div_mul_div_comm,Nat.cast_mul,← div_eq_mul_inv] using
    raw_sum hx f g (fun n => (n:ℝ)⁻¹)

theorem total_unit (hx : 1 ≤ x) : total (1:ArithmeticFunction ℝ) x = 1 := by
  have h : 1 ∈ inds x := (mem_inds (zero_le_one.trans hx)).mpr ⟨by decide,by simpa using hx⟩
  simp [total,ArithmeticFunction.one_apply,h]

theorem invSum_unit (hx : 1 ≤ x) : invSum (1:ArithmeticFunction ℝ) x = 1 := by
  have h : 1 ∈ inds x := (mem_inds (zero_le_one.trans hx)).mpr ⟨by decide,by simpa using hx⟩
  simp [invSum,ArithmeticFunction.one_apply,ite_div,h]

theorem total_ones (x : ℝ) : total (ζ : ArithmeticFunction ℝ) x = ⌊x⌋₊ := by
  have e (n : ℕ) (hn : n ∈ inds x) : (ζ : ArithmeticFunction ℝ) n = 1 := by
    simp [ArithmeticFunction.zeta_apply,(mem_Ioc.mp hn).1.ne']
  unfold total
  rw [sum_congr rfl e,sum_const,inds_card,nsmul_eq_mul,mul_one]

end ElementaryRH.Selberg
