import ElementaryRH.Shunia.Rows

noncomputable section
open Real MeasureTheory Set Chebyshev
open scoped ArithmeticFunction

namespace ElementaryRH

def weighted (x t : ℝ) : ℝ := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊, weight n

theorem weighted_expand {x y t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Ioc x y) :
    weighted x t = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      (Ici (n:ℝ)).indicator (fun _ => weight n) t := by
  have hle := Nat.floor_mono ht.2
  have sub : Finset.Ioc ⌊x⌋₊ ⌊t⌋₊ ⊆ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ :=
    fun _ h => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp h).1, (Finset.mem_Ioc.mp h).2.trans hle⟩
  have h0 := hx.trans ht.1.le
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · exact Finset.sum_congr rfl fun n hn => (indicator_of_mem
      (mem_Ici.mpr ((Nat.le_floor_iff h0).mp (Finset.mem_Ioc.mp hn).2)) (fun _ => weight n)).symm
  · intro r hr no
    exact indicator_of_notMem (fun ht => no (Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hr).1,(Nat.le_floor_iff h0).mpr ht⟩)) _

theorem weighted_integrable {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    IntegrableOn (weighted x) (Ioc x y) := by
  have h : ∀ n : ℕ, IntegrableOn ((Ici (n:ℝ)).indicator (fun _ => weight n)) (Ioc x y) :=
    fun n => (integrableOn_const (C := weight n)
      (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ici
  exact IntegrableOn.congr_fun (integrable_finsetSum (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) (fun r _ => h r))
    (fun _ ht => (weighted_expand hx ht).symm) measurableSet_Ioc

theorem integral_weighted {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ t in Ioc x y, weighted x t) = y * weighted x y - (ψ y - ψ x) := by
  have h : ∀ n : ℕ, IntegrableOn ((Ici (n:ℝ)).indicator (fun _ => weight n)) (Ioc x y) :=
    fun n => (integrableOn_const (C := weight n)
      (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ici
  have ps : ψ y - ψ x = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n := by
    rw [sub_eq_iff_eq_add,add_comm,psi,psi]
    exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hxy)).symm
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ ht => weighted_expand hx ht),
    integral_finsetSum _ (fun n _ => h n),ps,weighted, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 := (Nat.floor_lt hx).mp (Finset.mem_Ioc.mp hn).1
  have hn2 := (Nat.le_floor_iff (hx.trans hxy)).mp (Finset.mem_Ioc.mp hn).2
  have h0 : (0:ℝ) < n := hx.trans_lt hn1
  have e : Ioc x y ∩ Ici (n:ℝ) = Icc (n:ℝ) y := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hn1.trans_le h.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ici,e,setIntegral_const,smul_eq_mul,volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hn2),weight]
  field_simp

def bandError (x t : ℝ) := weighted x t - (log t - log x)

theorem abel_error {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (ψ y-y) - (ψ x-x) =
      y * bandError x y - ∫ t in Ioc x y, bandError x t := by
  have ih : IntegrableOn log (Ioc x y) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_log.mono fun _ ht => ne_of_gt (hx.trans_le ht.1))).mono_set
      Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ => log x) (Ioc x y) :=
    integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hd : IntegrableOn (fun t => log t - log x) (Ioc x y) := ih.sub hc
  unfold bandError
  rw [integral_sub (weighted_integrable hx.le y) hd, integral_weighted hx.le hxy, integral_sub ih hc,
    ← intervalIntegral.integral_of_le hxy,integral_log,setIntegral_const,smul_eq_mul,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hxy)]
  ring

end ElementaryRH
