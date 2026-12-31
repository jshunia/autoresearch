import ElementaryRH.Mixture.Mean

noncomputable section
open Real Finset Chebyshev Disk.Binary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes (dLog)
open ArithmeticFunction (vonMangoldt_nonneg)
open scoped ArithmeticFunction Classical

namespace ElementaryRH

variable {J t : ℕ} {W : ℝ → ℝ} {S L y : ℝ}

theorem primes_eq (J t : ℕ) : primes J t = (Ioc 0 (U J t)).subtype Nat.Prime := by
  ext p
  erw [mem_primes, mem_subtype, mem_Ioc, and_iff_right p.property.pos]

theorem primes_card (J t : ℕ) : (primes J t).card ≤ U J t := by
  erw [primes_eq,card_subtype]
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc,Nat.sub_zero])

theorem sample_eq {M : ℕ} (cut : ∀ n : ℕ, M < n → W (log n-y) = 0) :
    sample W y = ∑ n ∈ Ioc 0 M, weight n * W (log n-y) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro n hn
  change n ∈ Ioc 0 M
  rw [mem_Ioc]
  by_contra! h
  rcases eq_zero_or_pos n with rfl|h0
  · exact hn (by simp [weight])
  · exact hn (by simp [cut n (h h0)])

theorem sample_grid (g : GridWeight S L W) (ht : S+c ≤ log (b t))
    (hy : |log (X J t)-y| ≤ log (b t)) :
    sample W y = (∑ p ∈ primes J t, weight p.val * W (log p.val-y)) +
      ∑ n ∈ Ioc 0 (U J t) with ¬n.Prime, weight n * W (log n-y) := by
  have cut (n : ℕ) (hn : U J t < n) : W (log n-y) = 0 := by
    apply g.vanishes
    by_contra! e
    exact (not_lt_of_ge (exp_window (Nat.zero_lt_of_lt hn) hy (e.trans (by linarith [c_pos]))).1) hn
  erw [sample_eq cut,primes_eq, sum_subtype_eq_sum_filter (fun n : ℕ => weight n * W (log n-y)),
    sum_filter_add_sum_filter_not]

theorem sample_nonprimes (g : GridWeight S L W) (ht : S+c ≤ log (b t))
    (hy : |log (X J t)-y| ≤ log (b t)) :
    |∑ n ∈ Ioc 0 (U J t) with ¬n.Prime, weight n * W (log n-y)| ≤
      (ψ (U J t) - θ (U J t)) * ((b t:ℝ)^2 / X J t) := by
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  rw [abs_of_nonneg (mul_nonneg (weight_nonneg _) (g.bounded _).1)]
  by_cases h : S < |log n-y|
  · rw [g.vanishes _ h,mul_zero]
    exact mul_nonneg vonMangoldt_nonneg (by positivity)
  have hp := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hw : |log n-y| ≤ log (b t) := by linarith [c_pos]
  apply (mul_le_of_le_one_right (weight_nonneg n) (g.bounded _).2).trans
  rw [weight,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (exp_window hp hy hw).2 vonMangoldt_nonneg

theorem prime_cost (g : GridWeight S L W) (ht : S+c ≤ log (b t))
    (hy : |log (X J t)-y| ≤ log (b t)) (p : Nat.Primes) :
    |pick J t W y p * dLog p - weight p.val * W (log p.val-y)| ≤
     maxEntry J t * (L / C J t + (b t:ℝ)^2 / X J t) := by
  obtain ⟨⟨lp,up⟩,err,off⟩ := pick_estimate (J:=J) g ht y p
  have hl := g.lip_nonneg
  by_cases h : log (b t) < |log p.val-y|
  · rw [(off h).1,(off h).2,zero_mul,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (maxEntry_nonneg ..) (by positivity)
  have hc := weight_le p.property.pos hy (le_of_not_gt h)
  have hp := weight_nonneg p.val
  rw [dLog_split, show pick J t W y p * (weight p.val - weight p.val * (1 / p.val)) -
      weight p.val * W (log p.val-y) =
      weight p.val * ((pick J t W y p - W (log p.val-y)) - pick J t W y p * (1 / p.val)) by ring,
      abs_mul,abs_of_nonneg hp]
  refine mul_le_mul hc ((abs_sub _ _).trans (add_le_add err ?_)) (abs_nonneg _) (maxEntry_nonneg ..)
  rw [abs_of_nonneg (mul_nonneg lp (by positivity))]
  exact (mul_le_of_le_one_left (by positivity) up).trans
    (exp_window p.property.pos hy (le_of_not_gt h)).2

def gridError (J t : ℕ) (L : ℝ) :=
  (U J t:ℝ) * (maxEntry J t * (L / C J t + (b t:ℝ)^2 / X J t)) +
      (ψ (U J t) - θ (U J t)) * ((b t:ℝ)^2 / X J t)

theorem average_error (g : GridWeight S L W) (ht : S+c ≤ log (b t))
    (hy : |log (X J t)-y| ≤ log (b t)) :
    |average J t W y - sample W y| ≤ gridError J t L := by
  have hl := g.lip_nonneg
  rw [sample_grid g ht hy,← sub_sub,average_eq,← sum_sub_distrib,gridError]
  refine (abs_sub _ _).trans (add_le_add ?_ (sample_nonprimes g ht hy))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply (sum_le_card_nsmul _ _ _ (fun p _ => prime_cost g ht hy p)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primes_card J t))
    (mul_nonneg (maxEntry_nonneg ..) (by positivity))

theorem mean_bound (g : GridWeight S L W) (ht : S+c ≤ log (b t))
    (hy : |log (X J t)-y| ≤ log (b t)) :
    average J t W y ≤ C J t * maxEntry J t := by
  have h (i : Fin (C J t)) : Choices.avg (prob J t W) (entry J t y) i ≤ maxEntry J t := by
    unfold Choices.avg
    calc
      _ ≤ ∑ a, prob J t W i a * maxEntry J t :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (entry_bounds hy i a).2 (g.bounded _).1
      _ = _ := by rw [← sum_mul,prob_sum g ht,one_mul]
  refine (sum_le_sum (s:=univ) fun i _ => h i).trans_eq ?_
  simp [nsmul_eq_mul]

end ElementaryRH
