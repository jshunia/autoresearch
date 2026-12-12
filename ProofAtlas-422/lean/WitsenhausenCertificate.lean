import PGAtlasAnswer
import WitsenhausenOptimal

/-! This is the expanded answer term in the original specification context.
The only imported proof it uses is the checked theorem optimal_answer. -/

set_option autoImplicit false

theorem witsenhausen_certificate : PGAtlasAnswer.accepts (
  fun (k : ℝ) (σ : NNReal) =>
    if σ = 0 then (fun _ => (0 : ℝ), fun _ => (0 : ℝ), (0 : ℝ))
    else
      let μ := ProbabilityTheory.gaussianReal 0 (σ^2)
      let ν := ProbabilityTheory.gaussianReal 0 1
      let w (t y : ℝ) := ProbabilityTheory.gaussianPDFReal t 1 y
      let m (T : ℝ → ℝ) (y : ℝ) :=
        (∫ x, T x * w (T x) y ∂μ) / (∫ x, w (T x) y ∂μ)
      let U (i : ℕ) (x : ℝ) :=
        let L := (Encodable.decode i : Option (Finset (ℚ × ℚ))).getD ∅
        let price (p : ℚ × ℚ) : ℝ := k * ((p.1 : ℝ) - x)^2 + p.2
        sInf {t : ℝ | ∃ p ∈ L, (p.1 : ℝ) = t ∧ ∀ q ∈ L, price p ≤ price q}
      let c (i : ℕ) : ENNReal :=
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (k * (U i p.1 - p.1)^2 +
          (U i p.1 - m (U i) (U i p.1 + p.2))^2) ∂(μ.prod ν)
      let V := ⨅ i, c i
      let A (j : ℕ) : Set ℕ :=
        let p := (Encodable.decode j : Option (ℚ × ℚ)).getD (0,0)
        {i | U i p.1 ≤ p.2}
      let viable (R : Set ℕ) : Prop := ∀ a : ENNReal, V < a → ∃ i ∈ R, c i < a
      let S (n : ℕ) := Nat.rec (motive := fun _ => Set ℕ) Set.univ
        (fun j R => @ite (Set ℕ) (viable (R ∩ A j)) (Classical.propDecidable _)
          (R ∩ A j) (R \ A j)) n
      let pick (n : ℕ) :=
        sInf {i | i ∈ S n ∧ c i < V + ENNReal.ofReal (1 / ((n:ℝ) + 1))}
      let T (x : ℝ) := Filter.liminf (fun n => U (pick n) x) Filter.atTop
      (fun x => T x - x, fun y => -m T y, V.toReal)) :=
  ProofGraph.Witsenhausen.optimal_answer
