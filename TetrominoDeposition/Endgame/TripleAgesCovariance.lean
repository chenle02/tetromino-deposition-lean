/-
Le Chen. The physical covariance used at both ages in L:tt-double. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAgesLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {row a : ℕ → Ω → Offers.Row} {ρ : ℕ → Measure Offers.Row}
  {M : ℕ → Measure MiddleSample} {F : ℕ → Measure FreshSample}

/-- Change variables for the pair of observations. The choice of r
comes after the common time threshold for the law. -/
lemma age_cov (hm : ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν)) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, ageCov (ageLaw M) m r =
      covariance (data.gain m 0) (fun w => (w.2 r - w.2 (-(r : ℤ))) ^ 2) (P.prod ν) := by
  filter_upwards [hm] with m h
  intro r
  have eval (i : ℤ) : Measurable (fun s : AgeSample => s.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact ((physical_age h).covariance_comp (f := Prod.snd)
    (g := fun s => (s.1 r - s.1 (-(r : ℤ))) ^ 2) measurable_snd.aemeasurable
    (((eval r).sub (eval (-(r : ℤ)))).pow_const (2 : ℕ)).aemeasurable).symm

/-- Retain the constants and the order of all radius quantifiers. -/
lemma gaussCov_of_eq {D : ℝ≥0} {R b : ℕ → ℝ} {K L : ℕ → ℕ → ℝ}
    (heq : ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, K m r = L m r)
    (h : Doubling.GaussCov D R b L) : Doubling.GaussCov D R b K := by
  intro q hq
  obtain ⟨C, hC, hc⟩ := h q hq
  refine ⟨C, hC, ?_⟩
  filter_upwards [heq, hc] with m hm h
  intro r hr
  rw [hm r]
  exact h r hr

end TetrominoDeposition.Endgame.Triple.Physical
