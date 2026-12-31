/-
Le Chen. The spatial replacement estimate on the physical time window. The book follows
sections 32 and 38 of the all-sticky draft directed by James Stephens. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Gaussian

/-- E:tt-gaussian from the spatial conclusion of ConditionalReplacement.
The time exponents, error constant and threshold work for every walk
with the prescribed variance. -/
def TripleGaussian : Prop :=
  ∀ (b : ℕ → ℝ) (p c : ℝ), 0 < p → 0 < c →
    (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ p ≤ b n) →
    ∀ (σ : Law) [IsProbabilityMeasure σ] (D : ℝ≥0),
    (∃ (a C : ℝ) (n₀ : ℕ), 0 < a ∧ 0 < C ∧ 1 ≤ n₀ ∧
      ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
      ∀ N : ℕ, n₀ ≤ N → ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius N →
      ∀ f : ℤ → ℝ, Integrable (offered I hI f) σ ∧ Integrable (offered I hI f) ν ∧
        |(∫ X, offered I hI f X ∂σ) - (∫ X, offered I hI f X ∂ν)| ≤
          C * Real.sqrt N * (N : ℝ) ^ (-a)) →
    ∃ d d₀ ε e K : ℝ, 0 < ε ∧ ε < d₀ ∧ d₀ < d ∧ 5 * ε < e ∧ 0 < K ∧
      (∀ᶠ n : ℕ in atTop, ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
        ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius (Offers.window b d n) →
        ∀ f : ℤ → ℝ, Integrable (offered I hI f) σ ∧ Integrable (offered I hI f) ν ∧
          |(∫ X, offered I hI f X ∂σ) - (∫ X, offered I hI f X ∂ν)| ≤
            K * b n * (n : ℝ) ^ (-e)) ∧
      ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
        Offers.Compare b d e (fun _ => σ) ν

end TetrominoDeposition.Endgame
