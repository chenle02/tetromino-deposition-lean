/-
Le Chen. The stationary profile against Gaussian walks on the time window. Book, Chapter 16
(E:tt-gaussian). The book follows sections 32 and 38 of the all-sticky draft directed by James
Stephens.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksTarget
public import TetrominoDeposition.Endgame.TripleOffersTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Gaussian

universe u

/-- The estimates for σ, its variance per step and its list of blocks give the
conclusion of `TripleGaussian`, for a scale b with a lower power bound. One choice
of exponents, constant and threshold works for every walk of variance D. -/
def GaussianWindowSupply : Prop :=
  ∀ (b : ℕ → ℝ) (p c : ℝ), 0 < p → 0 < c →
    (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ p ≤ b n) →
    ∀ (σ : Law) [IsProbabilityMeasure σ] (δ : ℝ) (D : ℝ≥0), 0 < δ → δ ≤ 1/2 →
    ProfileInput σ → Mixed σ δ → StepVariance σ δ D → Cell.SquareBlocks.{u} σ →
    ∃ d d₀ ε e K : ℝ, 0 < ε ∧ ε < d₀ ∧ d₀ < d ∧ 5 * ε < e ∧ 0 < K ∧
      (∀ᶠ n : ℕ in atTop, ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
        ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius (Offers.window b d n) →
        ∀ f : ℤ → ℝ, Integrable (offered I hI f) σ ∧ Integrable (offered I hI f) ν ∧
          |(∫ X, offered I hI f X ∂σ) - (∫ X, offered I hI f X ∂ν)| ≤
            K * b n * (n : ℝ) ^ (-e)) ∧
      ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
        Offers.Compare b d e (fun _ => σ) ν

end TetrominoDeposition.Endgame
