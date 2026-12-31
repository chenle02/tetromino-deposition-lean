/-
Le Chen. T:sh-order, I16b and I16c. Adjacent squares of the bar's stationary profile and
the comparison of maxima with arbitrary real offers. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightWalkTarget
public import TetrominoDeposition.Sh.UprightInverseTarget
public import TetrominoDeposition.Cell.SquareBlocksTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Sh

open Endgame

universe u

/-- **I16b**. The normalized increments of the profile over adjacent blocks are close to a list
whose distant entries are independent. From the moments of I8 and the inverse scale of I9. -/
def UprightSquares : Prop :=
  Upright.FlatMoments.{u} → Upright.Spatial.ProfileMoments.{u} → UprightInverse.{u} →
    ∀ σ : Gaussian.Law, UprightProfile.{u} σ → Cell.SquareBlocks.{u} σ

/-- **I16c**. The exponents, the constant and the threshold are the same for every walk of variance
D and every list of offers. -/
def UprightReplacement : Prop :=
  Upright.Spatial.ProfileMoments.{u} → ∀ σ : Gaussian.Law, UprightProfile.{u} σ →
    Cell.SquareBlocks.{u} σ →
    ∀ (δ : ℝ) (D : ℝ≥0), 0 < δ → δ ≤ 1 / 2 → Gaussian.Mixed σ δ → Gaussian.StepVariance σ δ D →
    ∀ (b : ℕ → ℝ) (p c : ℝ), 0 < p → 0 < c → (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ p ≤ b n) →
      ∃ d d₀ ε e K : ℝ, 0 < ε ∧ ε < d₀ ∧ d₀ < d ∧ 5 * ε < e ∧ 0 < K ∧
        ∀ᶠ n : ℕ in atTop, ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν D →
          ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ Gaussian.radius (Offers.window b d n) →
          ∀ f : ℤ → ℝ, Integrable (Gaussian.offered I hI f) σ ∧
            Integrable (Gaussian.offered I hI f) ν ∧
            |(∫ X, Gaussian.offered I hI f X ∂σ) - (∫ X, Gaussian.offered I hI f X ∂ν)| ≤
              K * b n * (n : ℝ) ^ (-e)

end TetrominoDeposition.Sh
