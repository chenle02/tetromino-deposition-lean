/-
Le Chen. T:sh-order, SQ3 units W1 and W3. The stationary anchor profile, its Gaussian walk and
the comparison of maxima with arbitrary real offers. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.TwoSlabsTarget
public import TetrominoDeposition.Sh.AnchorMixedTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Cell.SquareBlocksTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Sh

open Endgame

universe u

/-- P, the pinned law at slope zero of E3. -/
def AnchorProfile (σ : Gaussian.Law) : Prop := AnchorAttains.{u} 0 σ ∧ CommonPast.{u} 0 σ

/-- Unit W1. From the moments V1 and the mixed moment. The variance D is that of one step of the
walk, and V(l)/l - D is at most of order l^(-δ) with the exponent of the mixed moment. -/
def AnchorWalk : Prop :=
  AnchorSpatialMoments.{u} → AnchorMixed.{u} → ∀ σ : Gaussian.Law, AnchorProfile.{u} σ →
    IsProbabilityMeasure σ ∧ Gaussian.ProfileInput σ ∧ Oscillation σ ∧ SlabInvariant.{u} 1 σ ∧
    ∃ (δ : ℝ) (D : ℝ≥0), 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed σ δ ∧ Gaussian.StepVariance σ δ D ∧
      ∃ ν : Gaussian.Law, IsProbabilityMeasure ν ∧ Gaussian.Walk ν D ∧ Oscillation ν

/-- Unit W3. The estimate of adjacent squares is W2. The exponents, the constant and the threshold
are the same for every walk of variance D and every list of offers. -/
def AnchorReplacement : Prop :=
  AnchorSpatialMoments.{u} → ∀ σ : Gaussian.Law, AnchorProfile.{u} σ → Cell.SquareBlocks.{u} σ →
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
