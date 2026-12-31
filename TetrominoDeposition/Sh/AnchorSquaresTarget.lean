/-
Le Chen. T:sh-order, SQ3 unit W2. Adjacent squares of the stationary anchor profile. Book,
Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorWalkTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.AnchorDurationsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical Endgame

universe u

/-- The flat anchors F_t oscillate by at most order √n within n sites of any center, in every
norm. The constant comes before the clock space, the age, the radius and the center. -/
def AnchorFlatOscillation : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        Moment P (fun ω => Gaussian.oscillation n y fun i => anchorScore N t 0 i ω) q C √(n : ℝ)

/-- Unit W2. The moments V1 give the oscillation of the flat anchors. With the inverse scale V2
and the comparison of durations V3, the normalized increments of the profile over adjacent
blocks are close to a list whose distant entries are independent. -/
def AnchorSquares : Prop :=
  AnchorSpatialMoments.{u} →
    AnchorFlatOscillation.{u} ∧
    (AnchorInverseScale.{u} → AnchorDurations.{u} →
      ∀ σ : Gaussian.Law, AnchorProfile.{u} σ → Cell.SquareBlocks.{u} σ)

end TetrominoDeposition.Sh
