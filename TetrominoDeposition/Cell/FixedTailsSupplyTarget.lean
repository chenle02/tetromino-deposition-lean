/-
Le Chen. The fixed tests and the fixed tail bounds from the named inputs. Book, Chapters
15 and 16. Combines fixedTestsFirst, fixedTestsSecond and
fixedTailBridge.
-/
module

public import TetrominoDeposition.Cell.FixedTestsSecondTarget
public import TetrominoDeposition.Cell.FixedTailsTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- B05. Under the named inputs of `FixedTestsSecond`, with the same σ, v and B at a fixed
positive fraction, `FixedTests α B` and `FixedTailBounds α v B` (DirectionBounds,
IntervalPenalty, the B-scale flat risk and FlatTails) both hold, as stated in
FixedTailsTarget.lean. -/
def FixedTailsSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FlatSpatialMoments.{u} α → CenteredScores.{u} α →
  PhysicalAllowance.{u} α → FixedMeetLower.{u} α →
  ∀ v B : ℝ → ℝ,
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      velocity P N (marks ∘ M) = v) →
    (∀ t : ℝ, 0 < t → 0 < B t) → (∀ t : ℝ, 0 < t → t * kappa v (1 / B t) = B t) →
    Filter.Tendsto B Filter.atTop Filter.atTop →
    ∀ σ : Measure (Profile ℝ), StationaryRoughness.{u} α (v 0) σ →
    FixedTests.{u} α B ∧ FixedTailBounds.{u} α v B

end TetrominoDeposition.Cell
