/-
Le Chen. The three uniform moment inputs for line shortfall. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTarget
public import TetrominoDeposition.Cell.SpatialOscillationTarget
public import TetrominoDeposition.Cell.ShortfallTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- Uniform integer moments of flat spatial increments from age one.
The constants precede the space, age, site and displacement. -/
def FlatSpatialMoments (α : unitInterval) : Prop :=
  ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M → ∀ t : Time, 1 ≤ (t:ℝ) →
      SpatialMoments P (fun ω i => scoreFromZero N (marks ∘ M) .output 0 i t ω) K

/-- All clauses of the existing shortfall input, including the common
time threshold and moment constant. -/
def ShortfallSupply : Prop :=
  ∀ (α : unitInterval) (v B : ℝ → ℝ), 0 < (α:ℝ) → Tendsto B atTop atTop →
    DirectionBounds.{u} α v B → TwoProfileBounds.{u} α B →
    FlatSpatialMoments.{u} α → ShortfallInputs.{u} α B

end TetrominoDeposition.Cell
