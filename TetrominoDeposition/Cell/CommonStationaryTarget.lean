/-
Le Chen. One stationary law for all clock spaces at a positive fraction. Book, Chapter 14 at
slope zero, and Chapter 15.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Cell.StationaryPhysicalTarget

@[expose] public section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Ages

universe u

/-- On every diagram flat limits exist and each of them is invariant, with the
mean gain of the speed at zero. -/
def StationaryInputs : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (X : Diagram Ω), X.StationaryInput

/-- At each fixed positive fraction one law ν, chosen before the clock space, is a flat limit on
every diagram, is invariant there and has the physical form there: pinning, shift, mean,
evolution and mean gain. -/
def CommonStationary : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∃ ν : Measure (Profile ℝ),
    AtFraction.{u} α fun X => X.FlatLimit ν ∧ X.Invariant ν ∧ StationaryPhysical X ν

end TetrominoDeposition.Cell
