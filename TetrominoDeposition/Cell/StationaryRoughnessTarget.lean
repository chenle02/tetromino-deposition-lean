/-
Le Chen. A common stationary law in physical units. F16, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- Assemble the roughness and evolution clauses on the same pinned
law. The diagram fixes the positive fraction and the zero-slope speed.
The law precedes every fresh marked clock space in the conclusion. -/
def StationaryRoughnessSupply : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ages.Diagram Ω) (ν : Measure (Profile ℝ)),
    X.FlatLimit ν → X.Invariant ν → FlatSpatialMoments.{u} X.α → FlatIncrementLower X →
    StationaryRoughness.{u} X.α (physicalSpeed X) (physicalLaw X ν)

end TetrominoDeposition.Cell
