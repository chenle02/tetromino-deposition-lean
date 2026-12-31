/-
Le Chen. Statement. The unpriced scores of the stored pair on a deterministic slab, for
the physical clocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Heights
public import TetrominoDeposition.Shells.ReaderTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells.SelectedInputs

open Graphical (Counts)

/-- `Selected.Heights` for the stored pair of every marked clock space, with
the forward flat score as the reference field. The spatial moments of the
flat score are the only model input beside the line input. -/
def PhysicalHeights.{u} : Prop :=
  LineInput.{u} → ∀ α : unitInterval, 0 < α → Cell.FlatSpatialMoments.{u} α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let R := P.prod P
      let X := Selected.flat N B
      Selected.Heights P X R f

end TetrominoDeposition.Shells.SelectedInputs
