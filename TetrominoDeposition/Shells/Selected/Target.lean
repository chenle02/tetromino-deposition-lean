/-
Le Chen. The selected winner on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Common
public import TetrominoDeposition.Shells.Selected.Exposure
public import TetrominoDeposition.Shells.Selected.Loss
public import TetrominoDeposition.Shells.Selected.Meetings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Graphical (Counts)

/-- The selected-winner conclusions conditional on the line inputs.
The comparison and oscillation assumptions concern ordinary unpriced
scores. Loss, exposure and meetings are all conclusions. -/
def ConditionalSelected.{u} : Prop :=
  LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let R := P.prod P
      let μ := (P.map g).prod (P.map g)
      let v := Cell.velocity P N (Cell.marks ∘ B)
      let X := flat N B
      ∀ S : Scales, Diameter.Inputs R f S v → Fixed P S (v 0) X → Heights P X R f →
        Loss P X R f S (v 0) ∧ Selection R f ∧ Exposure μ (v 0) ∧
        Frequent R f S ∧ Common R f S

end TetrominoDeposition.Shells.Selected
