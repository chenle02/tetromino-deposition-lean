/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.PairExchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma assignment_law (h : MarkedClocks α P N B) (L : List Horizon) :
    let Q := P.map (stored N B)
    let R := Q.prod Q
    let M := R.prod R
    MeasurePreserving (assignment L) M M := by
  dsimp only
  induction L with
  | nil => exact MeasurePreserving.id _
  | cons b L ih => exact ih.comp (exchange_law h b)

end TetrominoDeposition.Cell
