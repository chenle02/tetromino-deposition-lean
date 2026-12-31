/-
Le Chen. The strict chord at the edge of the reachable interval, at one fixed fraction. Book,
Chapter 14. Physical units.
-/
module

public import TetrominoDeposition.Cell.CellTiltTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- E:power-strict at one fixed positive fraction, in physical units, at
every positive slope: the input of `ChordMargin`. The margin depends on
the fraction and the slope and is chosen before the clocks. -/
def EdgeChord.{v} : Prop :=
  ∀ (α : unitInterval), 0 < α → ∀ z : ℝ, 0 < z → ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      v z - v 0 ≤ (α:ℝ)*(1-ω)*z

end TetrominoDeposition.Cell
