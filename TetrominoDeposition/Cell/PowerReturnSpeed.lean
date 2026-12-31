/-
Le Chen. The speed at slope 0 is at least one, so it is nonnegative. Book, Chapters 4
and 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTarget
public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Cell.LinearTilt

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Staying at a site earns one per launch, so the speed is at least one. -/
lemma speed_one (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) :
    1 ≤ velocity P N (marks ∘ B) 0 :=
  ((commonVelocity (cellLaw α) (cell_interacts hα) Ω P N (marks ∘ B)
    (cell_inputs h)).2.2.2.2 0).1

lemma speed_nonneg (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) :
    0 ≤ velocity P N (marks ∘ B) 0 := zero_le_one.trans (speed_one h hα)

end Return

end TetrominoDeposition.Cell
