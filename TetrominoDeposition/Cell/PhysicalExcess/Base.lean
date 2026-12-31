/-
Le Chen. Two normalizations of the same tilted score. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcessTarget
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.PositiveSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The book's A at p = h b and width b². -/
def tilted (N : Ω → Counts) (M : Ω → Bits) (v₀ h b : ℝ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  (scoreFromZero N (marks ∘ M) .output h y t ω - (t : ℝ) * v₀) / (h * b ^ 2)

/-- The normalization for concatenation at one slope h with k = κ(h). -/
def scaled (N : Ω → Counts) (M : Ω → Bits) (v₀ h k : ℝ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  (scoreFromZero N (marks ∘ M) .output h y t ω - (t : ℝ) * v₀) / ((t : ℝ) * k)

variable {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
  {N : Ω → Counts} {M : Ω → Bits}

lemma tilted_int (hm : MarkedClocks α P N M) (v₀ h b : ℝ) (t : Time) (y : ℤ) :
    Integrable (tilted N M v₀ h b t y) P :=
  ((fromZero_int (cell_inputs hm) .output h y t).sub
    (integrable_const ((t : ℝ) * v₀))).div_const _

lemma scaled_int (hm : MarkedClocks α P N M) (v₀ h k : ℝ) (t : Time) (y : ℤ) :
    Integrable (scaled N M v₀ h k t y) P :=
  ((fromZero_int (cell_inputs hm) .output h y t).sub
    (integrable_const ((t : ℝ) * v₀))).div_const _

end TetrominoDeposition.Cell.PhysicalExcess
