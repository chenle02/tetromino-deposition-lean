/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.LocalDerivative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The generator acts at physical rates on the line. No deterministic
drift has been subtracted in either of the two derivative formulas. -/
theorem scoreGenerator.{v} : ScoreGenerator.{v} := by
  intro α hα S _ P _ N B h u A F hf
  refine ⟨generator_formula hf.test h u (fun p => (hf.after u p).test),
    fun θ => ?_,fun p t _ => mean_gain hf h hα u p t⟩
  exact generator_formula (hf.test_exp θ) h u (fun p => (hf.after u p).test_exp θ)

end TetrominoDeposition.Cell
