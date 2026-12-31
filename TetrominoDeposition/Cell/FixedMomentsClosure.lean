/-
Le Chen. All moments of the flat field at a fixed age are finite. Book, Chapter 15. The input
`FixedMoments` of `FlatIncrementsTarget`.
-/
module

public import TetrominoDeposition.Cell.FlatIncrementsTarget
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical FlatIncrements

universe u

/-- The score has exponential moments of both signs, hence all powers. This
holds at every age and every fraction, zero included. -/
theorem fixedMoments (α : unitInterval) : FixedMoments.{u} α := by
  intro Ω _ P _ N M h t _ i
  have he := fun θ : ℝ => score_exp_int (cell_inputs h) .output 0 i t θ
  exact ⟨(fromZero_int (cell_inputs h) .output 0 i t).aemeasurable, fun q =>
    integrable_pow_abs_of_integrable_exp_mul one_ne_zero (he 1) (he (-1)) q⟩

end TetrominoDeposition.Cell
