/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.SpeedLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Concatenation for both choices of the fixed end, a uniform
lower deviation bound and convergence in mean for real durations. -/
theorem lineSpeedLower.{u} : LineSpeedLower.{u} := by
  refine ⟨blockLower,?_⟩
  intro μ _ Ω _ P _ N B h side u
  obtain ⟨hl,hu⟩ := speed_bounds h side u
  exact ⟨hl,hu,lower_deviation h side u,fun z =>
    ⟨ratio_integrable h side u z,mean_limit h side u z⟩⟩

end TetrominoDeposition.Cell
