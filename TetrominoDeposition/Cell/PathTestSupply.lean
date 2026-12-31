/-
Le Chen. Physical path test and allowance at a positive sticky fraction. Book, Chapters 14, 15
and 16.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyTestClosure
public import TetrominoDeposition.Cell.PhysicalTestClosure

@[expose] public section

namespace TetrominoDeposition.Cell

/-- The bridge needs one admissible band. Its upper endpoint works for
every positive fraction, including the fully sticky line. -/
theorem pathTest.{v} (α : unitInterval) (hα : 0 < (α : ℝ)) :
    PhysicalPathTest.{v} α ∧ PhysicalAllowance.{v} α := by
  have ha : (1/4 : ℝ) ∈ Set.Ioc (0 : ℝ) (1/4) := by constructor <;> norm_num
  exact physicalTestBridge α hα (1/4) ha (Ages.testSupply α hα (1/4) ha)

end TetrominoDeposition.Cell
