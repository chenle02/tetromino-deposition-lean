/-
Le Chen. Inputs for the conditional path test at one positive fraction. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyTestTarget
public import TetrominoDeposition.Ages.ScoreSupplyClosure
public import TetrominoDeposition.Ages.ScoreSupplyQuantileClosure
public import TetrominoDeposition.Ages.ScoreSupplyLine
public import TetrominoDeposition.Ages.KernelProof

@[expose] public section

namespace TetrominoDeposition.Ages

universe v

/-- Choose the constants once and pass each diagram's score bounds
to the quantile implication on that same diagram. -/
theorem testSupply : TestSupply.{v} := by
  intro α hα a ha
  obtain ⟨c, C, hc, hC, hs⟩ := scoreBoundsSupply.{v} α hα a ha
  refine ⟨lineSupply, c, C, hc, hC, ?_⟩
  intro Ω _ X hx
  have hb := hs Ω X hx
  exact ⟨kernelSupply α lineSupply Ω X hx, quantilesSupply Ω X a c C hc hC hb, hb⟩

end TetrominoDeposition.Ages
