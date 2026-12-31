/-
Le Chen. L:power-log for 0 < α ≤ 1, without hypotheses. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.SmallPay
public import TetrominoDeposition.Mix.PaySumClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- **L:power-log for 0 < α ≤ 1.** The constants are chosen before the fraction. -/
theorem uniformLog.{v} : UniformLog.{v} := uniformLog_of_pay paySum

end TetrominoDeposition.Mix
