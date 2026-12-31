/-
Le Chen. Milestone 1a: the two halves of the variance bounds without hypotheses.
-/
module

public import TetrominoDeposition.Mix.PowerTarget
public import TetrominoDeposition.Mix.LogTarget
public import TetrominoDeposition.Mix.LogClosure
import TetrominoDeposition.Mix.UpperJoin
import TetrominoDeposition.Mix.LowerJoin
import TetrominoDeposition.Mix.PaySumClosure

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- E:power-upper: Var ≤ C t (1+αt)^(-2γ) with constants chosen before the fraction. -/
theorem powerUpper : PowerUpper.{v} := upper_from_pay paySum

/-- The logarithmic lower bound, with a constant chosen before the fraction. -/
theorem logLower : LogLower.{v} := lower_from_log uniformLog

end TetrominoDeposition.Mix
