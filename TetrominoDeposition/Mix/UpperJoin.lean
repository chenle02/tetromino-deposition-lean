/-
Le Chen. The join for the upper half of T:single-variance of plan (c): E:power-upper from `PaySum`,
the one remaining input. The other inputs are proved: `uniformScore` (F1), `uniformChord` and
`edgeMoments` (F3) and `startBand` (F0b).
-/
module

public import TetrominoDeposition.Mix.PowerUpper
public import TetrominoDeposition.Mix.GrowthClosure
import TetrominoDeposition.Mix.ScoreBias
import TetrominoDeposition.Mix.ChordClosure
import TetrominoDeposition.Mix.Edge.Close
import TetrominoDeposition.Mix.StartBandClose

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- Statement A from the gain at each price. -/
theorem growth_from_pay (h : PaySum.{v}) : UniformGrowth.{v} := growth_of_pay h uniformScore

/-- Statement B from the gain at each price. -/
theorem strict_from_pay (h : PaySum.{v}) : UniformStrict.{v} :=
  strict_of (growth_from_pay h) edgeMoments uniformScore

/-- Statement C from the gain at each price. -/
theorem saving_from_pay (h : PaySum.{v}) : UniformSaving.{v} :=
  saving_of (strict_from_pay h) uniformChord

/-- **Statement D, the upper half,** from the gain at each price. -/
theorem upper_from_pay (h : PaySum.{v}) : PowerUpper.{v} := upper_of (saving_from_pay h) startBand

end TetrominoDeposition.Mix
