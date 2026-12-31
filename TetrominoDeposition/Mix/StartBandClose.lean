/-
Le Chen. Closed: `StartBand` without hypotheses, from the proof of
`ExitBand` in `Mix.BandPhysical`.
-/
module

public import TetrominoDeposition.Mix.StartBand
public import TetrominoDeposition.Mix.BandPhysical

@[expose] public section

namespace TetrominoDeposition.Mix

/-- **Unit F0b.** The variance is of order t for α t ≤ 1, at every fraction. -/
theorem startBand.{w} : StartBand.{w} := startBand_of exitBand

end TetrominoDeposition.Mix
