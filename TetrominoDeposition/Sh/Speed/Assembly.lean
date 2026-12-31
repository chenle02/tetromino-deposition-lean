/- Le Chen. E:sh-chord-6 for every jar with positive clock. -/
module

public import TetrominoDeposition.Sh.Speed.Target
import TetrominoDeposition.Sh.Speed.LaunchProof
import TetrominoDeposition.Sh.Speed.GeneratorProof
import TetrominoDeposition.Sh.Speed.MomentProof
import TetrominoDeposition.Sh.Speed.ComparisonProof

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Sh.Speed

/-- K2b. The launch estimate and generator yield the centered exponential
moments used in the normalized comparison. -/
theorem comparison.{w} : Comparison.{w} :=
  comparisonFromMoments (momentsFromGenerator launchControl generatorSupply)

end TetrominoDeposition.Sh.Speed
