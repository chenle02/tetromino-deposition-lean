/- Le Chen. T:exit-up. The first small exit of the variance ratio is upward. -/
module

public import TetrominoDeposition.Later.ExitUp.Target
import TetrominoDeposition.Later.ExitUp.Clock
import TetrominoDeposition.Later.ExitUp.LocalIncrements
import TetrominoDeposition.Later.ExitUp.RatioLimits
import TetrominoDeposition.Later.ExitUp.GaussianMaximum
import TetrominoDeposition.Later.ExitUp.RateError
import TetrominoDeposition.Later.ExitUp.CurvatureFromSteps
import TetrominoDeposition.Later.ExitUp.ExitsFromRatios
import TetrominoDeposition.Later.ExitUp.FromParts

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Later.Crossover

open Parts

theorem exitUp.{u} : ExitUp.{u} :=
  fromParts clockTransfer localIncrements ratiosFromMoments gaussianMaximum errorFromGaussian curvatureFromSteps exitsFromRatios

end TetrominoDeposition.Later.Crossover
