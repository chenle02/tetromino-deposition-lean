/- Le Chen. `BrownianStrict` (P:power-strict at α = 0) from one hypothesis, `ZeroExclusion`, proved
in Mix/SingleVarianceProof.lean. The chord common to all fractions is proved (unit F4), and so are
the tails and the paths of the rays at α = 0. -/
module

public import TetrominoDeposition.Mix.BrownianStrictClose
public import TetrominoDeposition.Mix.ZeroRays
import TetrominoDeposition.Mix.UpperJoin
import TetrominoDeposition.Mix.PaySumClosure

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

theorem brownianStrict_of_exclusion (excl : ZeroExclusion.{u}) : BrownianStrict.{u} :=
  brownianStrict_of (rays_of_exclusion excl) (strict_from_pay paySum)

end TetrominoDeposition.Mix
