/- Le Chen. `UniformSetGain` (E:mix-n-g02-2) from one hypothesis, `ZeroExclusion`, proved in
Mix/SingleVarianceProof.lean: the gap gives the time near a tie and the range, and unit B5 gives
the gain for sets of prices. -/
module

public import TetrominoDeposition.Mix.SingleClosure
import TetrominoDeposition.Mix.SingleJoin
import TetrominoDeposition.Mix.LowerClosure
import TetrominoDeposition.Mix.ReturnEvery
import TetrominoDeposition.Mix.AgesInputs

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

/-- The gain for every set of prices, from the exclusion at α = 0. -/
theorem uniformSetGain_of_exclusion (excl : ZeroExclusion.{u}) : UniformSetGain.{u} :=
  have hg : UniformGap.{u} :=
    AgesAll.uniformGap_of_modulus uniformModulus (curvature_of_exclusion excl)
  have rate := rate_of_gap hg
  setGainSupply (touch_of_gap hg (uniformReturnSupplyEvery rate (lowerScoresSupplyEvery rate)))
    (range_of_gap hg)

end TetrominoDeposition.Mix
