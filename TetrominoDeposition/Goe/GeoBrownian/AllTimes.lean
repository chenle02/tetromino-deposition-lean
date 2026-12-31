/- Le Chen. The dyadic proofs with the time-one extension. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Dyadic
public import TetrominoDeposition.Goe.GeoTimeScaling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Goe.Geo

theorem limitDrift_of_strip (hm : RowMaximum) (hs : LatticeStrip) (hl : LimitStrip) :
    LimitDrift :=
  limitDrift_of_dyadic (Tilt.drift_dyadic hm hs hl)

theorem limitMean_of_strip (hm : RowMaximum) (hs : LatticeStrip) (hl : LimitStrip) :
    LimitMean :=
  limitMean_of_dyadic (Tilt.mean_dyadic hm hs hl)

theorem limitPair_of_strip (hm : RowMaximum) (hs : LatticeStrip) (hl : LimitStrip) :
    LimitPair :=
  limitPair_of_dyadic (Tilt.pair_dyadic hm hs hl)

end TetrominoDeposition.Goe.Geo
