/- Le Chen. V.1. Narrow-bin loss from SQ1 V1–V3. Book, Chapters 16 and 20. Statement only. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.AnchorDurationsTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

universe u

/-- The square spatial moments, inverse scale and duration comparisons supply the local minimum
and exponential bound. -/
def BinLossFromInputs : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} → AnchorDurations.{u} → BinLoss.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
