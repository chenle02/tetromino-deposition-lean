/-
Le Chen. IV.3. Free diameter from the fixed cut and ordinary intervals. Book, Chapters 16
and 20.
-/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.CutTarget
public import TetrominoDeposition.Sh.CutMass.MeetingsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

universe u

/-- Apply IV.3 on a deterministic mesh. The free-list bound includes
the proof of the ordinary failure estimate required at each fixed cut. -/
def FreeDiameterFromCut : Prop :=
  Ramp.FixedCut.{u} → AnchorSlabCosts.{u} → FreeMotion.{u} → FreeDiameter.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
