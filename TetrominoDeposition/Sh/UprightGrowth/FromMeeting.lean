/-
Le Chen. I1, all clauses from the three L1–L2 statements.
-/
module

public import TetrominoDeposition.Sh.UprightGrowth.SpreadLower
public import TetrominoDeposition.Sh.UprightGrowth.Concentration

@[expose] public section

namespace TetrominoDeposition.Sh.Upright.Growth
universe u

theorem growthOfMeeting (ho : BarOptimal) (hr : BarReader.{u}) (hm : BarMeeting.{u}) :
    UprightGrowth.{u} :=
  ⟨spreadLower anchorLayer hm (barHinge anchorLayer) (barRingGain ho hr anchorLayer),
    speedShape, concentration⟩

end TetrominoDeposition.Sh.Upright.Growth
