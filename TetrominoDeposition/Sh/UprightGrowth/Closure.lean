/- Le Chen. I1, P:sh-bar. Combine the two parts of the upright growth proof. -/
module

public import TetrominoDeposition.Sh.UprightGrowth.FromMeeting
public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Closure

@[expose] public section

namespace TetrominoDeposition.Sh

open Upright.Growth

universe u

theorem uprightGrowth : UprightGrowth.{u} :=
  growthOfMeeting barOptimal barReader barMeeting

end TetrominoDeposition.Sh
