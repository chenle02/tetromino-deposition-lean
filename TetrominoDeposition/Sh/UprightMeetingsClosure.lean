/-
Le Chen. T:sh-order, I10i. V.2 and V.4 of P:sh-bar-count. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Frequent
public import TetrominoDeposition.Sh.UprightMeet.Common

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

theorem uprightMeetings.{u} : UprightMeetings.{u} where
  frequent hp _ _ hs := Upright.Trace.Meet.frequent hp hs
  common hp _ _ hs _ := Upright.Trace.Meet.common hp hs

end TetrominoDeposition.Sh
