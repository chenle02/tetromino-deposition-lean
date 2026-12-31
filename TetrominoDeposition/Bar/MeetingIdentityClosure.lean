/-
Le Chen. The second identity of P:sh-bar-price for the upright bar, with no premise: the join
of units 1 to 14 needed only the selected parent of unit 4, and that is proved. Edge-first
contact, as in T:sh-order. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.BarIdentities
public import TetrominoDeposition.Bar.ParentProof

@[expose] public section

namespace TetrominoDeposition.Bar

universe u

/-- The second identity of P:sh-bar-price, in every universe. -/
theorem barMeetingIdentity : BarMeetingIdentity.{u} :=
  barMeetingIdentity_of_selection barParentSelection

end TetrominoDeposition.Bar
