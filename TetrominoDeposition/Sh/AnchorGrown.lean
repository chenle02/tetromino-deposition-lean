/-
Le Chen. T:sh-order, SQ1 unit Q1, the join of its parts. Book, Chapter 20. Q0 and L1–L7 are
proved. The one named input left is K2b of the common chord, `Sh.Speed.Comparison`, which only
the concentration E:sh-equilibrium-3 uses.
-/
module

public import TetrominoDeposition.Sh.SpreadLower
public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Sh.AnchorMeeting.Proof
public import TetrominoDeposition.Sh.RingGain

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- **The first inequality of E1**, with no named input. -/
theorem anchorSpreadGrows : AnchorSpreadLower.{u} :=
  anchorSpreadLower anchorLayer anchorMeeting (anchorReassigns anchorLayer)
    (anchorRingGain anchorLayer)

/-- **E1**, from K2b alone. -/
theorem anchorGrown (hK : Speed.Comparison.{u}) : AnchorGrowth.{u} :=
  ⟨anchorSpreadGrows,anchorSpeeds,anchorConcentration anchorLayer hK⟩

end TetrominoDeposition.Sh
