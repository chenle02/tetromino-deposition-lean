/-
Le Chen. P:sh-chord U2. Full moment decay and both extreme supporting slopes. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Reflection

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe w

/-- B5. The right-edge calculation is uniform in the horizon.
The extreme chord conclusion covers both orientations. -/
theorem ChordEdge.fullMoment : ChordEdge.FullMoment.{w} :=
  ⟨fun _ _ hμ _ _ _ _ _ _ hc h₁ h₂ => ChordEdge.FullMoment.right hμ hc h₁ h₂,
    ChordEdge.FullMoment.extreme⟩

/-- E:sh-chord-2. The norm constant precedes the choice of marked clock model. -/
theorem chordExtreme : ChordExtreme.{w} := ChordEdge.fullMoment.{w}.2

end TetrominoDeposition.Sh
