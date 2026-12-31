/-
Le Chen. Fourth moment of a spatial average with independence within colours. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ColourMoment.Average
public import TetrominoDeposition.Ring.ColourMoment.Independent

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

/-- Apply the independent sum bound within each class and Minkowski across them. -/
theorem colourMoment.{u} : ColourMoment.{u} := by
  intro L _ k colour Ω _ P _ X h hh hm hz hn s hi
  have hb := fun c => ColourMoment.colour_sum X hh hm hz hn (s c) (hi c)
  exact ⟨hb, ColourMoment.average colour X hh hb⟩

end TetrominoDeposition.Ring
