/-
Le Chen. Refreshing a child from a film in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRefreshLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord

/-- Unwind the replacement, splice the child and read off its counts and bits. -/
theorem stripRefresh : StripRefresh := by
  intro α ρ _ hc a l v R X
  have hr := readChild_meas a l v
  refine ⟨hr, fun f => ?_, refreshChild_mp hc a l v, readChild_tape a l v,
    refreshChild_recover a l v, ?_, readChild_ready hc a l v⟩
  · exact hr.comp (measurable_const (a := f) |>.prodMk measurable_id)
  · intro f g h
    exact refresh_overwrite a l f (windFilm (undoSlides v) g) (windFilm (undoSlides v) h)

end TetrominoDeposition.Cell
