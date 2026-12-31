/-
Le Chen. Refreshing a child from a film in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRefreshReader
public import TetrominoDeposition.Cell.UndoWinds
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma refreshChild_mp (hc : MarkedClocks α ρ frames flags) (a l : Time) (v : SlideList) :
    MeasurePreserving (uncurry (refreshChild a l v)) (ρ.prod ρ) ρ :=
  (refresh_mp hc a l).comp ((MeasurePreserving.id ρ).prod (winds_mp hc (undoSlides v)))

lemma refreshChild_recover (a l : Time) (v : SlideList) (f : Film) :
    refreshChild a l v f (windFilm v (late a f)) = f := by
  rw [refreshChild, undo_wind, refresh, ← late_add, attach_late, attach_late]

lemma readChild_ready (hc : MarkedClocks α ρ frames flags) (a l : Time) (v : SlideList) :
    ∀ᵐ f ∂ρ, ∀ᵐ g ∂ρ, good (readChild a l v f (tape g)).1 ∧
      exactDepth (readChild a l v f (tape g)).1 := by
  have h := (refreshChild_mp hc a l v).quasiMeasurePreserving.ae (film_ready hc)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with f hf
  filter_upwards [hf] with g hg
  rw [readChild_tape]
  exact hg

end Chord

end TetrominoDeposition.Cell
