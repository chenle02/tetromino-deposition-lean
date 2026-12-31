/-
Le Chen. A parent replacement erases every earlier replacement inside it. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFlagTarget
public import TetrominoDeposition.Cell.NestedTape

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripFlag

/-- Equality on actual films, including both boundaries of the parent. -/
lemma erase_child (t s h l : Time) (hs : h+l ≤ s) (v : SlideList) (f g r : Film) :
    refresh t s (refreshChild (t+h) l v f g) r = refresh t s f r := by
  let y := windFilm (undoSlides v) g
  let x := refresh (t+h) l f y
  have hp : early t x = early t f := by
    unfold x
    rw [refresh_refine, early_attach]
  have hq : late (t+s) x = late (t+s) f := by
    obtain ⟨d,rfl⟩ := exists_add_of_le hs
    rw [← add_assoc t (h+l) d, ← add_assoc t h l, ← late_add (t+h+l) d x,
      ← late_add (t+h+l) d f]
    unfold x
    rw [refresh_late]
  change attachFilm t x (attachFilm s r (late (t+s) x)) =
    attachFilm t f (attachFilm s r (late (t+s) f))
  rw [hq, ← attach_early t x, hp, attach_early]

end StripFlag

end TetrominoDeposition.Cell
