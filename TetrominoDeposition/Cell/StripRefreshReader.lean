/-
Le Chen. Refreshing a child from a film in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRefreshTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

lemma readChild_meas (a l : Time) (v : SlideList) :
    Measurable (uncurry (readChild a l v)) := by
  have hx : Measurable (fun p : Film × Catalogue => tape p.1) :=
    tape_meas.comp measurable_fst
  have hr := prepend_record_meas a hx (prepend_record_meas l
    ((winds_meas (undoSlides v)).comp measurable_snd) ((resume_meas (a+l)).comp hx))
  exact hr.fst.prodMk (Measurable.of_eval fun _ => hr.snd.eval.snd)

lemma readChild_tape (a l : Time) (v : SlideList) (f g : Film) :
    readChild a l v f (tape g) =
      (frames (refreshChild a l v f g), flags (refreshChild a l v f g)) := by
  unfold readChild refreshChild
  rw [← tape_wind, ← renew_tape]
  rfl

end Chord

end TetrominoDeposition.Cell
