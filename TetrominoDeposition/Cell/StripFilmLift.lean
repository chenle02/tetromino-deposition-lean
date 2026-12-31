/-
Le Chen. Exterior cancellation tested on physical clock paths. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFilmTarget
public import TetrominoDeposition.Cell.RowChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Splice entire site rows. The count path and the bits at a site come
from the same film, so the result belongs to the subtype at every input. -/
def spliceRows (S : Set ℤ) (p : Film × Film) : Film := by
  refine ⟨takeRows S (tape p.1) (tape p.2), ?_, ?_⟩
  · intro i
    by_cases h : i ∈ S
    · simpa only [takeRows, ite_eq_left h] using p.1.property.1 i
    · simpa only [takeRows, ite_eq_right h] using p.2.property.1 i
  · intro z
    by_cases h : z.1 ∈ S
    · simpa only [takeRows, ite_eq_left h] using p.1.property.2 z
    · simpa only [takeRows, ite_eq_right h] using p.2.property.2 z

lemma spliceRows_tape (S : Set ℤ) (p : Film × Film) :
    tape (spliceRows S p) = takeRows S (tape p.1) (tape p.2) := rfl

lemma spliceRows_meas (S : Set ℤ) : Measurable (spliceRows S) := by
  have h : Measurable (fun p : Film × Film => takeRows S (tape p.1) (tape p.2)) :=
    (select_meas S).comp ((tape_meas.comp measurable_fst).prodMk
      (tape_meas.comp measurable_snd))
  exact h.subtype_mk

end Chord

end TetrominoDeposition.Cell
