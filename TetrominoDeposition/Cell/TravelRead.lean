/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RouteLabels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race} {m : ℕ}
lemma travel_marks (d : ℤ) (p : Race) (x : Fin m → Label L) (i : Fin m) :
    (travel d p x i).2 = (x i).2 := by
  induction m generalizing p with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [travel_head]; rfl
    | succ i => rw [travel_tail]; exact ih _ _ _

lemma travel_labels (d : ℤ) (p : Race) (x : Fin m → Label L) :
    (List.ofFn (travel d p x)).map (locateLabel d) = moved d L p ((List.ofFn x).map (decode d)) := by
  induction m generalizing p with
  | zero => simp [moved]
  | succ m ih =>
    simp only [List.ofFn_succ, List.map_cons, moved, travel_head, travel_tail,
      reroute_at d p]
    rw [ih (boxSend d L p (decode d (x 0)))]
    rfl

end Competition

end TetrominoDeposition.Cell
