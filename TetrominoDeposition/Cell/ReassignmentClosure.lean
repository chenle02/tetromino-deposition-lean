/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.TravelRead
public import TetrominoDeposition.Cell.LabelAtom

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem reassignment : Reassignment := by
  intro L _ d
  refine ⟨fun _ => box_assign_inside,fun _ _ => moved_inside,fun p m => ?_⟩
  let σ : Equiv.Perm (Fin m → Label L) :=
    Equiv.ofBijective (travel d p) (Finite.injective_iff_bijective.mp (travel_inj d p))
  exact ⟨σ,fun x => ⟨travel_labels d p x,travel_marks d p x⟩,
    fun α => label_perm α σ (travel_marks d p)⟩

end TetrominoDeposition.Cell
