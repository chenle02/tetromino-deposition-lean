/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.FollowTransform
public import TetrominoDeposition.Cell.ReadOffsets

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem parentSymmetries : ParentSymmetries := by
  intro n hn b s T h stay R w hw y l
  have hf := selected_spec hn (parents_legal n b s T h stay R) hw y
  exact ⟨fun d => follows_selected
    (follows_move d hf (move_parents hn b s T h stay R d)),
    follows_selected (follows_reverse hf (reverse_parents hn b s T h stay R))⟩

theorem readParentPaths : ReadParentPaths :=
  ⟨parentReaders,parentSymmetries⟩

end TetrominoDeposition.Cell
