/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.RepeatDecay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem repeatTail : RepeatTail.{v} := by
  intro α β δ ha hβ Ω _ P _ N B R h hr D r T _ u O ho hO y l hl k hd b hb hs
  exact (visits_order ho (Subset.refl _) hl).tail ha h hr hO hβ δ hd hb hs

end TetrominoDeposition.Cell
