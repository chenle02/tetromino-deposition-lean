/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.VisitAward
public import TetrominoDeposition.Cell.RepeatReaders

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

theorem repeatGain : RepeatGain := by
  intro Λ r T _ u δ p hp x J
  let h := (readBox_spec hp Λ r T J).mpr rfl
  have he := coupled_clocks (p:=p) h hp δ u x
  dsimp only [proposalData]
  intro t ht y
  have hv := he.compare ht y
  refine ⟨hv.1,hv.2,?_⟩
  intro hs hm l hl hb
  exact (accept_repeats (p:=p) (x:=x) (u:=u) (δ:=δ) h hp hs).gain ht hm hl hb

theorem pathRepeats : PathRepeats :=
  ⟨repeatReaders,repeatGain⟩

end TetrominoDeposition.Cell
