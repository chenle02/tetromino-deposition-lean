/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowPartition
public import TetrominoDeposition.Cell.WindowReader
public import TetrominoDeposition.Cell.SumRecords

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

universe v

theorem windowGain : WindowGain.{v} := by
  intro d L _ s t T hst htT α Ω _ P _ N B h y hy u b m R X E G
  have hm : MeasurableSet G :=
    read_three h d L hst htT (fun U V W => roomGain y u b (U ++ V ++ W))
  have e : E = ⋃ J : Tags y u b m,
      {ω | J.val.chosen (R t T ω) (R s t ω) (R 0 s ω)} :=
    event_cover hy u b m _ _ _
  rw [e]
  have hf (J : Tags y u b m) := read_three h d L hst htT J.val.chosen
  refine ⟨MeasurableSet.iUnion hf,hm,compare_union _ _ hf hm
    (tags_disjoint hy u b m _ _ _) (pair_nonneg _ _ _) ?_⟩
  intro J
  exact (record_mass h d L hst htT J.property.1).trans
    (measureReal_mono fun _ g => GapTag.success.earned g hy J.property)

end TetrominoDeposition.Cell
