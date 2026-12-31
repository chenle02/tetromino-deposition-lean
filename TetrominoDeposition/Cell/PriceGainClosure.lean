/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LimitGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem priceGain : PriceGain := by
  intro y hy u b
  constructor
  · intro d L _ w
    exact ⟨original_word d L _ w,enlarged_word d L _ w,
      dominates_box hy u b d L w,gain_nonneg hy u b d L w⟩
  · intro α Ω _ P _ N B h t
    have hi := diff_mean h t y u
    have hg := box_gain_avg h t hy u b
    exact ⟨hi.1,hi.2,hg.1,hg.2,hinge_increasing h t hy u b,hinge_zero h t y u⟩

end TetrominoDeposition.Cell
