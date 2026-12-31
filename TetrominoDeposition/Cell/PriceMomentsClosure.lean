/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.ExpectedPowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem priceMoments : PriceMoments := by
  constructor
  · intro m hm h2 a
    exact ⟨curvature_nonneg hm a,(le_abs_self _).trans (curvature_upper m h2 a)⟩
  intro α Ω _ P _ N B h t y hy
  exact ⟨integer_diff h t y,diff_power h t y,
    fun a => sub_nonneg.mpr (hinge_increasing h t hy 0 a),tie_sum h t y,
    fun _ hk h2 => price_expansion h t y hk h2⟩

end TetrominoDeposition.Cell
