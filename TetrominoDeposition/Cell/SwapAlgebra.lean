/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.SpliceAlgebra

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable (b c : Horizon)

lemma exchange_twice : Involutive (exchangeAt b) := by
  intro z
  simp only [exchangeAt,refill,splice_twice]

lemma exchange_commute : Function.Commute (exchangeAt b) (exchangeAt c) := by
  intro z
  simp only [exchangeAt,refill,splice_commute b c]

lemma fill_nested (h : c ≤ b) (z v : Copies) :
    fillAt b (exchangeAt c z) v = fillAt b z v := by
  simp only [fillAt,exchangeAt,refill,splice_nested b c _ _ _ h]

lemma fill_twice (z v w : Copies) : fillAt b (fillAt b z v) w = fillAt b z w := by
  simp only [fillAt,refill,splice_nested b b _ _ _ le_rfl]

lemma flip_fill (z v : Copies) :
    fillAt b (exchangeAt b z) v.swap = exchangeAt b (fillAt b z v) := by
  simp only [fillAt,exchangeAt,refill,Prod.fst_swap,Prod.snd_swap,
    splice_replace]
  simp only [splice_nested b b _ _ _ le_rfl]

end TetrominoDeposition.Cell
