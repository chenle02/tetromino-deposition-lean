/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordDualityTarget
public import TetrominoDeposition.Cell.ScoreSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z : Board} {h : Profile ℝ} {i j y : ℤ} {v a : ℝ} {e : Bool}
  {n : Counts} {B : Bits} {Λ : Finset ℤ} {s t u : Time}
  {z : Key} {J : List Key} {w : Set Time}

def paid (Z : Board) (h : Profile ℝ) (i : ℤ) : Value := Z i + (h i : Value)

lemma paid_self (Z : Board) (h : Profile ℝ) (i : ℤ) (e : Bool) :
    paid (spread Z i e) h i = Z i + ((h i + 1 : ℝ) : Value) := by
  rw [paid,at_launch,add_assoc,add_comm (1:Value),WithBot.coe_add,WithBot.coe_one]

lemma paid_neighbor (Z : Board) (h : Profile ℝ) (hn : j = i-1 ∨ j = i+1) :
    paid (spread Z i true) h j = max (paid Z h j) (Z i + (h j : Value)) := by
  rw [paid,at_neighbor _ hn,← max_add_add_right,paid]

lemma paid_le_row (Z : Board) (h : Profile ℝ) (i : ℤ) (e : Bool) :
    Z i + ((h i + 1 : ℝ) : Value) ≤ paid Z (readRow (i,e) h) i := by
  apply add_le_add le_rfl
  apply WithBot.coe_le_coe.mpr
  simp only [readRow,ite_true]
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma paid_step_le (Z : Board) (h : Profile ℝ) (hn : j = i-1 ∨ j = i+1) :
    Z i + (h j : Value) ≤ paid Z (readRow (i,true) h) i := by
  apply add_le_add le_rfl
  apply WithBot.coe_le_coe.mpr
  simp only [readRow,ite_true]
  apply le_max_of_le_right
  rcases hn with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

end Competition

end TetrominoDeposition.Cell
