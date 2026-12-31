/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.SwapTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable (b c : Horizon) (x y z : RecordZ)

lemma splice_twice : splice b (splice b x y) (splice b y x) = x := by
  funext p t
  simp only [splice,min_assoc,min_self]
  omega

lemma splice_nested (h : c ≤ b) : splice b (splice c x y) z = splice b x z := by
  funext p t
  simp only [splice,min_assoc,min_eq_right (h p)]
  omega

lemma splice_commute :
    splice b (splice c x y) (splice c y x) =
      splice c (splice b x y) (splice b y x) := by
  funext p t
  simp only [splice,min_assoc,min_comm (b p) (c p)]
  omega

lemma splice_replace (v : RecordZ) :
    splice b (splice b x y) (splice b z v) = splice b x v := by
  funext p t
  simp only [splice,min_assoc,min_self]
  omega

end TetrominoDeposition.Cell
