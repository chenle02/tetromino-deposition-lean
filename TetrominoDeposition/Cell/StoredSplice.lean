/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.HalfSwap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable (b : Horizon) {x y : ClockField}

lemma glue_splice (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) :
    storeField (glue b (through b y, restart b x)) =
      splice b (storeField x) (storeField y) := by
  funext p t
  rcases le_total t (b p) with ht|ht
  · simp [storeField,glue,restart,through,splice,min_eq_left ht,tsub_eq_zero_of_le ht]
  · simp [storeField,glue,restart,through,splice,min_eq_right ht,add_tsub_cancel_of_le ht,
      Int.ofNat_sub ((hx p).2 ht)]

lemma half_stored (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p))
    (hy : ∀ p, y p 0 = 0 ∧ Monotone (y p)) :
    Prod.map storeField storeField (rawSwap b (x,y)) =
      halfSwap b (storeField x,storeField y) :=
  Prod.ext (glue_splice b hx) (glue_splice b hy)

end TetrominoDeposition.Cell
