/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripTravel

lemma total {n W : ℕ} {w : ℝ} (hw : 0 < w) (hW : w ≤ W)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((∑ i, stripAllowance W (d i)):ℝ) ≤ 7 * ∑ i, (1 + d i/w) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := div_nonneg (hd i) (hw.le.trans hW)
  have hdw := div_le_div_of_nonneg_left (hd i) hw hW
  unfold stripAllowance
  push_cast
  linarith [Nat.ceil_lt_add_one h]

end StripTravel

end TetrominoDeposition.Cell
