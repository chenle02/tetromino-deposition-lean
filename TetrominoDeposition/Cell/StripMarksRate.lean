/-
Le Chen. Marks in independent children at fixed parent exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMarksTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMarks

/-- Divide the one-strip square estimate by the squared threshold.
The base exponent is 4 + 40 − 300. -/
lemma rate {A S : ℝ} {r : ℕ} (ha : 0 < A) (hs : 0 < S)
    (hr : A^300 ≤ 2*(r:ℝ)+1) :
    4*(A^2*S)^2 / (2*(r:ℝ)+1) ≤ (A^(-(20:ℝ))*S)^2 * (4*A^(-(256:ℝ))) := by
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hr).trans_eq ?_
  rw [Real.rpow_neg ha.le, Real.rpow_neg ha.le, Real.rpow_ofNat, Real.rpow_ofNat]
  field_simp

end StripMarks

end TetrominoDeposition.Cell
