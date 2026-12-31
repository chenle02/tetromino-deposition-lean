module

public import TetrominoDeposition.Cell.DirectionTarget

@[expose] public section

namespace TetrominoDeposition.Cell.Direction

/-- Compare the two tilted winning offers with a flat winner. -/
lemma signed_gain {f p m h z K : ℝ} (hg : 2*f + K/2 < p+m) :
    K/4 < p-f-h*z ∨ K/4 < m-f+h*z := by
  by_contra! hle
  linarith [hle.1, hle.2]

/-- The tilted winner travels past the flat winner in the selected direction.
The ordinary score of the tilted winner is bounded by the flat score. -/
lemma endpoint_gap {f q h Y z K : ℝ} (hflat : q ≤ f)
    (hgain : K/4 < q+h*Y-f-h*z) :
    K/4 < h*(Y-z) := by
  linarith [show h*(Y-z) = h*Y-h*z by ring]

/-- The flat winner is a test offer at the tilted slope. -/
lemma tilted_loss {f q h Y z : ℝ} (hwin : f+h*z ≤ q+h*Y) :
    f-q ≤ h*(Y-z) := by
  linarith [show h*(Y-z) = h*Y-h*z by ring]

/-- Once continuations are exchanged, the tilted test at the second
output pays for the loss at the first. Rewards are in physical units. -/
lemma exchanged_loss {q q' swapped swapped' flat other h Y offer : ℝ}
    (hkeep : swapped+swapped' = q+q')
    (htilt : swapped'+h*Y ≤ other+q')
    (hdef : offer = q+h*Y-flat) :
    flat - swapped ≤ other-offer := by
  linarith

end TetrominoDeposition.Cell.Direction
