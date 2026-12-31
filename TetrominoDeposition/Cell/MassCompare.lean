module

public import TetrominoDeposition.Cell.MassSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Combine the two cleared conditional inequalities at the join.
If the join has zero mass, modularity forces a zero mass on the left. -/
lemma compare_join {a b x y l k c d w : ℝ}
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (ax : a ≤ x) (by' : b ≤ y) (h : x * y = l * k)
    (hx' : a * k ≤ c * x) (hy' : b * k ≤ d * y) (hz : c * d ≤ k * w) :
    a * b ≤ l * w := by
  rcases hk.eq_or_lt with he | he
  · refine (mul_le_mul ax by' hb hx).trans ?_
    rw [h, ← he, mul_zero]
    exact mul_nonneg hl hw
  apply le_of_mul_le_mul_right _ (mul_pos he he)
  calc
    a * b * (k * k) = a * k * (b * k) := by ring
    _ ≤ c * x * (d * y) := mul_le_mul hx' hy' (mul_nonneg hb hk) (mul_nonneg hc hx)
    _ = c * d * (x * y) := by ring
    _ ≤ k * w * (x * y) := mul_le_mul_of_nonneg_right hz (mul_nonneg hx hy)
    _ = l * w * (k * k) := by rw [h]; ring

end TetrominoDeposition.Cell
