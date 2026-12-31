/-
Le Chen. Displacement cost of the first piece at a restart. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ShiftBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

/-- Half the displacement penalty pays for the signed box change.
The other half is retained on the remaining path of duration q−p. -/
lemma guard_cost {l B ξ p q v a b z : ℝ} {F : Finset ℤ} {i j x y : ℤ}
    (hl : 0 < l) (hB : 0 < B) (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l)
    (hy : y ∈ F) (hx : x ∈ shiftBox F (B/l) (ξ*p) j)
    (hb : b - p*v + l*|(x:ℝ)-y-ξ*p| ≤ 6*B)
    (hz : z*B < (a+b) - q*v + (l/2)*|(i:ℝ)-y-ξ*q|) :
    (z-7 + |(j:ℝ)|/2)*B < a - (q-p)*v + (l/2)*|(i:ℝ)-x-ξ*(q-p)| := by
  have hp := mul_le_mul_of_nonneg_right (shiftBox_penalty hF hx hy) hl.le
  rw [mul_assoc, div_mul_cancel₀ _ hl.ne'] at hp
  have ht : |(i:ℝ)-y-ξ*q| ≤ |(i:ℝ)-x-ξ*(q-p)| + |(x:ℝ)-y-ξ*p| := by
    rw [show (i:ℝ)-y-ξ*q = ((i:ℝ)-x-ξ*(q-p)) + ((x:ℝ)-y-ξ*p) by ring]
    exact abs_add_le _ _
  linarith only [hB, hb, hz, hp, mul_le_mul_of_nonneg_left ht hl.le]

end TetrominoDeposition.Ages.Diagram
