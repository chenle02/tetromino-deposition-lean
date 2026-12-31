/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.BoundWinnerMove

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

def shiftTowards (m r X : ℝ) := if 0 ≤ X then m+r else m-r

lemma shift_distance (hr : 0 < r) (m X : ℝ) :
    |shiftTowards m r X-m| ≤ r := by
  unfold shiftTowards
  split
  · rw [add_sub_cancel_left,abs_of_pos hr]
  rw [show m-r-m = -r by ring,abs_neg,abs_of_pos hr]

lemma shifted_velocity (hl : 0 < l) (hh : 0 < h) (hr : 0 < r)
    (hθ : 0 < θ) (hu : θ ≤ 1/13) (hb : 4*θ ≤ b) (hX : |X| ≤ b*l)
    (hz : |Z| ≤ 2*θ*l)
    (he : -2*θ*h ≤ (shiftTowards m r X-m)*(Z-θ*X)) :
    |X-Z| ≤ b*((1-θ)*l) + 12*θ*h/r := by
  have hp : 0 < 1-θ := by linarith
  have hd : 2*θ*l ≤ b*((1-θ)*l) := by
    have ht : 2*θ ≤ 4*θ*(1-θ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right
      (ht.trans (mul_le_mul_of_nonneg_right hb hp.le)) hl.le]
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hX).1 hp.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hX).2 hp.le
  have h₃ := abs_le.mp hz
  have h₄ : 0 < 12*θ*h/r := by positivity
  rw [abs_le]
  unfold shiftTowards at he
  split at he
  · next hs =>
    refine ⟨by linarith,?_⟩
    rw [← sub_le_iff_le_add',le_div_iff₀ hr]
    linarith only [he,mul_le_mul_of_nonneg_right h₂ hr.le,mul_pos hθ hh]
  next hs =>
    refine ⟨?_,by linarith⟩
    rw [neg_le,← sub_le_iff_le_add',le_div_iff₀ hr]
    linarith only [he,mul_le_mul_of_nonneg_right h₁ hr.le,mul_pos hθ hh]

end Chord

end TetrominoDeposition.Cell
