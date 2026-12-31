/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ShiftedVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

lemma short_distance (hv : ConvexOn ℝ univ v) (hV : 1 < V)
    (hl : 0 < l) (hh : 0 < h)
    (hm : |m| ≤ V-1) (hmin : objective v l X m = bestValue v V l X)
    (hd : sSup (nearSlopes v V l X h)-sInf (nearSlopes v V l X h) ≤ r)
    (hy : |y-m| ≤ r) (hx : x ∈ Icc (-V) V) :
    |x-y| * h ≤ r*(2*h+tiltLoss v V l X x) := by
  have ha : 0 < V := by linarith
  have he : m ∈ nearSlopes v V l X h :=
    ⟨abs_le.mp (by linarith : |m| ≤ V),by linarith⟩
  have hg := loss_nonneg hv ha l X hx
  have ht := level_distance hv ha hl hh hx he
  rw [abs_sub_comm y m] at hy
  linarith only [ht,mul_le_mul_of_nonneg_right hd (add_pos_of_pos_of_nonneg hh hg).le,
    mul_le_mul_of_nonneg_right hy hh.le,mul_le_mul_of_nonneg_right (abs_sub_le x m y) hh.le]

lemma shift_penalty {L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (ht : |x-y| * h ≤ r*(2*h+L)) (hz : |Z-θ*X| ≤ 3*θ*l)
    (hl : 0 < l) (hθ : 0 < θ) (hr : 12*θ*l*r ≤ h) :
    -(2*h+L)/4 ≤ (x-y)*(Z-θ*X) := by
  refine le_trans ?_ (neg_abs_le _)
  rw [abs_mul]
  apply le_of_mul_le_mul_right _ hh
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*θ*l by positivity),
    mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg (x-y)) hh.le),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ 2*h+L by positivity)]

end Chord

end TetrominoDeposition.Cell
