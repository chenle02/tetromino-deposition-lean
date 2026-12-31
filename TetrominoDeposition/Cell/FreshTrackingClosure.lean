/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.FirstTrackingRun

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem freshTracking : FreshTracking.{v} := by
  intro α _ Ω _ P _ N M hc v H hH hr hp a q hq hk s w e E x y hw he hE hl j hj t A V F
  have hs : 0 < (s:ℝ) :=
    lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  have h := tracking_run hc hH hr hp hq hk hw he hE j hj x y (begin_budget hs hl e)
  exact ⟨failure_meas hc (track_le s j) (A t) (V t) y (V s y),
    h.trans ((trackingExpense H hH hr hp v (cell_convex hc) (cell_even hc)
      a w s e E hw hs he hE).2 q hq j)⟩

end TetrominoDeposition.Cell
