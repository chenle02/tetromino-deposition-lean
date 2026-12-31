/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceCostSeries
public import TetrominoDeposition.Cell.TrackingBudgetStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem trackingExpense : TrackingExpense := by
  intro P hP ht hp v hv hf a w s e E hw hs he hE D
  have hd : 0 ≤ D := by
    have hu := envelope_nonneg hP hw hs v e
    unfold D pieceBound
    positivity
  refine ⟨?_,fun _ hq n => piece_series hd hp hq n⟩
  intro l X hl hl' h hm y hy
  have hh := tolerance_pos he hl hs
  have hj := tolerance_le he hl hl'
  obtain ⟨hn,hi⟩ := test_band hv hw hl hh hj hE hm hy
  have hu := test_interior hw hh he hE hn
  have hb := piece_width_le hv hf hw hu hl hl' hh he hE hi
  exact ⟨hu,hn,hb,piece_expense hP ht hw hu hl hl' he hE hn hb⟩

theorem trackingCost : TrackingCost :=
  ⟨trackingBudget,trackingExpense⟩

end TetrominoDeposition.Cell
