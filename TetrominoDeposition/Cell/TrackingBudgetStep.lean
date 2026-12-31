/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceTolerance
public import TetrominoDeposition.Cell.ChordGeometryClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

end Chord

open Chord

theorem trackingBudget : TrackingBudget := by
  intro v hv a w s e E l X hw he _ hl hs h hm p Z hZ t d
  have hh : 0 < h := tolerance_pos he hl (hl.trans_le hs)
  have ha := (abs_nonneg w).trans_lt hw
  have hu : w ∈ Icc (-a) a := abs_le.mp hw.le
  obtain ⟨_,hb,hc⟩ := trackingStep v hv a l X h share ha hl hh share_pos
    (by norm_num [share]) w p Z hu hZ.1 hZ.2.1 hZ.2.2.1 hZ.2.2.2
  have hd : d ≤ (1-share/4)*h := tolerance_next he hl (hl.trans_le hs)
  exact ⟨by linarith only [hm,hc,hd],by linarith only [hb,hd]⟩

end TetrominoDeposition.Cell
