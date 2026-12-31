/-
Le Chen. Uniform upper quantiles on compact intervals of durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyQuantileBounds
public import TetrominoDeposition.Cell.FirstWinner
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages

open Graphical Cell ScoreSupply

universe v

/-- The stay at the origin controls the lower tail after subtracting
drift. Integrability and the speed bound control the upper quantile. -/
theorem quantilesSupply : QuantilesSupply.{v} := by
  intro Ω _ X a c C _ _ hs u hu δ hδ r hr
  let B := r * (|X.speed u| + |X.drift|)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨max B ((2*B+1)/δ), ?_⟩
  intro p hp
  obtain ⟨hi,hm,_⟩ := (hs.1 u hu).1 p hp.1
  apply bounded_threshold (X.score 0 p u 0) hi _ _ hb hδ
  · filter_upwards [search_event X.clocks.1] with ω hw
    have hd : X.drift * p ≤ B := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hp.1).trans
        (mul_le_mul hp.2 (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) hr)
    rw [Diagram.score]
    have hpos := mul_nonneg X.d_pos.le (show 0 ≤ lineScore (X.N ω) (marks (X.B ω))
        0 (X.slab 0 p) .output (u/X.d) from lineScore_nonneg hw.1 hw.2)
    linarith
  · exact hm.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hp.1).trans
      (mul_le_mul hp.2 (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) hr))

end TetrominoDeposition.Ages
