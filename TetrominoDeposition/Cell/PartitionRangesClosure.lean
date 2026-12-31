/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LevelZero

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem partitionRanges : PartitionRanges.{v} := by
  intro α hα Ω _ P _ N M hc v a c ha hc' ha' hm
  refine ⟨200000,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2040000:ℝ)] with X hX
  intro A R q
  have hq : 8 ≤ q := (moment_large (K:=1) (ζ:=1) (by linarith : 204000 ≤ X)).1
  obtain ⟨C,hC,hu⟩ := score_power_tail hc hα ha
    (by norm_num : (0:ℝ) < 1/1000) (by linarith : 0 < 10000*q+2)
  filter_upwards [window_epochs hc hα ha hc' hq ha' hm,
    range_cutoff v a R,tp_grows (by norm_num : (0:ℝ) < 1) C] with T hwindow ht hct
  intro K ζ hK hz hz' H hk b r hb S W π s hs
  have hf := window_frame (cell_convex hc) (cell_even hc) hX hK hz hz' ht hb hs
  have ho := hf.ord
  have hl : RangeLaw P N M H v a T q :=
    ⟨hwindow H ho.valid ho.tau ho.piece hk, C,hct,hC,hu⟩
  refine ⟨level_zero hc hf hl,?_⟩
  intro ν hν j hj L hL
  exact grid_good_set hc hf hl hk hν hj (grid_count ht.time ho.period hs.1 hL.2)

end TetrominoDeposition.Cell
