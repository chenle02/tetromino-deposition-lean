/-
Le Chen. P:sh-chord A3, Chapter 20. The first projection of Sh.Link.RangesForJar. Adapted from
Cell/PartitionRangesClosure.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Good

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

open MarkRanges

/-- L:power-range-tests and L:power-ranges for marks of an interacting jar. -/
theorem markRanges.{w} : MarkRanges.{w} := by
  intro μ _ hμ Ω _ P _ N M hc o v a κ c ha hc' hκ hm
  refine ⟨200000,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2040000:ℝ)] with X hX
  intro A R q
  have hq : 8 ≤ q := (moment_large (K:=1) (ζ:=1) (by linarith : 204000 ≤ X)).1
  obtain ⟨C,hC,hu⟩ := score_tail hc hμ (add_pos_of_nonneg_of_pos (abs_nonneg o) ha)
    (by norm_num : (0:ℝ) < 1/1000) (by linarith : 0 < 10000*q+2)
  filter_upwards [epochs hc hμ ha hc' hq hκ hm,
    cutoff v a R,tp_grows (by norm_num : (0:ℝ) < 1) C] with T hwindow ht hct
  intro K ζ hK hz hz' H hk b r hb S W π s hs
  have hf := window_data (Track.convex (speed_convex hc .output) o) hX hK hz hz' ht hb hs
  have ho := hf.ord
  have hl : Estimates P N M H (velocity P N M) o a T q :=
    ⟨hwindow H ho.valid ho.tau ho.piece hk, C,hct,hC,hu⟩
  refine ⟨level_zero_jar hc hf hl,?_⟩
  intro ν hν j hj L hL
  exact grid_good_set_jar hc hf hl hk hν hj (grid_count ht.time ho.period hs.1 hL.2)

end TetrominoDeposition.Sh.Link
