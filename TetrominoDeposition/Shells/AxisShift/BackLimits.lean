/-
Le Chen. Left limits of the count read across the old origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Reversed

@[expose] public section
noncomputable section

open Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.AxisShift

open Graphical

variable {n m : Counts} {a t : Time}

/-- Looking from the right at the old time sees its full count. -/
lemma approach_above (hn : regular n) (i : ℤ) (r : Time) :
    Tendsto (leftLim (n i)) (𝓝[>] r) (𝓝 (n i r)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hn i).2.2.1.isRightContinuous r).tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hn i).2.1.le_leftLim hs
  · exact Eventually.of_forall fun _ => (hn i).2.1.leftLim_le le_rfl

lemma back_prefix_left (hn : regular n) (hm : regular m) (ht : 0 < t)
    (h : t ≤ a) (i : ℤ) :
    leftLim (back a n m i) t = leftLim (n i) a - n i (a-t) := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hc : Continuous (fun s : Time => a-s) := by fun_prop
  have hd : Tendsto (fun s => a-s) (𝓝[<] t) (𝓝[>] (a-t)) :=
    hc.continuousWithinAt.tendsto_nhdsWithin (fun _ hs => tsub_lt_tsub_left_of_le h hs)
  have hg : Continuous (fun k : ℕ => leftLim (n i) a - k) := continuous_of_discreteTopology
  apply leftLim_eq_of_tendsto
  refine ((hg.tendsto _).comp ((approach_above hn i (a-t)).comp hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (back_prefix hm ((le_of_lt hs).trans h) i).symm

lemma back_beyond_left (hn : regular n) (hm : regular m) (h : a < t) (i : ℤ) :
    leftLim (back a n m i) t = leftLim (n i) a + leftLim (m i) (t-a) := by
  have := nhdsLT_neBot_of_exists_lt ⟨a,h⟩
  have hc : Continuous (fun s : Time => s-a) := by fun_prop
  have hd : Tendsto (fun s => s-a) (𝓝[<] t) (𝓝[<] (t-a)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc.continuousWithinAt ?_
    filter_upwards [Ioo_mem_nhdsLT h] with s hs
    exact tsub_lt_tsub_right_of_le hs.1.le hs.2
  have hg : Continuous (fun k : ℕ => leftLim (n i) a + k) := continuous_of_discreteTopology
  apply leftLim_eq_of_tendsto
  refine ((hg.tendsto _).comp (((hm i).2.1.tendsto_leftLim (t-a)).comp hd)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h] with s hs
  exact (back_beyond hn hs.1.le i).symm

end TetrominoDeposition.Shells.AxisShift
