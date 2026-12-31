/-
Le Chen. Free segments with both endpoints indexed by launch occurrences. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Read

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Diameter (Occurrence Action Script readHistory LayerRead readDecision read_site
  layer_before layer_after read_post read_reward)
open Graphical (test_const test_forall test_imp)

/-- Equal endpoint times are allowed. The lower cut is before the launch
and the upper cut is after the launch. -/
abbrev SegmentCode := Occurrence × Occurrence × Script

def freeSegment (i : SegmentCode) (X : AxisZ) : History :=
  readHistory (before (i.1.stamp X)) (after (i.2.1.stamp X)) i.2.2 X

lemma segment_first (i : SegmentCode) : LayerRead (fun X => (freeSegment i X).first) :=
  layer_before i.1.stamp_meas

lemma segment_last (i : SegmentCode) : LayerRead (fun X => (freeSegment i X).last) :=
  layer_after i.2.1.stamp_meas

/-- Only the script is used to evaluate a site or the reward. -/
lemma segment_site (i : SegmentCode) {c : AxisZ → Layer} (hc : LayerRead c) :
    Measurable (fun X => (freeSegment i X).site (c X)) :=
  read_site (before 0) (after 0) i.2.2 hc

lemma segment_centered (i : SegmentCode) (v : ℝ) :
    Measurable (fun X => (freeSegment i X).centered v) := by
  have hr := (measurable_of_countable (fun n : ℤ => (n:ℝ))).comp
    (read_reward (before 0) (after 0) i.2.2)
  exact hr.sub ((measurable_const (a := v)).mul (i.2.1.stamp_meas.sub i.1.stamp_meas))

lemma segment_order (l : List Action) :
    MeasurableSet {X | (l.map (readDecision X)).Pairwise (fun d e => d.post < e.post)} := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.pairwise_cons,List.forall_mem_map,ofPred_and]
    exact (test_forall fun f => test_imp (test_const (f ∈ l))
      ((read_post e).lt (read_post f))).inter ih

end TetrominoDeposition.Shells.Transfers
