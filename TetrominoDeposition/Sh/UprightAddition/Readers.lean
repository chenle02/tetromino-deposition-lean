/-
Le Chen. T:sh-order, I11c. Countable tests for one or two trimmed paths. Book, Chapter 20.
Adapts Shells.Transfers.ReadWinner, ReadTight and ReadUses.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Trim

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Transfers (SegmentCode freeSegment segment_first segment_last segment_probed
  segment_checked tight_segment collision collision_meas no_collision_iff)
open Diameter (Checked checked_iff layer_const readDecision)
open Interior (Probed cyl_confines_iff)
open Graphical (test_exists)

variable {A : Payment} {v a b r x y : ℝ} {p : History} {X : AxisZ}

lemma script_total (A : Payment) (l : List Diameter.Action) (X Y : AxisZ) :
    ((l.map (readDecision X)).map A.points).sum =
      ((l.map (readDecision Y)).map A.points).sum := by
  have he : A.points ∘ readDecision X = A.points ∘ readDecision Y := by
    funext d
    exact A.fixed _ _ rfl rfl
  rw [List.map_map, List.map_map, he]

lemma segment_scored (A : Payment) (i : SegmentCode) (v : ℝ) :
    Measurable (fun X => score A v (freeSegment i X)) := by
  have he : (fun X => A.total (freeSegment i X)) =
      fun _ => A.total (freeSegment i 0) := funext fun X => script_total A i.2.2.2 X 0
  have hm : Measurable (fun X => A.total (freeSegment i X)) := by rw [he]; exact measurable_const
  exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hm).div_const 4).sub
    ((measurable_const (a := v)).mul (i.2.1.stamp_meas.sub i.1.stamp_meas))

def segmentSet (A : Payment) (v a b r x y : ℝ) (i : SegmentCode) : Set AxisZ :=
  {X | Checked (freeSegment i X) X ∧ before a ≤ (freeSegment i X).first ∧
    (freeSegment i X).last ≤ after b ∧
    Probed (freeSegment i X).first (freeSegment i X).last (siteWindow y r) X (freeSegment i X) ∧
    x ≤ score A v (freeSegment i X)}

lemma segmentSet_meas (A : Payment) (v a b r x y : ℝ) (i : SegmentCode) :
    MeasurableSet (segmentSet A v a b r x y i) :=
  (segment_checked i).inter (((layer_const (before a)).le (segment_first i)).inter
    (((segment_last i).le (layer_const (after b))).inter
      ((segment_probed i (siteWindow y r)).inter
        (measurableSet_le measurable_const (segment_scored A i v)))))

lemma segmentSet_iff {X : AxisZ} (hX : RegularAxis X) {v a b r x y : ℝ} {i : SegmentCode} :
    X ∈ segmentSet A v a b r x y i ↔ High A v a b r x y X (freeSegment i X) := by
  constructor
  · rintro ⟨h,hf,hl,hp,hs⟩
    have hh := (checked_iff hX).mp h
    exact ⟨hh,hf,hl,(cyl_confines_iff hX ⟨hh,rfl,rfl⟩).mpr hp,hs⟩
  · rintro ⟨h,hf,hl,hp,hs⟩
    exact ⟨(checked_iff hX).mpr h,hf,hl,(cyl_confines_iff hX ⟨h,rfl,rfl⟩).mp hp,hs⟩

lemma segmentSet_of_success (hX : RegularAxis X) (hv : 0 ≤ v) (hx : 0 < x)
    (hp : High A v a b r x y X p) :
    ∃ i, X ∈ segmentSet A v a b r x y i ∧ (freeSegment i X).steps = p.steps := by
  obtain ⟨q,hq,ht,he⟩ := trim_success hv hx hp
  obtain ⟨i,rfl⟩ := tight_segment hX hq.1 ht
  exact ⟨i,(segmentSet_iff hX).mpr hq,he⟩

lemma success_reads (A : Payment) {v a b r x y : ℝ} (hv : 0 ≤ v) (hx : 0 < x) :
    ∃ B, Reads (fun X => ∃ p, High A v a b r x y X p) B := by
  refine ⟨{X | ∃ i, X ∈ segmentSet A v a b r x y i},
    test_exists (segmentSet_meas A v a b r x y),fun X hX => ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,(segmentSet_iff hX).mp hi⟩
  · rintro ⟨p,hp⟩
    obtain ⟨i,hi,_⟩ := segmentSet_of_success hX hv hx hp
    exact ⟨i,hi⟩

lemma two_uses_reads (A : Payment) {v a b r x y z : ℝ} (hv : 0 ≤ v) (hx : 0 < x) :
    ∃ E, Reads (Separate A v a b r x y z) E := by
  refine ⟨{X | ∃ i j, X ∈ segmentSet A v a b r x y i ∧
    X ∈ segmentSet A v a b r x z j ∧ X ∉ collision i j},?_,fun X hX => ?_⟩
  · exact test_exists fun i => test_exists fun j =>
      (segmentSet_meas A v a b r x y i).inter
        ((segmentSet_meas A v a b r x z j).inter (collision_meas i j).compl)
  constructor
  · rintro ⟨i,j,hi,hj,hs⟩
    exact ⟨_,_,(segmentSet_iff hX).mp hi,(segmentSet_iff hX).mp hj,no_collision_iff.mp hs⟩
  · rintro ⟨p,q,hp,hq,hs⟩
    obtain ⟨i,hi,he⟩ := segmentSet_of_success hX hv hx hp
    obtain ⟨j,hj,hf⟩ := segmentSet_of_success hX hv hx hq
    refine ⟨i,j,hi,hj,no_collision_iff.mpr ?_⟩
    unfold History.SeparateUses History.Uses
    rw [he,hf]
    exact hs

end TetrominoDeposition.Sh.A3
