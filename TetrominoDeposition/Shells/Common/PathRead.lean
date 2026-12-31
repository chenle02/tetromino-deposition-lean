/-
Le Chen. Read both strict failure events over the trimmed scripts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PathViolation
public import TetrominoDeposition.Shells.Transfers.ReadUses

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Transfers (SegmentCode freeSegment segmentSet segmentSet_meas segmentSet_iff
  segment_site segment_last segment_centered tight_segment)
open Graphical (test_exists)

namespace Path

lemma violates_meas (v W L : ℝ) (i : SegmentCode) :
    MeasurableSet {X | Violates v W L (freeSegment i X)} := by
  have hd : Measurable (fun X => |((freeSegment i X).displacement:ℝ)|) :=
    (measurable_of_countable (fun z : ℤ => |((z - i.2.2.1 : ℤ):ℝ)|)).comp
      (segment_site i (segment_last i))
  have hs := segment_centered i v
  exact (measurableSet_lt (measurable_const (a := L)) hs).union
    ((measurableSet_le (measurable_const (a := W)) hd).inter
      (measurableSet_lt (measurable_const (a := -4*L)) hs))

lemma failure_reads {v W L u y b : ℝ} (hv : 0 ≤ v) (hW : 4 ≤ W) (hL : 0 < L) :
    ∃ A, Reads (Failure v W L u y b) A := by
  refine ⟨{X | ∃ i, X ∈ segmentSet v u (u+b) (3*W) (-4*L) y i ∧
      Violates v W L (freeSegment i X)},?_,fun X hX => ?_⟩
  · exact test_exists fun i => (segmentSet_meas v u (u+b) (3*W) (-4*L) y i).inter
      (violates_meas v W L i)
  constructor
  · rintro ⟨i,hi,hh⟩
    obtain ⟨hp,ha,hb,hj,_⟩ := (segmentSet_iff hX).mp hi
    exact ⟨_,⟨hp,ha,hb,hj⟩,hh⟩
  · rintro ⟨p,hp,hb⟩
    obtain ⟨q,hq,ht,he,hs⟩ := hp.trim hv (hb.nonempty hp.1 hv hW hL)
    have hh := hb.mono he hs
    obtain ⟨i,rfl⟩ := tight_segment hX hq.1 ht
    exact ⟨i,(segmentSet_iff hX).mpr
      ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,hh.lower hL⟩,hh⟩

end Path

end TetrominoDeposition.Shells.Common
