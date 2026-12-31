/-
Le Chen. Confinement and centered score on the two random faces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.ReadChecked
public import TetrominoDeposition.Shells.Interior.CylRead
public import TetrominoDeposition.Shells.Transfers.Trim

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Diameter (Probe LayerRead probe layer_const layer_before layer_after Checked checked_iff)
open Interior (Probed cyl_confines_iff)
open Graphical (test_forall test_imp)

lemma segment_probe (i : SegmentCode) (j : Probe) :
    LayerRead (fun X => probe (freeSegment i X).first (freeSegment i X).last j X) := by
  rcases j with (_|_)|⟨(_|_),j⟩
  · exact segment_first i
  · exact segment_last i
  · exact layer_before j.stamp_meas
  · exact layer_after j.stamp_meas

lemma segment_probed (i : SegmentCode) (J : Set ℤ) :
    MeasurableSet {X |
      Probed (freeSegment i X).first (freeSegment i X).last J X (freeSegment i X)} := by
  unfold Probed
  refine test_forall fun j => ?_
  have hc := segment_probe i j
  exact test_imp (((segment_first i).le hc).inter (hc.le (segment_last i)))
    ((Set.to_countable J).measurableSet.preimage (segment_site i hc))

def segmentSet (v a b r x y : ℝ) (i : SegmentCode) : Set AxisZ :=
  {X | Checked (freeSegment i X) X ∧ before a ≤ (freeSegment i X).first ∧
    (freeSegment i X).last ≤ after b ∧
    Probed (freeSegment i X).first (freeSegment i X).last (siteWindow y r) X (freeSegment i X) ∧
    x ≤ (freeSegment i X).centered v}

lemma segmentSet_meas (v a b r x y : ℝ) (i : SegmentCode) :
    MeasurableSet (segmentSet v a b r x y i) :=
  (segment_checked i).inter (((layer_const (before a)).le (segment_first i)).inter
    (((segment_last i).le (layer_const (after b))).inter
      ((segment_probed i (siteWindow y r)).inter
        (measurableSet_le measurable_const (segment_centered i v)))))

lemma segmentSet_iff {X : AxisZ} (hX : RegularAxis X) {v a b r x y : ℝ} {i : SegmentCode} :
    X ∈ segmentSet v a b r x y i ↔ Success v a b r x y X (freeSegment i X) := by
  constructor
  · rintro ⟨h,hf,hl,hp,hs⟩
    have hh := (checked_iff hX).mp h
    exact ⟨hh,hf,hl,(cyl_confines_iff hX ⟨hh,rfl,rfl⟩).mpr hp,hs⟩
  · rintro ⟨h,hf,hl,hp,hs⟩
    exact ⟨(checked_iff hX).mpr h,hf,hl,(cyl_confines_iff hX ⟨h,rfl,rfl⟩).mp hp,hs⟩

end TetrominoDeposition.Shells.Transfers
