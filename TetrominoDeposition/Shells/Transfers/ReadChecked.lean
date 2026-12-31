/-
Le Chen. All required launch tests inside the two variable cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.ReadSegment

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Diameter (Occurrence Action Due Records Checked readDecision read_post
  layer_before layer_after)
open Graphical (test_const test_exists test_forall test_imp)

lemma segment_due (i : SegmentCode) (j : Occurrence) :
    MeasurableSet {X | Due (freeSegment i X) j X} := by
  have hc := layer_before j.stamp_meas
  exact j.active_meas.inter (((segment_first i).le hc).inter
    (((layer_after j.stamp_meas).le (segment_last i)).inter
      (measurableSet_eq_fun (segment_site i hc) measurable_const)))

lemma segment_records (e : Action) (j : Occurrence) :
    MeasurableSet {X | Records (readDecision X e) j X} :=
  ((read_post e).eq (layer_after j.stamp_meas)).inter (test_const (some e.1.tag = some j.tag))

lemma segment_report (i : SegmentCode) (j : Occurrence) :
    MeasurableSet {X | ∃ d ∈ (freeSegment i X).steps, Records d j X} := by
  have h : {X | ∃ d ∈ (freeSegment i X).steps, Records d j X} =
      {X | ∃ e ∈ i.2.2.2, Records (readDecision X e) j X} := by
    ext X
    constructor
    · rintro ⟨d,hd,hr⟩
      change d ∈ i.2.2.2.map (readDecision X) at hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      exact ⟨e,he,hr⟩
    · rintro ⟨e,he,hr⟩
      refine ⟨readDecision X e,?_,hr⟩
      change readDecision X e ∈ i.2.2.2.map (readDecision X)
      exact List.mem_map.mpr ⟨e,he,rfl⟩
  rw [h]
  exact test_exists fun e => (test_const (e ∈ i.2.2.2)).inter (segment_records e j)

lemma segment_checked (i : SegmentCode) :
    MeasurableSet {X | Checked (freeSegment i X) X} := by
  have hf : MeasurableSet {X | ∀ d ∈ i.2.2.2.map (readDecision X),
      d.Allowed ∧ ∃ j, Due (freeSegment i X) j X ∧ Records d j X} := by
    simp only [List.forall_mem_map]
    refine test_forall fun e => test_imp (test_const (e ∈ i.2.2.2)) ?_
    have hu : MeasurableSet {X | (readDecision X e).Allowed} := by
      simp only [readDecision,Decision.Allowed]
      exact test_const _
    exact hu.inter (test_exists fun j => (segment_due i j).inter (segment_records e j))
  have ha : MeasurableSet {X | IsLayer none (freeSegment i X).first} := by
    simp [show ∀ X, IsLayer none (freeSegment i X).first from fun _ => .inl rfl]
  have hb : MeasurableSet {X | IsLayer none (freeSegment i X).last} := by
    simp [show ∀ X, IsLayer none (freeSegment i X).last from fun _ => .inr (.inl rfl)]
  exact ha.inter (hb.inter (((segment_first i).le (segment_last i)).inter
    ((segment_order i.2.2.2).inter (hf.inter (test_forall fun j =>
      test_imp (segment_due i j) (segment_report i j))))))

end TetrominoDeposition.Shells.Transfers
