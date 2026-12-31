/-
Le Chen. Measurable tests for exact validity of a candidate history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadCheck
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Graphical (test_exists test_forall test_const test_imp)

private lemma read_order (l : List Action) :
    MeasurableSet {X | (l.map (readDecision X)).Pairwise (fun d e => d.post < e.post)} := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.pairwise_cons,List.forall_mem_map,ofPred_and]
    exact (test_forall fun f => test_imp (test_const (f ∈ l))
      ((read_post e).lt (read_post f))).inter ih

private lemma read_due (a b : Layer) (i : Script) (j : Occurrence) :
    MeasurableSet {X | Due (readHistory a b i X) j X} := by
  have hc := layer_before j.stamp_meas
  exact j.active_meas.inter (((layer_const a).le hc).inter
    (((layer_after j.stamp_meas).le (layer_const b)).inter
      (measurableSet_eq_fun (read_site a b i hc) measurable_const)))

private lemma read_records (e : Action) (j : Occurrence) :
    MeasurableSet {X | Records (readDecision X e) j X} :=
  ((read_post e).eq (layer_after j.stamp_meas)).inter (test_const (some e.1.tag = some j.tag))

private lemma records_mem (l : List Action) (j : Occurrence) :
    MeasurableSet {X | ∃ d ∈ l.map (readDecision X), Records d j X} := by
  have h : {X | ∃ d ∈ l.map (readDecision X), Records d j X} =
      {X | ∃ e ∈ l, Records (readDecision X e) j X} := by
    ext X
    constructor
    · rintro ⟨d,hd,hr⟩
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      exact ⟨e,he,hr⟩
    · rintro ⟨e,he,hr⟩
      exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,hr⟩
  rw [h]
  exact test_exists fun e => (test_const (e ∈ l)).inter (read_records e j)

lemma readSet_meas (a b : Layer) (i : Script) : MeasurableSet (readSet a b i) := by
  have hf : MeasurableSet {X | ∀ d ∈ i.2.map (readDecision X),
      d.Allowed ∧ ∃ j, Due (readHistory a b i X) j X ∧ Records d j X} := by
    simp only [List.forall_mem_map]
    refine test_forall fun e => test_imp (test_const (e ∈ i.2)) ?_
    have hu : MeasurableSet {X | (readDecision X e).Allowed} := by
      simp only [readDecision,Decision.Allowed]
      exact test_const _
    exact hu.inter (test_exists fun j => (read_due a b i j).inter (read_records e j))
  exact (test_const (IsLayer none a)).inter ((test_const (IsLayer none b)).inter
    ((test_const (a ≤ b)).inter ((read_order i.2).inter (hf.inter
      (test_forall fun j => test_imp (read_due a b i j) (records_mem i.2 j))))))

end TetrominoDeposition.Shells.Diameter
