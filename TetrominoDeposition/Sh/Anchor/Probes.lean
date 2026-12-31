/- Le Chen. Countable history tests at variable real endpoints. -/
module

public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Diameter.Read

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

open Shells.Diameter

namespace Probe

abbrev Input := Counts × Face × Face × Face
def X (z : Input) := axis z.1
def lo (z : Input) := layer z.2.1
def hi (z : Input) := layer z.2.2.1
def atCut (z : Input) := layer z.2.2.2
def hist (z : Input) (i : Script) := readHistory (lo z) (hi z) i (X z)
def valid (z : Input) (i : Script) := X z ∈ readSet (lo z) (hi z) i

lemma meas_X : Measurable X := axis_meas.comp measurable_fst

def Reads (c : Input → Layer) : Prop :=
  Measurable (fun z => time (c z)) ∧ Measurable (fun z => (ofLex (c z)).2)

lemma Reads.le {u v : Input → Layer} (hu : Reads u) (hv : Reads v) :
    MeasurableSet {z | u z ≤ v z} := by
  simp only [Prod.Lex.le_iff,ofPred_or,ofPred_and]
  exact (measurableSet_lt hu.1 hv.1).union
    ((measurableSet_eq_fun hu.1 hv.1).inter (measurableSet_le hu.2 hv.2))

lemma meas_layer {f : Input → Face} (hf : Measurable f) : Reads (fun z => layer (f z)) := by
  constructor
  · have he : (fun z => time (layer (f z))) = fun z => -((f z).1 : ℝ) := by
      funext z
      unfold layer
      split <;> rfl
    rw [he]
    exact hf.fst.coe_nnreal_real.neg
  · have he : (fun z => (ofLex (layer (f z))).2) =
        fun z => if (f z).2 then (2 : Fin 3) else 0 := by
      funext z
      unfold layer
      split <;> rfl
    rw [he]
    exact (measurable_of_countable (fun b : Bool => if b then (2 : Fin 3) else 0)).comp hf.snd

lemma lo_meas : Reads lo := meas_layer measurable_snd.fst
lemma hi_meas : Reads hi := meas_layer measurable_snd.snd.fst
lemma co_meas : Reads atCut := meas_layer measurable_snd.snd.snd

private lemma post_meas (e : Action) : Reads (fun z => (readDecision (X z) e).post) :=
  ⟨e.1.stamp_meas.comp meas_X,measurable_const⟩

lemma site_meas (i : Script) {u : Input → Layer} (hu : Reads u) :
    Measurable (fun z => (hist z i).site (u z)) := by
  have he (z : Input) : (hist z i).word = i.2.map Prod.snd := by
    simp [hist,History.word,readHistory,List.map_map,Function.comp_def,readDecision]
  simp only [History.site,he]
  apply (measurable_of_countable (Cell.tracedSites (i.2.map Prod.snd) i.1)).comp
  change Measurable (fun z =>
    ((i.2.map (readDecision (X z))).takeWhile (fun d => decide (d.post ≤ u z))).length)
  induction i.2 with
  | nil => exact measurable_const
  | cons e l ih =>
    let k (z : Input) := ((l.map (readDecision (X z))).takeWhile
      (fun d => decide (d.post ≤ u z))).length
    have hm : Measurable (fun z => if (readDecision (X z) e).post ≤ u z then k z + 1 else 0) :=
      Measurable.ite ((post_meas e).le hu) ((measurable_of_countable Nat.succ).comp ih) measurable_const
    convert! hm using 1
    funext z
    by_cases h : (readDecision (X z) e).post ≤ u z <;> simp [h,k]

private lemma due (i : Script) (j : Occurrence) :
    MeasurableSet {z | Due (hist z i) j (X z)} := by
  have hm : Reads (fun z => before (j.stamp (X z))) :=
    ⟨j.stamp_meas.comp meas_X,measurable_const⟩
  have hp : Reads (fun z => after (j.stamp (X z))) :=
    ⟨j.stamp_meas.comp meas_X,measurable_const⟩
  exact (meas_X j.active_meas).inter ((lo_meas.le hm).inter ((hp.le hi_meas).inter
    (measurableSet_eq_fun (site_meas i hm) measurable_const)))

private lemma recs (e : Action) (j : Occurrence) :
    MeasurableSet {z | Records (readDecision (X z) e) j (X z)} :=
  meas_X (((read_post e).eq (layer_after j.stamp_meas)).inter
    (test_const (some e.1.tag = some j.tag)))

private lemma ord (l : List Action) :
    MeasurableSet {z | (l.map (readDecision (X z))).Pairwise (fun d e => d.post < e.post)} := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.pairwise_cons,List.forall_mem_map,ofPred_and]
    exact (test_forall fun f => test_imp (test_const (f ∈ l))
      (meas_X ((read_post e).lt (read_post f)))).inter ih

lemma is_layer (u : Face) : IsLayer none (layer u) := by
  unfold layer
  split
  · exact post_layer _ _
  · exact pre_layer _ _

lemma valid_meas (i : Script) : MeasurableSet {z | valid z i} := by
  have eq : {z | valid z i} = {z | lo z ≤ hi z ∧
      (i.2.map (readDecision (X z))).Pairwise (fun d e => d.post < e.post) ∧
      (∀ e ∈ i.2, (readDecision (X z) e).Allowed ∧
        ∃ j, Due (hist z i) j (X z) ∧ Records (readDecision (X z) e) j (X z)) ∧
      ∀ j, Due (hist z i) j (X z) → ∃ e ∈ i.2, Records (readDecision (X z) e) j (X z)} := by
    ext z
    have aux (j : Occurrence) : (∃ d ∈ i.2.map (readDecision (X z)), Records d j (X z)) ↔
        ∃ e ∈ i.2, Records (readDecision (X z) e) j (X z) := by
      constructor
      · rintro ⟨d,hd,h⟩
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
        exact ⟨e,he,h⟩
      · rintro ⟨e,he,h⟩
        exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,h⟩
    change Checked (hist z i) (X z) ↔ _
    simp only [Checked,hist,readHistory,lo,hi,is_layer,true_and,List.forall_mem_map,
      aux,mem_ofPred_eq]
  rw [eq]
  simp only [ofPred_and]
  refine (lo_meas.le hi_meas).inter ((ord i.2).inter (MeasurableSet.inter ?_ ?_))
  · refine test_forall fun e => test_imp (test_const (e ∈ i.2)) ?_
    rw [ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · simp only [readDecision,Decision.Allowed]
      exact test_const _
    · exact test_exists fun j => (due i j).inter (recs e j)
  · exact test_forall fun j => test_imp (due i j)
      (test_exists fun e => (test_const (e ∈ i.2)).inter (recs e j))

end Probe
end TetrominoDeposition.Sh.Anchor
