/-
Le Chen. T:sh-order, I13e–g. Reject a draw carrying a false mark, before testing for
collisions. Book, Chapter 20. Adapts Sh.AnchorCrossings.Condition.Guard.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Condition.Marks

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Graphical Shells Shells.Insertion Shells.Lines
open Cell (AxisZ Tag)
open Shells.Diameter (Region)
open Shells.Common (plant blank blank_regular blank_quiet plant_spec point_added QuietEnds)

namespace BoxLaw

abbrev Seed := Seeds Unit

variable {u : ℝ} {b : Band} {A : Set AxisZ} {read : Reader} {k : Request → Rule}

def asks (u : ℝ) (b : Band) (A : Set AxisZ) (_ : Unit) := request u b A

def atBox (u : ℝ) (_ : Unit) : Origin := (u,0)

def goodDraw (read : Reader) (k : Request → Rule) (u : ℝ) (b : Band) (A : Set AxisZ)
    (X : Clock) (x : Seed) : Prop :=
  onlyTrue (draw read k (asks u b A) (atBox u) X.1 x ())

def addSet (read : Reader) (k : Request → Rule) (u : ℝ) (b : Band) (A : Set AxisZ)
    (X : Clock) (x : Seed) : Points :=
  if goodDraw read k u b A X x then
    points (box u b) read k (asks u b A) (atBox u) X (x,{()}) else ∅

def applyBox (read : Reader) (k : Request → Rule) (u : ℝ) (b : Band) (A : Set AxisZ)
    (X : Clock) (x : Seed) : Clock :=
  if goodDraw read k u b A X x then
    act read k (asks u b A) (atBox u) X (x,{()}) else X

lemma true_only (X : Clock) (x : Seed) (p : ℝ × Tag) (hp : p ∈ addSet read k u b A X x) :
    p.2.2 = true := by
  unfold addSet at hp
  split at hp
  · rename_i h
    obtain ⟨_,⟨⟨⟩,_,ht⟩,_⟩ := hp
    exact onlyTrue.added h ht
  · exact False.elim hp

lemma guard_agree (hr : Extraction read) (hb : 0 < b.span)
    {X Y : Clock} (h : Agree (box u b) X.1 Y.1) (x : Seed) :
    goodDraw read k u b A X x ↔ goodDraw read k u b A Y x := by
  have hp := (hr b hb).2 (u,0)
  have he : read b (u,0) X.1 = read b (u,0) Y.1 := by
    refine Common.proper_ext (hp X.1 X.2).1 (hp Y.1 Y.2).1 fun t z => ?_
    rw [(hp X.1 X.2).2.1,(hp Y.1 Y.2).2.1]
    refine and_congr_right fun ht => and_congr_right fun hz => ?_
    simp only [zero_add]
    exact h _ ⟨le_add_of_nonneg_right ht.1.le,add_le_add le_rfl ht.2.le⟩ _ hz
  simp only [goodDraw,draw,asks,request,atBox,he]

lemma guard_meas.{v} (hs : Sampling.{v} read k (asks u b A)) :
    MeasurableSet {w : Clock × Seed | goodDraw read k u b A w.1 w.2} := by
  have hm : Measurable (fun w : AxisZ × Seed =>
      draw read k (asks u b A) (atBox u) w.1 w.2 ()) :=
    (hs.1.comp (measurable_prodMk_left (x := atBox u))).eval (a := ())
  exact onlyTrue_meas.preimage (hm.comp (measurable_subtypeVal.prodMap measurable_id))

lemma change.{v} (hr : Extraction read) (hb : 0 < b.span) (hs : Sampling.{v} read k (asks u b A)) :
    Change (box u b) (addSet read k u b A) (applyBox read k u b A) := by
  have hc := act_change (Q := box u b) (o := atBox u) hs hr (fun _ => hb)
    (fun _ _ _ h => inside_box (u := u) (b := b) h)
  refine ⟨Measurable.ite (guard_meas hs) (act_at_meas hs (atBox u) {()}) measurable_fst,
    fun X Y h x => ?_,fun X x => ?_,fun X x => ?_,fun X x h => ?_,fun X x h => ?_⟩
  · rw [addSet,addSet,guard_agree hr hb h,hc.reads X Y h]
  · unfold addSet
    split
    · exact hc.inside X (x,{()})
    · exact ⟨finite_empty,fun _ h => False.elim h⟩
  · unfold addSet
    split
    · exact hc.distinct X (x,{()})
    · exact fun _ h => False.elim h
  · unfold addSet at h
    unfold addSet applyBox
    split
    · rename_i ht
      rw [ite_eq_left ht] at h
      exact hc.adds X (x,{()}) h
    · exact ⟨fun _ h => False.elim h, fun _ _ => (or_iff_left (notMem_empty _)).symm⟩
  · unfold addSet at h
    unfold applyBox
    split
    · rename_i ht
      rw [ite_eq_left ht] at h
      exact hc.stays X (x,{()}) h
    · rfl

end BoxLaw

end TetrominoDeposition.Sh.Upright.Crossing
