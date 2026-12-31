/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Read attained scores with the two original
face offers. Adapted from Shells.Count.{ReadPrice,ReadMax}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofBase

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (read_start read_finish readDecision)

variable {Y : Type*} [MeasurableSpace Y] {b : AxisZ × Y → Rewards}

open Shells.Count (fullPath eligible eligible_meas)

lemma read_pay (a b : Layer) (i : Script) : Measurable (fun X => pay (readHistory a b i X)) := by
  simp only [pay,Bar.historyReward,readHistory,List.map_map,Function.comp_def,readDecision,
    Bar.actionReward]
  exact measurable_const

def pathScore (N : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) (w : AxisZ × Y) :=
  let p := fullPath N i w.1
  ((b w j).1 p.start).unbotD 0 + ((b w j).2 p.finish).unbotD 0 + (pay p : ℝ)

private lemma face_read {a : AxisZ × Y → Face} (ha : MeasurableFace a)
    {x : AxisZ × Y → ℤ} (hx : Measurable x) :
    MeasurableSet {w | a w (x w) ≠ ⊥} ∧ Measurable (fun w => (a w (x w)).unbotD 0) := by
  have hm : Measurable (fun u : (AxisZ × Y) × ℤ => (a u.1 u.2).unbotD 0) :=
    measurable_from_prod_countable_left fun i => (ha i).2
  refine ⟨?_,hm.comp (measurable_id.prodMk hx)⟩
  have he : {w | a w (x w) ≠ ⊥} = {w | ∃ i, x w = i ∧ a w i ≠ ⊥} := by
    ext w
    simp
  rw [he]
  exact test_exists fun i => (measurableSet_eq_fun hx measurable_const).inter (ha i).1.compl

lemma pathScore_meas (hb : MeasurableRewards b) (N : ℝ) (j : Bool) (i : Script) :
    Measurable (pathScore N b j i) := by
  have h₁ := (face_read (hb j).1 ((read_start (before 0) (after N) i).comp measurable_fst)).2
  have h₂ := (face_read (hb j).2 ((read_finish (before 0) (after N) i).comp measurable_fst)).2
  exact (h₁.add h₂).add ((read_pay (before 0) (after N) i).comp measurable_fst)

variable {N s : ℝ} {j : Bool} {w : AxisZ × Y} {i : Script} {p : History}

omit [MeasurableSpace Y] in
lemma eligible_score (hx : RegularAxis w.1) (h : w ∈ eligible N b j i) :
    whole N w.1 (fullPath N i w.1) ∧
      scored (Count.price (b w) j) (fullPath N i w.1) (pathScore N b j i w) := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h.2.1
  obtain ⟨d,hd⟩ := WithBot.ne_bot_iff_exists.mp h.2.2
  refine ⟨readHistory_valid hx h.1,a+d,⟨a,d,ha.symm,hd.symm,rfl⟩,?_⟩
  simp only [pathScore,← ha,← hd,WithBot.unbotD_coe]

omit [MeasurableSpace Y] in
lemma score_script (hx : RegularAxis w.1)
    (h : whole N w.1 p ∧ scored (Count.price (b w) j) p s) :
    ∃ i, w ∈ eligible N b j i ∧ fullPath N i w.1 = p ∧ pathScore N b j i w = s := by
  obtain ⟨hp,_,⟨a,d,ha,hd,rfl⟩,rfl⟩ := h
  obtain ⟨i,hi,he⟩ := (readHistory_iff hx).mp hp
  change fullPath N i w.1 = p at he
  subst p
  refine ⟨i,⟨hi,?_,?_⟩,rfl,?_⟩
  · rw [ha]
    exact WithBot.coe_ne_bot
  · rw [hd]
    exact WithBot.coe_ne_bot
  · simp only [pathScore,ha,hd,WithBot.unbotD_coe]

def onTop (N : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) : Set (AxisZ × Y) :=
  {w | w ∈ eligible N b j i ∧
    ∀ k, w ∈ eligible N b j k → pathScore N b j k w ≤ pathScore N b j i w}

def closeScore (N a : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) :
    Set (AxisZ × Y) :=
  {w | w ∈ eligible N b j i ∧
    ∃ k, w ∈ onTop N b j k ∧ pathScore N b j k w - pathScore N b j i w ≤ a}

lemma onTop_meas (hb : MeasurableRewards b) (N : ℝ) (j : Bool) (i : Script) :
    MeasurableSet (onTop N b j i) :=
  (eligible_meas hb N j i).inter (test_forall fun k => test_imp (eligible_meas hb N j k)
    (measurableSet_le (pathScore_meas hb N j k) (pathScore_meas hb N j i)))

lemma closeScore_meas (hb : MeasurableRewards b) (N a : ℝ) (j : Bool) (i : Script) :
    MeasurableSet (closeScore N a b j i) :=
  (eligible_meas hb N j i).inter (test_exists fun k => (onTop_meas hb N j k).inter
    (measurableSet_le ((pathScore_meas hb N j k).sub (pathScore_meas hb N j i)) measurable_const))

variable {N a s : ℝ} {j : Bool} {w : AxisZ × Y} {i : Script} {p : History}

omit [MeasurableSpace Y] in
lemma top_maximum (hx : RegularAxis w.1) (h : w ∈ onTop N b j i) :
    IsGreatest (Scores N w.1 (b w) j) (pathScore N b j i w) := by
  refine top_iff.mpr ⟨⟨_,eligible_score hx h.1⟩,?_⟩
  intro q u hq
  obtain ⟨k,hk,_,rfl⟩ := score_script (b := b) hx hq
  exact h.2 k hk

omit [MeasurableSpace Y] in
lemma maximum_script (hx : RegularAxis w.1)
    (h : IsGreatest (Scores N w.1 (b w) j) s) :
    ∃ i, w ∈ onTop N b j i ∧ pathScore N b j i w = s := by
  obtain ⟨⟨q,hq⟩,hu⟩ := top_iff.mp h
  obtain ⟨i,hi,_,rfl⟩ := score_script (b := b) hx hq
  exact ⟨i,⟨hi,fun _ hk => hu _ _ (eligible_score hx hk)⟩,rfl⟩

omit [MeasurableSpace Y] in
lemma closeScore_contender (hx : RegularAxis w.1) (h : w ∈ closeScore N a b j i) :
    Near N w.1 (b w) j a (fullPath N i w.1) := by
  obtain ⟨hi,k,hk,hle⟩ := h
  exact (near_iff (top_maximum hx hk)).mpr ⟨_,eligible_score hx hi,hle⟩

omit [MeasurableSpace Y] in
lemma contender_script (hx : RegularAxis w.1)
    (h : Near N w.1 (b w) j a p) :
    ∃ i, w ∈ closeScore N a b j i ∧ fullPath N i w.1 = p := by
  obtain ⟨hw,s,_,hm0,hm,hd⟩ := h
  have hp := And.intro hw hm0
  obtain ⟨k,hk,rfl⟩ := maximum_script (b := b) hx hm
  obtain ⟨i,hi,he,rfl⟩ := score_script (b := b) hx hp
  exact ⟨i,⟨hi,k,hk,hd⟩,he⟩

lemma reads_reached (hb : MeasurableRewards b) (N : ℝ) :
    ∃ A : Set (AxisZ × Y), MeasurableSet A ∧
      ∀ w, RegularAxis w.1 → (w ∈ A ↔ Reached N w.1 (b w)) := by
  refine ⟨{w | ∀ j, ∃ i, w ∈ onTop N b j i},
    test_forall fun j => test_exists (onTop_meas hb N j),fun w hx => ?_⟩
  constructor
  · intro h j
    obtain ⟨i,hi⟩ := h j
    exact ⟨_,top_maximum hx hi⟩
  · intro h j
    obtain ⟨s,hs⟩ := h j
    obtain ⟨i,hi,_⟩ := maximum_script (b := b) hx hs
    exact ⟨i,hi⟩

end TetrominoDeposition.Sh.Upright.Counting
