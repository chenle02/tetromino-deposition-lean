/-
Le Chen. Read finite offers and scores for every candidate. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test
public import TetrominoDeposition.Shells.Diameter.SeeWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (read_start read_finish read_reward)

variable {Y : Type*} [MeasurableSpace Y] {b : AxisZ × Y → Rewards}

def fullPath (N : ℝ) (i : Script) := readHistory (before 0) (after N) i

def eligible (N : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) : Set (AxisZ × Y) :=
  {w | w.1 ∈ readSet (before 0) (after N) i ∧
    (b w j).1 (fullPath N i w.1).start ≠ ⊥ ∧ (b w j).2 (fullPath N i w.1).finish ≠ ⊥}

def pathScore (N : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) (w : AxisZ × Y) :=
  let p := fullPath N i w.1
  ((b w j).1 p.start).unbotD 0 + ((b w j).2 p.finish).unbotD 0 + (p.reward : ℝ)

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

lemma eligible_meas (hb : MeasurableRewards b) (N : ℝ) (j : Bool) (i : Script) :
    MeasurableSet (eligible N b j i) :=
  ((readSet_meas _ _ _).preimage measurable_fst).inter
    ((face_read (hb j).1 ((read_start (before 0) (after N) i).comp measurable_fst)).1.inter
      (face_read (hb j).2 ((read_finish (before 0) (after N) i).comp measurable_fst)).1)

lemma pathScore_meas (hb : MeasurableRewards b) (N : ℝ) (j : Bool) (i : Script) :
    Measurable (pathScore N b j i) := by
  have h₁ := (face_read (hb j).1 ((read_start (before 0) (after N) i).comp measurable_fst)).2
  have h₂ := (face_read (hb j).2 ((read_finish (before 0) (after N) i).comp measurable_fst)).2
  exact (h₁.add h₂).add ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
    ((read_reward (before 0) (after N) i).comp measurable_fst))

variable {N s : ℝ} {j : Bool} {w : AxisZ × Y} {i : Script} {p : History}

omit [MeasurableSpace Y] in
lemma eligible_score (hx : RegularAxis w.1) (h : w ∈ eligible N b j i) :
    Scores (whole N w.1) (price (b w) j) (fullPath N i w.1) (pathScore N b j i w) := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h.2.1
  obtain ⟨d,hd⟩ := WithBot.ne_bot_iff_exists.mp h.2.2
  refine ⟨readHistory_valid hx h.1,a+d,⟨a,d,ha.symm,hd.symm,rfl⟩,?_⟩
  simp only [pathScore,← ha,← hd,WithBot.unbotD_coe]

omit [MeasurableSpace Y] in
lemma score_script (hx : RegularAxis w.1)
    (h : Scores (whole N w.1) (price (b w) j) p s) :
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

end TetrominoDeposition.Shells.Count
