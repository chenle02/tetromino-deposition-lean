/- Le Chen. I12b. Class offers and comparisons on the countable codes of the histories. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Core

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

def slots (d : Data) (b : Bool) := if b then d.list.size else 1

def tickets (d : Data) (b : Bool) : Tickets (slots d b) := by
  cases b
  · exact (fun _ => (d.list.j,0), fun _ => 0)
  · exact (fun k => (d.list.site k,0), d.list.offer)

lemma price_eq (d : Data) (b : Bool) :
    d.offers b = price false (tickets d b) := by cases b <;> rfl

lemma free_scored {k : ℕ} {site : Fin k → ℤ} {offer : Fin k → ℝ} {p : History} {r : ℝ} :
    scored (Free site offer) p r ↔
    ∃ i, site i = p.start ∧ r = offer i + pay p := by
  constructor
  · rintro ⟨_,⟨_,t,⟨i,hi,rfl⟩,ht,rfl⟩,rfl⟩
    have h : (0 : ℝ) = t := WithBot.coe_inj.mp ht
    subst t
    exact ⟨i,hi,by rw [add_zero]⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨offer i,0,⟨i,hi,rfl⟩,rfl,by rw [add_zero]⟩,rfl⟩

lemma score_iff {d : Data} {b : Bool} {p : History} {r : ℝ} :
    scored (d.offers b) p r ↔
    ∃ i, ((tickets d b).1 i).1 = p.start ∧ r = (tickets d b).2 i + pay p := by
  rw [price_eq]
  exact free_scored

lemma near_start {d : Data} {b : Bool} {m : Counts} {h : ℝ} {p : History}
    (hp : d.near m b h p) : d.starts p.start := by
  obtain ⟨r,_,hr,_⟩ := hp.2
  obtain ⟨i,hi,_⟩ := score_iff.mp hr
  cases b
  · exact .inl hi.symm
  · exact .inr ⟨i,hi.symm⟩

lemma attained (P : UprightPaths.{u}) {d : Data} {m : Counts} (hm : good m)
    {b : Bool} {r : ℝ} (hr : r ∈ totals m (pre d.H) (pre 0) (d.offers b)) :
    ∃ M, IsGreatest (totals m (pre d.H) (pre 0) (d.offers b)) M := by
  rw [price_eq] at hr ⊢
  rcases (((P.maxima m hm _ _ (whole d)).2 _ false (tickets d b)).1) with
    ⟨he,_⟩|⟨M,hM,_⟩
  · exact (Set.notMem_empty _ (he ▸ hr)).elim
  · exact ⟨M,hM⟩

namespace Pairs

open Diameter

variable {d : Data} {m : Counts} {h : ℝ} {b : Bool}

abbrev Entry (d : Data) (b : Bool) := Fin (slots d b) × Script

def play (d : Data) (i : Script) (m : Counts) : History :=
  readHistory (pre d.H) (pre 0) i (axis m)

def allowed (d : Data) (b : Bool) (i : Entry d b) (m : Counts) : Prop :=
  axis m ∈ readSet (pre d.H) (pre 0) i.2 ∧ ((tickets d b).1 i.1).1 = i.2.1

def value (d : Data) (b : Bool) (i : Entry d b) (m : Counts) : ℝ :=
  (tickets d b).2 i.1 + pay (play d i.2 m)

def close (d : Data) (b : Bool) (h : ℝ) (i : Entry d b) (m : Counts) : Prop :=
  allowed d b i m ∧ ∀ j, allowed d b j m → value d b j m ≤ value d b i m + h

lemma close_meas (d : Data) (b : Bool) (h : ℝ) (i : Entry d b) :
    MeasurableSet {m | close d b h i m} := by
  have ha (j : Entry d b) : MeasurableSet {m | allowed d b j m} :=
    ((readSet_meas _ _ _).preimage axis_meas).inter (test_const _)
  have hv (j : Entry d b) : Measurable (value d b j) := by
    unfold value
    simp only [pay,Bar.historyReward,play,readHistory,List.map_map,
      Function.comp_def,Bar.actionReward,readDecision]
    exact measurable_const
  exact (ha i).inter (test_forall fun j => test_imp (ha j)
    (measurableSet_le (hv j) ((hv i).add_const _)))

lemma sound (hm : good m) {i : Entry d b} (hi : allowed d b i m) :
    path m (pre d.H) (pre 0) (play d i.2 m) ∧
      scored (d.offers b) (play d i.2 m) (value d b i m) :=
  ⟨readHistory_valid (axis_regular hm.1) hi.1,score_iff.mpr ⟨i.1,hi.2,rfl⟩⟩

lemma complete (hm : good m) {p : History} {r : ℝ} (hp : path m (pre d.H) (pre 0) p)
    (hr : scored (d.offers b) p r) :
    ∃ i : Entry d b, allowed d b i m ∧ play d i.2 m = p ∧ r = value d b i m := by
  obtain ⟨k,hk,he⟩ := score_iff.mp hr
  obtain ⟨i,hi,rfl⟩ := (readHistory_iff (axis_regular hm.1)).mp hp
  exact ⟨(k,i),⟨hi,hk⟩,rfl,he⟩

lemma near_iff (P : UprightPaths.{u}) (hm : good m) (p : History) :
    d.near m b h p ↔ ∃ i : Entry d b, close d b h i m ∧ play d i.2 m = p := by
  constructor
  · rintro ⟨hp,r,M,hr,hM,hhi⟩
    obtain ⟨i,hi,he,rfl⟩ := complete hm hp hr
    refine ⟨i,⟨hi,fun j hj => ?_⟩,he⟩
    exact le_trans (hM.2 ⟨_,sound hm hj⟩) (sub_le_iff_le_add'.mp hhi)
  · rintro ⟨i,⟨hi,hj⟩,rfl⟩
    obtain ⟨hp,hr⟩ := sound hm hi
    obtain ⟨M,hM⟩ := attained P hm (d := d) (b := b) ⟨_,hp,hr⟩
    refine ⟨hp,_,M,hr,hM,?_⟩
    obtain ⟨q,hq,hr'⟩ := hM.1
    obtain ⟨j,hj',_,he⟩ := complete hm hq hr'
    rw [he]
    exact sub_le_iff_le_add'.mpr (hj j hj')

end Pairs

end TetrominoDeposition.Sh.Upright.Cuts
