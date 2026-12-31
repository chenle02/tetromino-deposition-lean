/-
Le Chen. I10a. Countably many paths and offers on a variable interval, Chapter 20. Use
the unweighted validity and probe tests of Sh/Anchor/Probes.lean.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofMaxima

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof.Reader

open Graphical Shells Diameter CuttingPlanarity
open Anchor (Face layer axis)

/-- Disambiguate equivalent scripts and repeated prices by their code.
No order or measurability is needed on the type of histories. -/
lemma refine_test {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet {w | P w i}) :
    ∃ D : Ω → ι → Prop, (∀ i, MeasurableSet {w | D w i}) ∧
      (∀ w i, D w i → P w i) ∧
      ∀ w, (∃ i, P w i) → ∃ i, uniqueAt (D w) i := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  refine ⟨fun w i => P w i ∧ ∀ j, P w j → f i ≤ f j,
    fun i => (h i).inter (test_forall fun j => test_imp (h j) (test_const (f i ≤ f j))),
    fun _ _ hi => hi.1,?_⟩
  rintro w ⟨i,hi⟩
  have hn : ∃ n, ∃ j, f j = n ∧ P w j := ⟨_,i,rfl,hi⟩
  obtain ⟨j,he,hj⟩ := Nat.find_spec hn
  have hm : ∀ l, P w l → f j ≤ f l :=
    fun l hl => he.trans_le (Nat.find_min' hn ⟨l,rfl,hl⟩)
  exact ⟨j,⟨hj,hm⟩,fun l hl => hf (le_antisymm (hl.2 _ hj) (hm _ hl.1))⟩

variable {k : ℕ} {pairs : Bool} {p : History} {v : ℝ}

abbrev Entry (k : ℕ) := Fin k × Script

def input (w : Problem k) (c : Face) : Anchor.Probe.Input := (w.1,w.2.1,w.2.2.1,c)
def lo (w : Problem k) := layer w.2.1
def hi (w : Problem k) := layer w.2.2.1
def dataAt (w : Problem k) : Tickets k := w.2.2.2

def hist (w : Problem k) (i : Entry k) := Anchor.Probe.hist (input w w.2.1) i.2

def allowed (pairs : Bool) (w : Problem k) (i : Entry k) : Prop :=
  Anchor.Probe.valid (input w w.2.1) i.2 ∧
    (hist w i).start = ((dataAt w).1 i.1).1 ∧
    (pairs → (hist w i).finish = ((dataAt w).1 i.1).2)

def value (w : Problem k) (i : Entry k) := (dataAt w).2 i.1 + pay (hist w i)
def highest (pairs : Bool) (w : Problem k) (i : Entry k) : Prop :=
  allowed pairs w i ∧ ∀ j, allowed pairs w j → value w j ≤ value w i

variable {w : Problem k} {i : Entry k}

lemma input_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Problem k} {c : Ω → Face}
    (hf : Measurable f) (hc : Measurable c) : Measurable fun z => input (f z) (c z) :=
  hf.fst.prodMk (hf.snd.fst.prodMk (hf.snd.snd.fst.prodMk hc))

lemma base_meas : Measurable fun w : Problem k => input w w.2.1 :=
  input_meas measurable_id measurable_snd.fst

lemma site_meas (i : Entry k) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Problem k} {c : Ω → Face}
    (hf : Measurable f) (hc : Measurable c) :
    Measurable fun z => (hist (f z) i).site (layer (c z)) :=
  (Anchor.Probe.site_meas i.2 Anchor.Probe.co_meas).comp (input_meas hf hc)

lemma allowed_meas (pairs : Bool) (i : Entry k) : MeasurableSet {w | allowed pairs w i} := by
  have ha : Measurable (fun w : Problem k => (dataAt w).1 i.1) :=
    measurable_snd.snd.snd.fst.eval
  have hf : Measurable (fun w => (hist w i).finish) :=
    (Anchor.Probe.site_meas i.2 Anchor.Probe.hi_meas).comp base_meas
  exact (base_meas (Anchor.Probe.valid_meas i.2)).inter
    ((measurableSet_eq_fun (measurable_const (a := i.2.1)) ha.fst).inter
      (test_imp (test_const _) (measurableSet_eq_fun hf ha.snd)))

lemma value_meas (i : Entry k) : Measurable fun w => value w i := by
  have h : Measurable (fun w : Problem k => pay (hist w i)) := by
    simp only [pay,Bar.historyReward,hist,Anchor.Probe.hist,readHistory,List.map_map,
      Function.comp_def,Bar.actionReward,readDecision]
    exact measurable_const
  exact (show Measurable (fun w : Problem k => (dataAt w).2 i.1) from
    measurable_snd.snd.snd.snd.eval).add h

lemma highest_meas (pairs : Bool) (i : Entry k) : MeasurableSet {w | highest pairs w i} :=
  (allowed_meas _ _).inter (test_forall fun j =>
    test_imp (allowed_meas _ j) (measurableSet_le (value_meas j) (value_meas i)))

lemma sound (hn : good w.1) (ha : allowed pairs w i) :
    path w.1 (lo w) (hi w) (hist w i) ∧
      scored (price pairs (dataAt w)) (hist w i) (value w i) :=
  ⟨readHistory_valid (Anchor.axis_regular hn.1) ha.1,
    entry_iff.mpr ⟨i.1,ha.2.1,ha.2.2,rfl⟩⟩

lemma complete (hn : good w.1) (hp : path w.1 (lo w) (hi w) p)
    (hf : scored (price pairs (dataAt w)) p v) :
    ∃ i, allowed pairs w i ∧ hist w i = p ∧ value w i = v := by
  obtain ⟨j,hs,hf,he⟩ := entry_iff.mp hf
  obtain ⟨r,hr,eq⟩ := (readHistory_iff (Anchor.axis_regular hn.1)).mp hp
  change hist w (j,r) = p at eq
  subst p
  exact ⟨(j,r),⟨hr,hs,hf⟩,rfl,he.symm⟩

abbrev scores (pairs : Bool) (w : Problem k) := totals w.1 (lo w) (hi w) (price pairs (dataAt w))

lemma is_max (hn : good w.1) (hh : highest pairs w i) :
    IsGreatest (scores pairs w) (value w i) := by
  refine ⟨⟨_,sound hn hh.1⟩,?_⟩
  rintro v ⟨q,hq,hf⟩
  obtain ⟨j,hj,_,rfl⟩ := complete hn hq hf
  exact hh.2 j hj

lemma reaches (hn : good w.1) (ha : allowed pairs w i) (hm : IsGreatest (scores pairs w) (value w i)) :
    highest pairs w i :=
  ⟨ha,fun _ h => hm.2 ⟨_,sound hn h⟩⟩

lemma top_entry (hn : good w.1) (hm : IsGreatest (scores pairs w) v) :
    ∃ i, highest pairs w i ∧ value w i = v := by
  obtain ⟨p,hp,hf⟩ := hm.1
  obtain ⟨i,ha,_,rfl⟩ := complete hn hp hf
  exact ⟨i,reaches hn ha hm,rfl⟩

end TetrominoDeposition.Sh.Upright.PathProof.Reader
