/-
Le Chen. T:sh-order. The chosen ordinary list and its independent repeat count.
Book, Chapter 20. Adapt the slot readers of Cell.VisitSlots, IndexedVisits and ReadVisits to
the leftmost square choices.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Reader
public import TetrominoDeposition.Cell.RepeatDecay
public import TetrominoDeposition.Cell.MeanBand
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

variable {n : Counts} {u : ℝ} {r T : Time} {w : Set Time} {y i : ℤ} {l m : List Slot}

lemma trace_unique (h : anchorVisits u n w y l) (g : anchorVisits u n w y m) : l = m := by
  induction l generalizing w y m with
  | nil =>
    cases m with
    | nil => rfl
    | cons z m =>
      obtain ⟨v,hv,hr,_⟩ := g
      exact (h v hv hr).elim
  | cons z l ih =>
    obtain ⟨v,hv,hr,hv',rfl,ht⟩ := h
    cases m with
    | nil => exact (g v hv hr).elim
    | cons z m =>
      obtain ⟨s,hs,hq,hs',rfl,hu⟩ := g
      obtain rfl := (hv' s hs hq).antisymm (hs' v hv hr)
      rw [ih ht hu]

lemma trace_from_word (hp : good n) (hw : w ⊆ Iic T)
    {a : List ℤ} (h : follows n (anchorParents u T n) w y a) :
    ∃ l, anchorVisits u n w y l := by
  induction a generalizing w y with
  | nil => exact ⟨[],h⟩
  | cons c a ih =>
    obtain ⟨t,hv,hr,hs,hc,ht⟩ := h
    have he := hc.trans (choice_at_ring hp.1 hr (show t ≤ T from hw hv) u)
    obtain ⟨l,hl⟩ := ih (inter_subset_left.trans hw) ht
    refine ⟨slotAt n y t :: l,t,hv,hr,hs,rfl,?_⟩
    rw [← he]
    exact hl

lemma trace_exists (hp : good n) (hw : w ⊆ Iic T) (u : ℝ) (y : ℤ) :
    ∃ l, anchorVisits u n w y l :=
  trace_from_word hp hw (selected_spec hp (legal u T n) ⟨T,fun _ h => hw h⟩ y)

/-- The arrival time recovers the slot of every actual ring on a
good history. This identifies the recursive trace with a countable test. -/
lemma trace_iff (hp : good n) (hw : w ⊆ Iic T) :
    indexedVisits n (anchorParents u T n) T w y l ↔ anchorVisits u n w y l := by
  induction l generalizing y w with
  | nil =>
    exact indexed_iff (C:=anchorParents u T n) (l:=[]) (y:=y) hp.1 hw
  | cons z l ih =>
    constructor
    · rintro ⟨k,hv,hl,rfl,ht⟩
      obtain ⟨hr,hk⟩ := arrival_spec hp.1 hv.1
      have he : slotAt n y (arrival n y T k) = (y,k) := Prod.ext rfl hk
      refine ⟨_,hv.2,hr,?_,he.symm,?_⟩
      · intro v ha hb
        obtain ⟨hj,hj'⟩ := arrival_of_ring hp.1 hb (show v ≤ T from hw ha)
        exact hj'.ge.trans (hl _ ⟨hj,hj'.symm ▸ ha⟩)
      · have hc := choice_at_ring hp.1 hr (arrival_horizon _ _ _ _) u
        rw [he] at hc
        rw [← hc]
        exact (ih (inter_subset_left.trans hw)).mp ht
    · rintro ⟨v,hv,hr,hl,rfl,ht⟩
      obtain ⟨hk,he⟩ := arrival_of_ring hp.1 hr (show v ≤ T from hw hv)
      refine ⟨_,⟨hk,he.symm ▸ hv⟩,?_,rfl,?_⟩
      · exact fun j hj => (hl _ hj.2 (arrival_spec hp.1 hj.1).1).trans_eq he.symm
      · rw [he,choice_at_ring hp.1 hr (show v ≤ T from hw hv) u]
        exact (ih (inter_subset_left.trans hw)).mpr ht

def traceEvent (u : ℝ) (r T : Time) (y : ℤ) (n : Counts) :=
  indexedVisits n (readParents u T n) T (Ioc r T) y

lemma traceEvent_meas (u : ℝ) (r T : Time) (y : ℤ) (l : List Slot) :
    MeasurableSet {n | traceEvent u r T y n l} :=
  indexedVisits_meas (N:=id) (W:=fun _ => Ioc r T) measurable_id (parents_meas u T)
    (fun i j => measurable_arrival i T j measurableSet_Ioc) y l

def traceList (u : ℝ) (r T : Time) (y : ℤ) (p : Counts) :=
  Graphical.pick (traceEvent u r T y p) id []

lemma traceList_fiber (u : ℝ) (r T : Time) (y : ℤ) (l : List Slot) :
    MeasurableSet {p | traceList u r T y p = l} := by
  let : MeasurableSpace (List Slot) := ⊤
  have hm : Measurable (traceList u r T y) :=
    measurable_pick (f:=fun _ => id) (a:=fun _ => []) (traceEvent_meas u r T y)
      (fun _ => measurable_const) measurable_const
  exact hm (t:={l}) trivial

lemma traceList_spec (hp : good n) (u : ℝ) (r T : Time) (y : ℤ) (l : List Slot) :
    anchorVisits u n (Ioc r T) y l ↔ traceList u r T y n = l := by
  have hw : Ioc r T ⊆ Iic T := fun _ h => h.2
  have he (m : List Slot) : traceEvent u r T y n m ↔ anchorVisits u n (Ioc r T) y m := by
    simp only [traceEvent,parents_eq hp]
    exact trace_iff hp hw
  obtain ⟨m,hm⟩ := trace_exists hp hw u y
  have ha : traceList u r T y n = m :=
    Graphical.pick_eq (p:=traceEvent u r T y n) id []
      ⟨(he m).mpr hm,fun a h => trace_unique ((he a).mp h) hm⟩
  rw [ha]
  exact ⟨trace_unique hm,fun h => h ▸ hm⟩

lemma trace_word (hp : good n) (u : ℝ) (r T : Time) (y : ℤ) :
    anchorVisits u n (Ioc r T) y (traceList u r T y n) :=
  (traceList_spec hp u r T y _).mpr rfl

/-- Successive visits in the backward list delimit disjoint gaps. -/
lemma trace_order (ho : good n) (hw : w ⊆ Ioc r T)
    (hv : anchorVisits u n w i l) : gapOrder (anchorHistory n) r T l := by
  induction l generalizing w i with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨s,hs,hr,_,rfl,hl⟩ := hv
    have he : stamp (anchorHistory n).1.1 T (slotAt n i s) = s :=
      (arrival_of_ring ho.1 hr (hw hs).2).2
    refine ⟨ih (inter_subset_left.trans hw) hl,?_⟩
    rw [he]
    cases l with
    | nil => exact (hw hs).1
    | cons z l =>
      obtain ⟨t,ht,hq,_,rfl,_⟩ := hl
      exact ((arrival_of_ring ho.1 hq (hw ht.1).2).2).trans_lt ht.2

abbrev TrialPair := (Counts × Counts) × Bits

def trialInput (p : TrialPair) : RepeatInput :=
  ((anchorHistory p.1.1, anchorHistory p.1.2), p.2)

lemma history_meas : Measurable anchorHistory :=
  (measurable_id.prodMk measurable_const).prodMk measurable_const

def gainRead (u : ℝ) (r T : Time) (y : ℤ) (p : TrialPair) :=
  readRepeats r T (traceList u r T y p.1.1) (trialInput p)

lemma gainRead_meas (u : ℝ) (r T : Time) (y : ℤ) : Measurable (gainRead u r T y) := by
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hm : Measurable (traceList u r T y) := measurable_to_countable' (traceList_fiber u r T y)
  have hg : Measurable fun a : List Slot × RepeatInput => readRepeats r T a.1 a.2 :=
    measurable_from_prod_countable_right (readRepeats_meas r T)
  have hp : Measurable trialInput := ((history_meas.comp measurable_fst.fst).prodMk
      (history_meas.comp measurable_fst.snd)).prodMk measurable_snd
  exact hg.comp ((hm.comp measurable_fst.fst).prodMk hp)

lemma gainRead_eq {d : Counts} (hd : good d) (n : Counts) (X : Bits)
    (u : ℝ) (r T : Time) (y : ℤ) :
    gainRead u r T y ((n,d),X) = anchorRepeats n d X r T (traceList u r T y n) := by
  have he : rightHistory (anchorHistory d) = anchorHistory d := rightHistory_eq hd
  simp only [gainRead,trialInput,readRepeats,he,anchorRepeats]

lemma marked {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → Counts} (h : Clocks P D) : MarkedClocks 1 P D (fun _ => full) :=
  all_true (physicalInputs Ω P D h (10,false) (Or.inl rfl))

end TetrominoDeposition.Sh.Meeting

namespace TetrominoDeposition.Sh

open Graphical Cell

theorem anchorRepeatReaders : AnchorRepeatReaders := by
  intro u r T _ y
  refine ⟨Meeting.traceList u r T y, Meeting.gainRead u r T y, Meeting.traceList_fiber u r T y,
    Meeting.gainRead_meas u r T y, ?_⟩
  intro n hn
  exact ⟨Meeting.traceList_spec hn u r T y, fun _ hd X => Meeting.gainRead_eq hd n X u r T y⟩

theorem anchorRepeatTail.{v} : AnchorRepeatTail.{v} := by
  intro δ Ω _ P _ D h r T _ u n hn y l hl k hd b hb hs
  have hm := Meeting.marked h
  have hO : allowedMarks 1 0 (anchorHistory n) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine (Meeting.trace_order hn (Subset.refl _) hl).tail zero_lt_one hm
    (Competition.fixed_order hm) hO (Or.inl rfl) δ hd hb ?_
  norm_num [matchRate]
  linarith

end TetrominoDeposition.Sh
