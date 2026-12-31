/-
Le Chen. T:sh-order. Reading stopped trials and their charge. Book, Chapters 13 and
20. Adapted from Cell.MaskReader, ReadDecision, ReadChanged and SelectedBox.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Trials

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

def readEligible (u : ℝ) (r T : Time) (p : ParentHistory) (K : Bits) (z : Slot) :=
  let t := stamp (candidates p.1.1) T z
  let n := (maskedHistory p K true).1.1
  decide (readSite u r T false n t (z.1 + readOffset u T n t z.1) = 0)

lemma readEligible_meas (u : ℝ) (r T : Time) (z : Slot) :
    Measurable fun a : ParentHistory × Bits => readEligible u r T a.1 a.2 z := by
  have hd := measurable_of_countable (fun j : ℤ => decide (j = 0))
  have hi : Measurable fun x : (Counts × Time) × ℤ => readSite u r T false x.1.1 x.1.2 x.2 :=
    measurable_from_prod_countable_left fun i =>
      site_meas measurable_fst measurable_snd u r T false i
  have hn := (masked_meas true).fst.fst
  have ht : Measurable fun a : ParentHistory × Bits => stamp (candidates a.1.1.1) T z :=
    stamp_measurable (candidates_meas.comp measurable_fst.fst.fst) T z
  exact hd.comp (hi.comp ((hn.prodMk ht).prodMk
    (measurable_const.add (Meeting.offset_meas hn ht u T z.1))))

lemma Schedule.read_eligible (h : Schedule Λ r T p.1.1 J)
    (hp : good p.1.1) (hz : z ∈ J) (u : ℝ) (K : Bits) :
    readEligible u r T p K z = slotEligible u r T p K z := by
  have hn := masked_good (p:=p) hp K true
  have ht := (h.time hp hz).1.2
  simp only [readEligible,offset_eq hn ht,open_read hn ht,slotEligible,testCandidate,eligible]

def readRule (u : ℝ) (r T : Time) (J : List Slot)
    (a : ParentHistory × TrialField) (z : Slot) : Retention.Rule := fun l =>
  readEligible u r T a.1
    (writeMask J (exteriorMask J (keepMask a.2)) l.reverse) z

lemma readRule_meas (u : ℝ) (r T : Time) (J : List Slot) (z : Slot) (l : List Bool) :
    Measurable fun a => readRule u r T J a z l := by
  unfold readRule
  have hm : Measurable fun a : ParentHistory × TrialField =>
      writeMask J (exteriorMask J (keepMask a.2)) l.reverse :=
    (write_meas J l.reverse).comp ((outside_meas J).comp (keep_meas.comp measurable_snd))
  exact test_pair_meas (F:=fun p k => readEligible u r T p k z)
    (readEligible_meas u r T z) measurable_fst hm

def readDecision (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot)
    (a : ParentHistory × TrialField) : State :=
  Retention.run δ true (J.map (readRule u r T J a)) initial (J.map a.2)

lemma readDecision_eq (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) :
    readDecision δ u r T J (p,x) = decision δ u r T p J x := by
  let k := exteriorMask J (keepMask x)
  have he : J.map (readRule u r T J (p,x)) = J.map (slotRule u r T p J k) :=
    List.map_congr_left fun z hz => funext fun l =>
      h.read_eligible hp hz u (writeMask J k l.reverse)
  exact congrArg (fun L => Retention.run δ true L initial (J.map x)) he

def readChanged (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot)
    (a : InputTrial) : Bits :=
  writeMask J (exteriorMask J (keepMask a.2)) (readDecision δ u r T J a).past.reverse

def readStop (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot)
    (a : InputTrial) : ℝ :=
  if 2 ≤ (readDecision δ u r T J a).density then 1 else 0

lemma readChanged_meas (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot) :
    Measurable (readChanged δ u r T J) :=
  measurable_run (E:=readRule u r T J) (readRule_meas u r T J)
    (Y:=Prod.snd) measurable_snd δ J initial
    (fun b a => writeMask J (exteriorMask J (keepMask a.2)) b.past.reverse)
    (fun _ => (write_meas J _).comp ((outside_meas J).comp (keep_meas.comp measurable_snd)))

lemma readStop_meas (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot) :
    Measurable (readStop δ u r T J) :=
  measurable_run (E:=readRule u r T J) (readRule_meas u r T J)
    (Y:=Prod.snd) measurable_snd δ J initial
    (fun b _ => if 2 ≤ b.density then (1:ℝ) else 0) (fun _ => measurable_const)

def readCost (u : ℝ) (r T : Time) (J : List Slot) (a : InputTrial) : ℝ :=
  ((J.filter (readEligible u r T a.1 (keepMask a.2))).length : ℝ)

lemma readCost_eq (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (x : TrialField) :
    readCost u r T J (p,x) = ordinaryCost u r T p J x := by
  have he := List.filter_congr (p:=readEligible u r T p (keepMask x))
    (q:=slotEligible u r T p (keepMask x)) (l:=J) (fun z hz => h.read_eligible hp hz u _)
  exact congrArg (fun l : List Slot => (l.length : ℝ)) he

lemma readCost_meas (u : ℝ) (r T : Time) (J : List Slot) :
    Measurable (readCost u r T J) := by
  induction J with
  | nil => unfold readCost; simp
  | cons z J ih =>
    have hm : Measurable fun a : InputTrial => readEligible u r T a.1 (keepMask a.2) z :=
      test_pair_meas (F:=fun p k => readEligible u r T p k z)
        (readEligible_meas u r T z) measurable_fst (keep_meas.comp measurable_snd)
    have he : readCost u r T (z::J) = fun a : InputTrial =>
        if readEligible u r T a.1 (keepMask a.2) z then readCost u r T J a + 1
        else readCost u r T J a := by
      funext a
      simp only [readCost,List.filter_cons]
      split <;> simp
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      (ih.add measurable_const) ih

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

/-- Select a finite schedule on each clock history. Correctness
on good clocks suffices for all three measurable versions. -/
lemma clock_readers (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (Λ : Finset ℤ) (δ : unitInterval) (u : ℝ) (r T : Time) :
    let H := parentRecord N B R
    let Q := P.prod (fieldLaw δ)
    let J := fun ω => readBox Λ r T (N ω)
    AEMeasurable (fun z : Ω × TrialField => ordinaryCost u r T (H z.1) (J z.1) z.2) Q ∧
    AEMeasurable (fun z : Ω × TrialField => boxStop δ u r T (H z.1) (J z.1) z.2) Q ∧
    AEMeasurable (fun z : Ω × TrialField => accelerated δ u r T (H z.1) (J z.1) z.2) Q := by
  intro H Q J
  let f (z : Ω × TrialField) : InputTrial := (H z.1,z.2)
  have mf : Measurable f :=
    ((parentRecord_meas h hr).comp measurable_fst).prodMk measurable_snd
  have he : ∀ᵐ z ∂Q, good (H z.1).1.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2] with z hz
    exact hz
  have hc (ω) (hp : good (H ω).1.1) : Schedule Λ r T (H ω).1.1 (J ω) :=
    (readBox_spec hp Λ r T _).mpr rfl
  refine ⟨((selectBox_meas Λ r T (readCost_meas u r T)).comp mf).aemeasurable.congr ?_,
    ((selectBox_meas Λ r T (readStop_meas δ u r T)).comp mf).aemeasurable.congr ?_,?_⟩
  · filter_upwards [he] with z hz
    exact readCost_eq (hc z.1 hz) hz u z.2
  · filter_upwards [he] with z hz
    exact congrArg (fun b : State => if 2 ≤ b.density then (1:ℝ) else 0)
      (readDecision_eq (hc z.1 hz) hz δ u z.2)
  · have hm := (masked_meas true).comp (measurable_fst.prodMk
      (selectBox_meas Λ r T (readChanged_meas δ u r T)))
    apply (hm.comp mf).aemeasurable.congr
    filter_upwards [he] with z hz
    exact congrArg (fun b : State => maskedHistory (H z.1)
      (writeMask (J z.1) (exteriorMask (J z.1) (keepMask z.2)) b.past.reverse) true)
      (readDecision_eq (hc z.1 hz) hz δ u z.2)

end TetrominoDeposition.Sh.Meeting.Box
