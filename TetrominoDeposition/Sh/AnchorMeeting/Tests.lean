/-
Le Chen. T:sh-order. Events in the finite comparison. Book, Chapters 13 and 20. Adapted from
Cell.MeetingTests and MeetingHits. All observables use only the counts of a marked record, even for
the changed allocation.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Price
public import TetrominoDeposition.Sh.AnchorMeeting.Couple
public import TetrominoDeposition.Cell.MeetingNumbers

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

def lineValue (u : ℝ) (p : ParentHistory) (T : Time) := height u p.1.1 T

def readAncestor (u : ℝ) (r T : Time) (p : ParentHistory) := origin u r T p.1.1

def readVisits (u : ℝ) (r T : Time) (i : ℤ) (p : ParentHistory) := traceList u r T i p.1.1

def repeatValue (u : ℝ) (r T : Time) (i : ℤ) (p : RepeatInput) :=
  gainRead u r T i ((p.1.1.1.1,p.1.2.1.1),p.2)

lemma line_meas (u : ℝ) (T : Time) (i : ℤ) :
    Measurable fun p => lineValue u p T i := by
  obtain ⟨f,hf,he⟩ := Sh.causal 1 0 T i
  simp only [lineValue,height,xi,Sh.run,he]
  exact hf.comp (((measurable_stopped T).comp
    (measurable_fst.fst.prodMk measurable_const)).prodMk measurable_const)

lemma readAncestor_meas (u : ℝ) (r T : Time) : Measurable (readAncestor u r T) :=
  (origin_meas u r T).comp measurable_fst.fst

lemma readAncestor_eq {p : ParentHistory} (hp : good p.1.1) (u : ℝ) (r T : Time) :
    readAncestor u r T p = anchorAncestor u r T p.1.1 :=
  origin_eq hp u r T

lemma readVisits_fiber (u : ℝ) (r T : Time) (i : ℤ) (l : List Slot) :
    MeasurableSet {p | readVisits u r T i p = l} :=
  measurable_fst.fst (traceList_fiber u r T i l)

lemma visit_word {p : ParentHistory} (hp : good p.1.1) (u : ℝ) (r T : Time) (i : ℤ) :
    anchorVisits u p.1.1 (Ioc r T) i (readVisits u r T i p) :=
  trace_word hp u r T i

lemma repeatValue_meas (u : ℝ) (r T : Time) (i : ℤ) : Measurable (repeatValue u r T i) :=
  (gainRead_meas u r T i).comp
    ((measurable_fst.fst.fst.fst.prodMk measurable_fst.snd.fst.fst).prodMk measurable_snd)

lemma repeatValue_eq (hd : good D.1.1) (O : ParentHistory) (X : Bits)
    (u : ℝ) (r T : Time) (i : ℤ) :
    repeatValue u r T i ((O,D),X) = anchorRepeats O.1.1 D.1.1 X r T (readVisits u r T i O) :=
  gainRead_eq hd O.1.1 X u r T i

def offBand (u : ℝ) (T : Time) (a b : ℝ) (i : ℤ) :=
  {p | lineValue u p T i - u*(i:ℝ) ∉ Icc a (a+b)}

lemma offBand_meas (u : ℝ) (T : Time) (a b : ℝ) (i : ℤ) :
    MeasurableSet (offBand u T a b i) :=
  (((line_meas u T i).sub measurable_const) measurableSet_Icc).compl

lemma offBand_zero (u : ℝ) (T : Time) (a b : ℝ) (p : ParentHistory) :
    p ∈ offBand u T a b 0 ↔ lineValue u p T 0 ∉ Icc a (a+b) := by
  simp [offBand]

lemma offBand_shift (h : Clocks P N) (B R : Ω → Bits)
    (u : ℝ) (T : Time) (a b : ℝ) (i : ℤ) :
    ∀ᵐ ω ∂P, parentRecord N B R ω ∈ offBand u T a b i ↔
      anchorHistory (shift i (N ω)) ∈ offBand u T a b 0 := by
  filter_upwards [(depth_and_good h).2] with ω hn
  have he := height_shift hn u T i i
  rw [sub_self] at he
  rw [offBand_zero]
  change (xi 1 (N ω) T u i - u*i ∉ Icc a (a+b)) ↔ xi 1 (shift i (N ω)) T u 0 ∉ Icc a (a+b)
  rw [he]

def markedCost (u : ℝ) (r T : Time) (Λ : Finset ℤ) (E : ℤ → Set ParentHistory)
    (p : ParentHistory) : ℝ :=
  ∑ i ∈ Λ, eventUnit (readAncestor u r T p i = 0 ∧ p ∈ E i)

lemma markedCost_meas (u : ℝ) (r T : Time) (Λ : Finset ℤ)
    (he : ∀ i, MeasurableSet (E i)) : Measurable (markedCost u r T Λ E) :=
  Finset.measurable_fun_sum Λ fun i _ => eventUnit_meas
    ((measurableSet_eq_fun (readAncestor_meas u r T).eval measurable_const).inter (he i))

lemma markedCost_bounds (u : ℝ) (r T : Time) (Λ : Finset ℤ)
    (E : ℤ → Set ParentHistory) (p : ParentHistory) :
    0 ≤ markedCost u r T Λ E p ∧ markedCost u r T Λ E p ≤ (Λ.card:ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ => (eventUnit_bounds _).1,?_⟩
  exact (Finset.sum_le_sum (s:=Λ) fun i _ => (eventUnit_bounds
    (readAncestor u r T p i = 0 ∧ p ∈ E i)).2).trans_eq (by simp)

end TetrominoDeposition.Sh.Meeting.Box
