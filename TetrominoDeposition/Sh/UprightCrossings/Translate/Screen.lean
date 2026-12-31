/-
Le Chen. T:sh-order, I13e–g. D3. Local full-measure tests on the input before the choice
of lines. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Distribution

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

variable {μ : Measure AxisZ} {m : Motion μ} {q : Strip}
  {V : Type} [MeasurableSpace V] {ν : Measure V} {read : Reader} {draw : Code → V → Code}
  {ι : Type} [Fintype ι] {Θ : Measure (ι → Clock)}

lemma ends_meas (q : Strip) : MeasurableSet {X : Clock | q.ends X} := by
  have he : {X : Clock | q.ends X} = {X : Clock | Lines.Still reader q.a X.1} ∩
      {X : Clock | Lines.Still reader (q.a+q.d*q.r) X.1} := by
    ext X
    simp only [mem_inter_iff,mem_ofPred_eq,Lines.still_iff reader_extract X.2]
    exact forall_and
  rw [he]
  exact ((Lines.still_meas reader_extract _).preimage measurable_subtypeVal).inter
    ((Lines.still_meas reader_extract _).preimage measurable_subtypeVal)

lemma ends_local (hq : 0 < q.d*q.r) {X Y : Clock} (he : Agree q.whole X.1 Y.1) :
    q.ends X ↔ q.ends Y := by
  have ht := le_add_of_nonneg_right (a := q.a) hq.le
  exact forall_congr' fun z =>
    and_congr (not_congr (he _ ⟨le_rfl,ht⟩ z trivial)) (not_congr (he _ ⟨ht,le_rfl⟩ z trivial))

lemma nonzero_meas (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hm : Measurable (uncurry draw)) :
    MeasurableSet {w : (ι → Clock) × V | ∀ i, q.nonzero read draw (w.1 i) w.2} :=
  Graphical.test_forall fun i => (avoids_meas _ _).preimage ((code_meas hr hq hm).comp
    (show Measurable (fun w : (ι → Clock) × V => (w.1 i,w.2)) from
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))

def eligible (q : Strip) (read : Reader) (draw : Code → V → Code)
    (ν : Measure V) (X : ι → Clock) : Prop :=
  (∀ i, q.ends (X i)) ∧ ∀ᵐ x ∂ν, ∀ i, q.nonzero read draw (X i) x

lemma eligible_meas [IsProbabilityMeasure ν] (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hm : Measurable (uncurry draw)) :
    MeasurableSet {X : ι → Clock | q.eligible read draw ν X} := by
  have hn := nonzero_meas (ι := ι) hr hq hm
  simp only [eligible,ae_iff]
  exact (Graphical.test_forall fun i => (ends_meas q).preimage (measurable_pi_apply i)).inter
    (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := ν) hn.compl) measurable_const)

omit [Fintype ι] in
lemma eligible_local (hr : Extraction read) (hq : 0 < q.d*q.r)
    {X Y : ι → Clock} (ha : ∀ i, Agree q.whole (X i).1 (Y i).1) :
    q.eligible read draw ν X ↔ q.eligible read draw ν Y := by
  refine and_congr (forall_congr' fun i => ends_local hq (ha i)) ?_
  apply Filter.eventually_congr
  exact Eventually.of_forall fun x => forall_congr' fun i => by
    unfold nonzero code
    rw [read_eq hr hq (whole_core (ha i))]

def screen (m : Motion μ) (q : Strip) (read : Reader) (draw : Code → V → Code)
    (ν : Measure V) (G : Set (ι → Clock)) :=
  {X | q.eligible read draw ν X ∧ m.group q X ∈ G}

variable [IsProbabilityMeasure ν]

lemma screen_meas (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hm : Measurable (uncurry draw)) {G : Set (ι → Clock)} (hG : MeasurableSet G) :
    MeasurableSet (screen m q read draw ν G) :=
  (eligible_meas hr hq hm).inter (hG.preimage (m.group_meas q))

lemma screen_mass (h : Quiet μ) (hΘ : Coupled Θ μ q.core)
    (ha : ∀ᵐ w ∂Θ.prod ν, ∀ i, q.nonzero read draw (w.1 i) w.2)
    {G : Set (ι → Clock)} (hG : MeasurableSet G) :
    Θ.real (screen m q read draw ν G) = (Θ.map (m.group q)).real G := by
  have he : screen m q read draw ν G =ᵐ[Θ] (m.group q) ⁻¹' G := by
    filter_upwards [ends_ae h hΘ,Measure.ae_ae_of_ae_prod ha] with X hx hx'
    exact and_iff_right (show q.eligible read draw ν X from ⟨hx,hx'⟩)
  rw [measureReal_congr he,measureReal_def,measureReal_def,Measure.map_apply (m.group_meas q) hG]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
