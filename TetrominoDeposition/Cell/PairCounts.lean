/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.TrialFields
public import TetrominoDeposition.Cell.CandidateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

def pairCounts (z : Counts × Bits) :=
  (portion true z.1 z.2,portion false z.1 z.2)

lemma pairCounts_meas : Measurable pairCounts := by
  have hm : Measurable candidates :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply (2*t)).comp (measurable_pi_apply i)
  exact ((stream_measurable true).comp ((hm.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((stream_measurable false).comp ((hm.comp measurable_fst).prodMk measurable_snd))

lemma pairCounts_law (h : MarkedClocks α P N B) :
    MeasurePreserving pairCounts ((P.map N).prod (coinLaw unitInterval.half))
      ((P.map N).prod (P.map N)) := by
  let Q := coinLaw unitInterval.half
  have he := mask_extend h
  have hN : MeasurePreserving N P (P.map N) := ⟨h.1.1,rfl⟩
  apply mp_of_first (hN.prod (MeasurePreserving.id Q)) pairCounts_meas
  let X := fun e (x : Ω × Bits) => portion e (N x.1) x.2
  have hx (e : Bool) : RateOne (P.prod Q) (X e) := portion_clock he e
  have hd (e : Bool) : IdentDistrib (X e) N (P.prod Q) P :=
    independent_family (hx e).2.2.1 h.1.2.2.1
      (fun _ => (hx e).1.eval) (fun _ => h.1.1.eval) fun i => site_law (hx e) h.1 i i
  refine ⟨pairCounts_meas.comp (hN.prod (MeasurePreserving.id Q)).measurable,?_⟩
  exact ((portion_indep he).map_prod_eq_prod_map_map (hx true).1.aemeasurable
    (hx false).1.aemeasurable).trans (congrArg₂ Measure.prod (hd true).map_eq (hd false).map_eq)

end TetrominoDeposition.Cell
