/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.CombineLaws
public import TetrominoDeposition.Cell.StreamMarkClosure
public import TetrominoDeposition.Cell.FreshSlot
public import TetrominoDeposition.Cell.PriorityExtend

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

lemma trial_pair_law (δ : unitInterval) :
    MeasurePreserving (fun x => (keepMask x,extraMask x)) (fieldLaw δ)
      ((coinLaw unitInterval.half).prod (coinLaw δ)) := by
  let f := fun p : Bits × Bits => fun j => (p.1 j,p.2 j)
  have h : MeasurePreserving f ((coinLaw unitInterval.half).prod (coinLaw δ))
      (fieldLaw δ) := by
    refine ⟨Measurable.of_eval fun j => measurable_fst.eval.prodMk measurable_snd.eval,?_⟩
    exact Measure.infinitePi_prod_infinitePi
      (ν:=fun _ : Slot => bernoulliMeasure true false δ)
      (fun _ => bernoulliMeasure true false unitInterval.half)
  have mk : Measurable keepMask := Measurable.of_eval fun j => (measurable_pi_apply j).fst
  have ma : Measurable extraMask := Measurable.of_eval fun j => (measurable_pi_apply j).snd
  exact mp_back h (mk.prodMk ma) fun _ => rfl

lemma mask_extend (h : MarkedClocks α P N B) :
    MarkedClocks unitInterval.half (P.prod (coinLaw unitInterval.half))
      (N ∘ Prod.fst) Prod.snd := by
  let Q := coinLaw unitInterval.half
  have hs : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  refine ⟨(pull_marked h (Q:=P.prod Q) measurePreserving_fst).1,measurable_snd,
    indepFun_prod h.1.1 measurable_id,?_,?_⟩
  · exact pull_indep hs (fun i => measurable_pi_apply i) (coin_iid unitInterval.half)
  · exact fun i => ((coin_eval _ i).comp hs).hasLaw

end TetrominoDeposition.Cell
