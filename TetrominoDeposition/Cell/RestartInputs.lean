/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.SplitCounts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

def recordOf (N : Ω → Counts) (B : Ω → Marks) (ω : Ω) : Catalogue := (N ω,B ω)

omit [IsProbabilityMeasure P] in
lemma record_meas (h : Inputs μ P N B) : Measurable (recordOf N B) :=
  h.1.1.prodMk h.2.1

lemma cut_joint (h : Inputs μ P N B) (a : Time) :
    let X := recordOf N B
    P.map (cutPair a ∘ X) = (P.map (atCut a ∘ X)).prod (P.map X) := by
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff h.2.1.aemeasurable).mpr inferInstance
  have hm := record_meas h
  have he : P.map (recordOf N B) = (P.map N).prod (P.map B) :=
    h.2.2.1.map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable
  dsimp only
  rw [← Measure.map_map (cutPair_meas a) hm,← Measure.map_map (atCut_meas a) hm,he,
    replace_marks h a,replace_counts h a,← Measure.map_prod_map _ _ (atCut_meas a) measurable_id,
    Measure.map_id]

lemma cut_inputs (h : Inputs μ P N B) (a : Time) :
    let X := recordOf N B
    IndepFun (atCut a ∘ X) (resumeAt a ∘ X) P ∧ IdentDistrib (resumeAt a ∘ X) X P P := by
  have m := record_meas h
  have ma := ((atCut_meas a).comp m).aemeasurable (μ := P)
  have mr := ((resume_meas a).comp m).aemeasurable (μ := P)
  have : IsProbabilityMeasure (P.map (atCut a ∘ recordOf N B)) :=
    (Measure.isProbabilityMeasure_map_iff ma).mpr inferInstance
  have e : P.map (resumeAt a ∘ recordOf N B) = P.map (recordOf N B) := by
    have k := congrArg (Measure.map Prod.snd) (cut_joint h a)
    rw [Measure.map_map measurable_snd ((cutPair_meas a).comp m),
      Measure.map_snd_prod,measure_univ,one_smul] at k
    exact k
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map ma mr).mpr ?_,mr,m.aemeasurable,e⟩
  rw [e]
  exact cut_joint h a

end TetrominoDeposition.Cell
