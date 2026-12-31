/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ProposalSkew

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

def afterSplit (p : Divided) : (ParentHistory × ParentHistory) × Bits :=
  ((((p.1.1,p.2.1.1.1),p.2.1.1.2),((p.1.2,p.2.1.2.1),p.2.1.2.2)),p.2.2)

lemma afterSplit_law (μ : Measure Counts) [IsProbabilityMeasure μ] (α β δ : unitInterval) :
    let ν := historyLaw μ α β
    MeasurePreserving afterSplit ((μ.prod μ).prod (marksSplitLaw α β δ))
      ((ν.prod ν).prod (coinLaw δ)) := by
  intro ν
  let M := (coinLaw α).prod (coinLaw β)
  have a := left_assoc μ (coinLaw α) (coinLaw β)
  exact ((((a.prod a).comp (pair_by_side μ μ M M)).prod (MeasurePreserving.id (coinLaw δ))).comp
    (left_assoc (μ.prod μ) (M.prod M) (coinLaw δ)))

theorem proposalLaw : ProposalLaw.{v} := by
  intro α β δ Ω _ P _ N B R h hr H μ
  have he : μ = historyLaw (P.map N) α β := parent_map h hr
  have : IsProbabilityMeasure (P.map N) := (Measure.isProbabilityMeasure_map_iff
    h.1.1.aemeasurable).mpr inferInstance
  have hh : MeasurePreserving H P (historyLaw (P.map N) α β) :=
    ⟨parentRecord_meas h hr,he⟩
  rw [he]
  exact (afterSplit_law (P.map N) α β δ).comp ((potential_law h β δ).comp
    ((beforeSplit_law (P.map N) α β δ).comp (hh.prod (MeasurePreserving.id (fieldLaw δ)))))

theorem proposalExperiment : ProposalExperiment.{v} :=
  ⟨candidateClocks,streamMarks,proposalLaw⟩

end TetrominoDeposition.Cell
