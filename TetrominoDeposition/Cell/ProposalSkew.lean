/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ProposalMarks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

abbrev Potential := (Counts × Bits) × ThreeMarks
abbrev Divided := (Counts × Counts) × SplitMarks

def beforeSplit (z : ParentHistory × TrialField) : Potential :=
  ((z.1.1.1,keepMask z.2),(z.1.1.2,z.1.2),extraMask z.2)

lemma beforeSplit_law (μ : Measure Counts) [IsProbabilityMeasure μ] (α β δ : unitInterval) :
    MeasurePreserving beforeSplit ((historyLaw μ α β).prod (fieldLaw δ))
      ((μ.prod (coinLaw unitInterval.half)).prod (threeLaw α β δ)) :=
  (pair_by_side μ ((coinLaw α).prod (coinLaw β)) (coinLaw unitInterval.half) (coinLaw δ)).comp
    ((measurePreserving_prodAssoc μ (coinLaw α) (coinLaw β)).prod (trial_pair_law δ))

def splitPotential (p : Potential) : Divided :=
  (pairCounts p.1,splitAtMask p.1.2 p.2)

lemma potential_law (h : MarkedClocks α P N B) (β δ : unitInterval) :
    let μ := P.map N
    MeasurePreserving splitPotential ((μ.prod (coinLaw unitInterval.half)).prod (threeLaw α β δ))
      ((μ.prod μ).prod (marksSplitLaw α β δ)) := by
  intro μ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    h.1.1.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (threeLaw α β δ) := by unfold threeLaw; infer_instance
  apply (pairCounts_law h).skew_product
    (g:=fun p x => splitAtMask p.2 x) splitAtMask_meas
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae rich_mask_ae] with p hp
  exact (marks_at α β δ hp).map_eq

end TetrominoDeposition.Cell
