/-
Le Chen. Count possible meetings conditionally on the exterior. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Induction
public import TetrominoDeposition.Shells.Free.Proof
public import TetrominoDeposition.Shells.Insertion.Proof
public import TetrominoDeposition.Shells.Common.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

universe u

/-- Use the free-time moment, translated insertion and common launch
on the same ordinary line with its original scale functions. -/
theorem conditionalCount : ConditionalCount.{u} := by
  intro hc hline α hα Ω _ P _ N B hcl g f R Q μ v S hs hclock hbins hgain hcost
  have ho : Insertion.Original R f μ := Insertion.original_clocks hcl
  have : IsProbabilityMeasure μ :=
    ho.pres.map_eq ▸ (Measure.isProbabilityMeasure_map_iff
      ho.pres.measurable.aemeasurable).mpr inferInstance
  have hfree := Free.conditionalFreeTimes hline α hα Ω P N B hcl S hs hclock hbins hcost
  have hshare := Common.conditionalCommon hc hline Insertion.translatedInsertion
    α hα Ω P N B hcl S hs hclock hgain hcost hfree
  exact estimate ho (fun X hx => (hline.2.1 X hx).1) hs hshare

end TetrominoDeposition.Shells.Count
