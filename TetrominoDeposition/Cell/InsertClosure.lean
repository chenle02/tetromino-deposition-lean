module

public import TetrominoDeposition.Cell.CutBin
public import TetrominoDeposition.Cell.PointExt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

theorem insertion_measure (h : MarkedClocks α P N B) (p : Tag) (T : Time) :
    planted P (clocksOf N B) p T (intensity α p.2) =
      distinguished P (clocksOf N B) p T :=
  point_ext fun _ _ hm hs t => cylinder_Iic h p T t hm hs

/-- The single-point insertion formula on the actual marked space,
including tests that depend on clocks outside the interval. -/
theorem insertion : Insertion := by
  intro α Ω _ P _ N B h X p T
  refine ⟨insert_meas p, ?_⟩
  intro F hF
  have mx : Measurable X := clocks_meas h
  exact (distinguished_integral (P := P) mx p T hF).symm.trans
    ((congrArg (fun μ => ∫⁻ z, F z ∂μ) (insertion_measure h p T).symm).trans
      (planted_integral mx p T (intensity α p.2) hF))

end TetrominoDeposition.Cell
