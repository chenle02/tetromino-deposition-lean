module

public import TetrominoDeposition.Cell.FieldExt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {μ ν : Measure (ClockField × Time)} {D : Set ClockField} {U : Set Time}

lemma on_time (μ : Measure (ClockField × Time)) (D : Set ClockField) (hu : MeasurableSet U) :
    ((μ.restrict (Prod.fst ⁻¹' D)).map Prod.snd) U = μ (D ×ˢ U) := by
  rw [Measure.map_apply measurable_snd hu, Measure.restrict_apply (measurable_snd hu)]
  congr 1
  ext x
  simp [and_comm]

lemma on_field (μ : Measure (ClockField × Time)) (U : Set Time) (hd : MeasurableSet D) :
    ((μ.restrict (Prod.snd ⁻¹' U)).map Prod.fst) D = μ (D ×ˢ U) := by
  rw [Measure.map_apply measurable_fst hd, Measure.restrict_apply (measurable_fst hd)]
  rfl

/-- Test first on observations at finitely many times and an upper
threshold for the distinguished point, then extend both variables. -/
lemma point_ext [IsFiniteMeasure μ]
    (h : ∀ s D, MeasurableSet D → Sees s D →
      ∀ t, μ (D ×ˢ Iic t) = ν (D ×ˢ Iic t)) : μ = ν := by
  apply Measure.ext_prod
  intro D U hd hu
  rw [← on_field μ U hd, ← on_field ν U hd]
  suffices h' : (μ.restrict (Prod.snd ⁻¹' U)).map Prod.fst =
      (ν.restrict (Prod.snd ⁻¹' U)).map Prod.fst by rw [h']
  apply field_ext
  intro s A ha hs
  rw [on_field _ U ha,on_field _ U ha, ← on_time μ A hu, ← on_time ν A hu]
  suffices h' : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
      (ν.restrict (Prod.fst ⁻¹' A)).map Prod.snd by rw [h']
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [on_time _ A measurableSet_Iic, on_time _ A measurableSet_Iic]
  exact h s A ha hs t

end TetrominoDeposition.Cell
