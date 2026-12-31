module

public import TetrominoDeposition.Cell.ColumnMass
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}

/-- Integrate the inequality with the other coordinates fixed. -/
lemma section_le [DecidableEq ι] [Fintype ι] [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {U V : Set (∀ i, X i)} (i : ι)
    (h : ∀ y, μ i {z | update y i z ∈ U} ≤ μ i {z | update y i z ∈ V}) :
    Measure.pi μ U ≤ Measure.pi μ V := by
  have hu := (Set.to_countable U).measurableSet
  have hv := (Set.to_countable V).measurableSet
  rw [← lintegral_indicator_one hu, ← lintegral_indicator_one hv]
  apply lintegral_le_of_lmarginal_le {i} (measurable_const.indicator hu)
    (measurable_const.indicator hv)
  rw [lmarginal_singleton,lmarginal_singleton]
  intro y
  have e (S : Set (∀ i, X i)) :
      (∫⁻ z, (S.indicator 1 : _ → ℝ≥0∞) (update y i z) ∂μ i) =
        μ i {z | update y i z ∈ S} := by
    rw [← lintegral_indicator_one (Set.to_countable _).measurableSet]
    apply lintegral_congr
    intro z
    simp [Set.indicator]
  exact (e U).le.trans ((h y).trans (e V).ge)

end TetrominoDeposition.Cell
