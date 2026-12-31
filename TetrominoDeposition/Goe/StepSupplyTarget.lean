/-
Le Chen. T:goe-flat, the link from unit U6 to unit U8, statement only: two evolutions in the
final units, the second with its reverse steps, satisfy the hypotheses of L:goe-step. Book,
Chapter 18 (the hypotheses of L:goe-gap, the three properties used by L:goe-step).
-/
module

public import TetrominoDeposition.Goe.EvolutionTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Goe

/-- **The hypotheses of the comparison step.** For every Brownian input of rate two, the steps of
two evolutions in the final units satisfy `StepHypotheses`. The first evolution takes the place
of the candidate and the second, with its reverse steps, the place of the reference. -/
def StepSupply : Prop :=
  ∀ (Ω₁ Ω₂ S : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (Q : Measure S) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q]
    (K₁ : Ω₁ → Field) (K₂ : Ω₂ → Field) (B : S → ℝ → ℝ),
    UnitEvolution P₁ K₁ → UnitEvolution P₂ K₂ → ReverseSteps P₂ K₂ → TwoSidedMotion Q B →
    StepHypotheses P₁ (stepsOf K₁) P₂ (stepsOf K₂) Q B

end TetrominoDeposition.Goe
