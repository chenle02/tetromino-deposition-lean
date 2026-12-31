/-
Le Chen. U7 candidate, L:goe-drift, Chapter 18. The continuum step after the short-time
covariance limit.
-/
module

public import TetrominoDeposition.Goe.CandidateMeanTarget
public import TetrominoDeposition.Goe.CandidateMeanTiltTarget
public import TetrominoDeposition.Goe.DriftTarget
public import TetrominoDeposition.Goe.BrownianLineTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Goe.FlatTransfer

/-- CM5. Identify the linear-in-time mean of the candidate at every drift.
Only one positive base duration is needed for the short-time sequence. -/
def IdentifyCurrent : Prop :=
  LineDrift → EvenTiltEstimate →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field)
    (D : ℝ≥0) (Λ h : ℝ), 0 < D → 0 < Λ → h ∈ Icc (1 : ℝ) 2 →
    CandidateField P K → Evolution P K D →
    StepTail P (stepsOf K) D → OutputContinuous P (stepsOf K) D → CurrentLinear P K D →
    ShortResponse P K D Λ h → MeanCurrent P K D (Λ / 2)

/-- The U7 export while the two U6 statements are external. All the CM
steps and the Brownian change of drift must be discharged internally. -/
def CandidateMeanOfDrift : Prop := StepTailTarget → DriftTarget → CandidateMean

end TetrominoDeposition.Goe.FlatTransfer
