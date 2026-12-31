/-
Le Chen. Projection of the Poisson estimates to the shared scale table. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target
public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

/-- Row 8B-P. Keep the three moment conditions and both time rows
at the same observation, scale, match and comparison factors. -/
def TableProjection.{u} : Prop :=
  ∀ {L : ℕ} [NeZero L] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → Surface L} {B : ℝ → ℝ} {T t k K : ℝ},
    PoissonEstimates.table P H B T t k K → ScaleTable P H B T t k K

end TetrominoDeposition.Ring
