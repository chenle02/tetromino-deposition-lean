/-
Le Chen. Line powers and the count noise input. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Crossover

/-- Row 8A. Compare the variance bounds on one flat line solution.
The same solution supplies the input to 6C with η = 1/6. The squared
scale needs no sign hypothesis. Use the positive branch for B itself. -/
def LinePowers.{u} : Prop :=
  ∀ (α : unitInterval) (B : ℝ → ℝ), LineVarianceInput.{u} α B LinePower →
    LineVarianceInput.{u} α B NoiseLower ∧
    ∃ s k K : ℝ, 1 ≤ s ∧ 0 < k ∧ k ≤ K ∧ ∀ t : ℝ, s ≤ t →
      bounds k K ((B t)^2) (t^(2/3:ℝ)) ∧
      (0 < B t → bounds k K (B t) (t^(1/3:ℝ)))

end TetrominoDeposition.Ring
