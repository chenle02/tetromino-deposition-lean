/-
Le Chen. T:rc-scales, statement only: the ring estimates in terms of the line scales. Book,
Chapter 1.
-/
module

public import TetrominoDeposition.Ring.ScaleEstimates.Target
public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Cell Shells.Variables

/-- **T:rc-scales, statement only.** Fix 0 < α ≤ 1. Here v is the speed on the line, the same
on every marked space, and `kappa v x` is v x - v 0. For every t > 0 the number B(t) is the one
positive solution b of t κ(1/b) = b, so the third and fourth lines determine B on (0, ∞).
`ScaleEstimates` contains the three displays and the stationary width for this B. It reads B
only at times t ≥ s, with s ≥ 1. -/
def RcScales.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧
      (∀ t : ℝ, 0 < t → 0 < B t ∧ t * kappa v (1 / B t) = B t) ∧
      (∀ t b : ℝ, 0 < t → 0 < b → t * kappa v (1 / b) = b → b = B t) ∧
      ScaleEstimates.{u} α B

end TetrominoDeposition.Ring
