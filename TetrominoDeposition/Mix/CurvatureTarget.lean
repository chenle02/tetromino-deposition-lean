/-
Le Chen. Statement only: strict convexity of the speed near zero, with a
common lower bound. Book, Chapter 14, P:power-strict, second and third sentences
(E:power-strict-convex). The first sentence, on affine intervals and rays, is not part of the
statement.
-/
module

public import TetrominoDeposition.Ages.Scales

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- **E:power-strict-convex for 0 < α ≤ 1.** `curvature u h` is half of the second difference
g(u+h) + g(u-h) - 2 g(u) of the sticky speed. The radius H is chosen before everything else, and
the bound δ after the step h but before the fraction, the realization and the slope. The Brownian
endpoint α = 0 is not included. -/
def UniformCurvature.{v} : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h ≤ H → ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u : ℝ), |u| ≤ H - h → δ ≤ X.curvature u h

end TetrominoDeposition.Mix
