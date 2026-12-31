/-
Le Chen. Strict convexity of the speed near zero at the Brownian endpoint α = 0, statement
only. Book, Chapter 14, P:power-strict at α = 0. It is a part of unit F5 of plan (c).
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Speed.StrictNearZeroTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

universe u

/-- **P:power-strict at α = 0.** The speed g of the Brownian model exists. Each nontrivial
interval on which g is affine lies in a ray on which g is given by the same line, and g is
strictly convex on some interval [-a, a]. -/
def BrownianStrict : Prop :=
  ∃ g : ℝ → ℝ, ScoreSpeed.{u} 0 g ∧ Speed.AffineRays g ∧
    ∃ a : ℝ, 0 < a ∧ StrictConvexOn ℝ (Icc (-a) a) g

end TetrominoDeposition.Mix
