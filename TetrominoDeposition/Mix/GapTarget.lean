/-
Le Chen. Statement only: the uniform lower bound of the speed gap. Book,
Chapter 14 (L:power-gap-lower, E:power-gap-lower).
-/
module

public import TetrominoDeposition.Ages.Gap

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- **L:power-gap-lower for 0 < α ≤ 1.** `SpeedGap` is the pair of bounds of E:power-gap-lower on
the sticky clock at slope zero, with θ = 1/8: the slope h(t) of the flat horizon is at most
C t^(-ξ) for t ≥ 1, and g(b) - g(0) ≥ c |b|^q for |b| ≤ cap. All constants, the cap h₀ of the book
included, are chosen before the fraction and the realization. The Brownian endpoint α = 0 is not
included. -/
def UniformGap.{v} : Prop :=
  ∃ cap ξ q c C : ℝ, 0 < cap ∧ cap ≤ 1 ∧ 0 < ξ ∧ 1 < q ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.SpeedGap cap ξ q c C

end TetrominoDeposition.Mix
