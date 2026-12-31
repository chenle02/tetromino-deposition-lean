/-
Le Chen. Statement only: the uniform modulus of the derivative of the
speed. Book, Chapter 14 (L:power-modulus, first line of E:power-modulus). The other display of
the lemma, E:power-modulus-difference, is not part of the statement.
-/
module

public import TetrominoDeposition.Ages.StickyClock

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- The first line of E:power-modulus for 0 < α ≤ 1. The sticky speed g is differentiable on
[-a,a], and its derivative is Hölder there. The band a, the power γ and the constant C are chosen
before the fraction and the realization. The Brownian endpoint α = 0 is not included. -/
def UniformModulus.{w} : Prop :=
  ∃ a γ C : ℝ, 0 < a ∧ 0 < γ ∧ 0 < C ∧ ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S),
    ∀ u : ℝ, |u| ≤ a → DifferentiableAt ℝ X.speed u ∧
      ∀ v : ℝ, |v| ≤ a → |deriv X.speed u - deriv X.speed v| ≤ C * |u-v|^γ

end TetrominoDeposition.Mix
