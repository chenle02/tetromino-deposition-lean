/-
Le Chen. A05 AgeInput supply from a common SpeedInput band and TestInput. Book, Chapter 14.
AgeTarget.lean untouched.
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

universe v

/-- From TestInput at (alpha, a) and a common SpeedInput with Holder exponent gamma on [-4a, 4a],
the AgeInput holds at alpha, a, gamma with the constants C and J chosen before the diagram
space. -/
def AgeInputSupply : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (a : ℝ), a ∈ Ioc (0 : ℝ) (1/4) →
    ∀ (γ : ℝ), 0 < γ → ∀ C₀ : ℝ, 0 < C₀ →
      TestInput.{v} α a →
      AtFraction.{v} α (fun X => X.SpeedInput a γ C₀) →
      AgeInput.{v} α a γ

end TetrominoDeposition.Ages
