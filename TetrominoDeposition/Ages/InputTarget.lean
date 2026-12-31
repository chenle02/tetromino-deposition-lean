/-
Le Chen. Supply of the kernel and noise inputs of the conditional ages. Book, Chapter 14.
Statements only.
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

universe v

/-- Every realization of a fraction satisfies the kernel input, given the existing line
statements. -/
def KernelSupply : Prop :=
  ∀ α : unitInterval, LineInput.{v} → AtFraction.{v} α fun X => X.KernelInput

/-- At each fraction one positive constant serves every realization of the noise input, given the
existing line statements. -/
def NoiseSupply : Prop :=
  ∀ α : unitInterval, LineInput.{v} →
    ∃ J : ℝ, 0 < J ∧ AtFraction.{v} α fun X => X.NoiseInput J

end TetrominoDeposition.Ages
