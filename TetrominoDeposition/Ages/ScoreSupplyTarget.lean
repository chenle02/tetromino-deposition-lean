/-
Le Chen. Uniform score estimates on the sticky clock at fixed positive fraction. Book, Chapter
14. Supplies ScoreInput.lean.
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

universe v

/-- The constants depend on the fraction and band and serve every diagram. -/
def ScoreBoundsSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ a ∈ Ioc (0 : ℝ) (1/4),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      AtFraction.{v} α fun X => X.ScoreBounds a c C

end TetrominoDeposition.Ages
