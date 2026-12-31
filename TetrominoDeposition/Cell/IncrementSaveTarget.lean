/-
Le Chen. From a sticky-clock fourth moment to a physical variance saving. Book, Chapters 14
and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLowerTarget
public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

universe u

/-- E:power-saving at slope zero and one fixed positive fraction.
The exponent and constant precede the choice of diagram. -/
def ZeroSlopeSaving (α : unitInterval) : Prop :=
  ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
    Ages.AtFraction.{u} α fun X => ∀ s : ℝ, 1 ≤ s →
      let F := fun ω => X.score 0 s 0 0 ω - s * X.speed 0
      MemLp F 4 X.law ∧ (eLpNorm F 4 X.law).toReal ≤ C * s ^ (1/2 - γ : ℝ)

/-- E:fixed-save at all sufficiently large physical ages. -/
def IncrementSaveSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ZeroSlopeSaving.{u} α → IncrementSave.{u} α

end TetrominoDeposition.Cell
