/-
Le Chen. The smaller fluctuation power on the sticky clock. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Cell.ChordSavingTarget
public import TetrominoDeposition.Cell.EdgeChordTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

universe v

/-- E:power-saving at one fixed positive fraction, in sticky units. The
band, the exponent and the constant precede the choice of diagram. -/
def PowerSaving (α : unitInterval) : Prop :=
  ∃ U γ C : ℝ, 0 < U ∧ 0 < γ ∧ γ < 1/2 ∧ 0 < C ∧
    Ages.AtFraction.{v} α fun X => ∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
      let F := fun ω => X.score 0 s u y ω - s * X.speed u
      MemLp F 4 X.law ∧ (eLpNorm F 4 X.law).toReal ≤ C * s ^ (1/2 - γ : ℝ)

/-- The strict chord at the edge and the fourth norm it gives, in
physical time, supply the bound on the sticky clock. -/
def PowerSavingSupply : Prop :=
  ChordSaving.{v} → EdgeChord.{v} →
    ∀ α : unitInterval, 0 < (α : ℝ) → PowerSaving.{v} α

end TetrominoDeposition.Cell
