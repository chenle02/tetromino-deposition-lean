/-
Le Chen. Statement only: the inverse scale A_s of L:mix-units, with a
first age and a growth common to all fractions 0 < α ≤ 1. Used by B8 and B9. Book, Chapter 19
(E:mix-2).
-/
module

public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Mix.GapTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- E:mix-2, lower bound. From one age on, common to all fractions, the relation of `IsScale` has
exactly one solution A, and c s^q ≤ A ≤ √s. The first bound makes A as large as wanted from an age
that does not depend on the fraction. -/
def UniformScale.{v} : Prop :=
  ∃ c q s₀ : ℝ, 0 < c ∧ 0 < q ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s →
      (∃! A : ℝ, IsScale X s A) ∧
      ∀ A : ℝ, IsScale X s A → c * s ^ q ≤ A ∧ A ≤ Real.sqrt s

/-- The scale from the lower bound for the speed gain (F7). -/
def ScaleSupply.{v} : Prop := UniformGap.{v} → UniformScale.{v}

end TetrominoDeposition.Mix
