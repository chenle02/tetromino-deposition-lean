/-
Le Chen. Statement only: the ratio bound E:mix-43 of L:mix-n-41 and
L:mix-dual, with constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScaleTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- **E:mix-43**, the bound that the later units use: between two ages the scale grows at least
like the power a, at most like the power b < 1/2 up to the factor R, and at most like the root. The
scale exists and is unique by `UniformScale`. -/
def UniformPowerRatio.{v} : Prop :=
  ∃ a b R t₀ : ℝ, 0 < a ∧ a < b ∧ b < 1/2 ∧ 1 ≤ R ∧ 1 ≤ t₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r t A B : ℝ), t₀ ≤ r → r ≤ t →
      IsScale X r A → IsScale X t B →
      (t / r) ^ a / R ≤ B / A ∧ B / A ≤ R * (t / r) ^ b ∧ B / A ≤ Real.sqrt (t / r)

end TetrominoDeposition.Mix
