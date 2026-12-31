/-
Le Chen. The two consequences of L:mix-cut-mass and L:mix-cut-late that P:mix-u-x uses (unit
D3 of plan (c)), statements only: the mean price weight and the meeting weight of one
experiment, with constants common to all fractions 0 < α ≤ 1. The full lemmas of D3 bound all
moments. Book, Chapter 19 (E:mix-66, first line, p = 1, E:mix-67, second estimate).
-/
module

public import TetrominoDeposition.Mix.WeightsTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange (GoodSetP)

/-- **E:mix-66**, first line, in mean. The gap exponent a depends only on the duration exponent ζ.
The price weight is then at most C n^ε for every ε > 0, where C and the first age depend on ε. -/
def UniformCutMass.{v} : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 → ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
      GoodSetP X.law X.N X.B (stickyHor X ζ) good →
      ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A → ∀ l : Ordered.Offers, l.allowed n (A ^ 2) a →
        priceTotal X (stickyHor X ζ) good n l ≤ C * (n:ℝ) ^ ε

/-- **E:mix-67**, second estimate. The meeting weight is at most one and at least 1 - C n^(-b). In
the book C = 1 and b = 4δ. -/
def UniformCutMeeting.{v} : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 → ∃ (a b C : ℝ) (n₀ : ℕ), 0 < a ∧ 0 < b ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
      GoodSetP X.law X.N X.B (stickyHor X ζ) good →
      ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A → ∀ l : Ordered.Offers, l.allowed n (A ^ 2) a →
        meetTotal X (stickyHor X ζ) good n l ≤ 1 ∧
          1 - meetTotal X (stickyHor X ζ) good n l ≤ C * (n:ℝ) ^ (-b)

end TetrominoDeposition.Mix
