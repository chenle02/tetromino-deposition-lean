/-
Le Chen. The conclusion of L:mix-a76 that P:mix-u-x uses (unit D11 of plan (c)), statement
only: the determinant of the price and meeting weights of two experiments is small, with
constants common to all fractions 0 < α ≤ 1. Book, Chapter 19 (first estimate of E:mix-39).
-/
module

public import TetrominoDeposition.Mix.WeightsTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange (GoodSetP)

/-- **L:mix-a76**, for the full weights. There are one duration exponent ζ < 1/2 and one gap
exponent a at which |x₁ y₂ - y₁ x₂| ≤ C n^(-e) for every two allowed lists, at all integer ages from
n₀ on. In the book ζ = min(1/4, c₁/3) and a = min(a_*, μ) ζ / 16, where c₁ is the diameter
exponent of L:mix-a52 at 1/4, and a_*, μ are the exponents of E:mix-43. -/
def UniformDeterminant.{v} : Prop :=
  ∃ (ζ a e C : ℝ) (n₀ : ℕ), 0 < ζ ∧ ζ < 1/2 ∧ 0 < a ∧ 0 < e ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
      GoodSetP X.law X.N X.B (stickyHor X ζ) good →
      ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
      ∀ l h : Ordered.Offers, l.allowed n (A ^ 2) a → h.allowed n (A ^ 2) a →
        let x := priceTotal X (stickyHor X ζ) good n
        let y := meetTotal X (stickyHor X ζ) good n
        |x l * y h - y l * x h| ≤ C * (n:ℝ) ^ (-e)

end TetrominoDeposition.Mix
