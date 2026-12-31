/-
Le Chen. Statement only: the moments of the spatial increments at the
sticky ages below the fraction, where L:mix-a5 (E:mix-6) is not stated. E:mix-9 needs every
age r ≥ 0. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Ages.StickyClock

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Ages

/-- The bound of E:mix-6 for the moments at the ages 0 ≤ T ≤ α, that is, at physical age at most
one. The constant depends on q alone. There is no further hypothesis. -/
def UniformEarlyMoments.{v} : Prop :=
  ∃ L : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), 0 ≤ T → T ≤ X.α →
    ∀ (q : ℕ) (i : ℤ) (m : ℕ), 1 ≤ q → 1 ≤ m →
      Integrable (fun ω => |X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω| ^ q) X.law ∧
      ∫ ω, |X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω| ^ q ∂X.law ≤
        L q * (m:ℝ) ^ ((q:ℝ) / 2)

end TetrominoDeposition.Mix
