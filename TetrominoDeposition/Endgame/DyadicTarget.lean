/-
Le Chen. From the doubling estimate to the variance order. Book, Chapters 15 and 16.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Endgame

/-- Conditional deterministic conclusion of the proof of T:tt-order.
We use R only at integer times. B and V are functions of real time.
The comparison constants and thresholds in the four bounds may differ. -/
def DyadicOrder : Prop :=
  ∀ (R : ℕ → ℝ) (B V : ℝ → ℝ),
    (∀ᶠ t : ℝ in atTop, 0 < B t) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * B (n : ℝ) ^ 3 ≤ R n ∧ R n ≤ C * B (n : ℝ) ^ 3) →
    (∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |R (2 * n) - 2 * R n| ≤ C * (n : ℝ) ^ (-δ) * B (n : ℝ) ^ 3) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      ∀ t : ℝ, s ≤ t → t ≤ 2 * s → c * B s ≤ B t ∧ B t ≤ C * B s) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      c * B t ^ 2 ≤ V t ∧ V t ≤ C * B t ^ 2) →
    ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      c * t ^ (2 / 3 : ℝ) ≤ V t ∧ V t ≤ C * t ^ (2 / 3 : ℝ)

end TetrominoDeposition.Endgame
