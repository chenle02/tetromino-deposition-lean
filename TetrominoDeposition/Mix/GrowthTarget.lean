/-
Le Chen. Statement A, statement only: the flat variance grows at least
like a fixed power above 1/8, with constants that do not see the fraction. It is weaker than
E:power-first of L:power-log (Book, Chapter 14) and is not printed in the book.
-/
module

public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Mix

open Ages

/-- **Unit F4, statement A.** The power b, the constant c and the first age s₀ are chosen before
the fraction, the space and the clocks. X.score 0 s 0 0 is G_s(0,0) of E:power-score, at slope
and site zero, on the sticky clock. The power 1/8 is what the edge estimates allow: under
E:power-edge the variance is at most of order s^(1/8). -/
def UniformGrowth.{v} : Prop :=
  ∃ b c s₀ : ℝ, 1/8 < b ∧ 0 < c ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s →
      c * s ^ b ≤ variance (X.score 0 s 0 0) X.law

end TetrominoDeposition.Mix
