/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.ConcentrationTarget
public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The physical bias envelope, including small times. -/
def biasScale (t : Time) := Real.sqrt ((1+(t:ℝ)) * Real.log (2+(t:ℝ)))

/-- Uniformity over the tilt interval is for a fixed positive sticky
fraction. The mean is taken over the incoming score with the output
at z. The two comparisons concern doubling and the limiting speed. -/
def ScoreDeficit.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ U : ℝ, 0 ≤ U →
    ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ u : ℝ, |u| ≤ U → ∀ (z : ℤ) (t : Time),
      let m := fun s => ∫ ω, scoreFromZero N (marks ∘ B) .output u z s ω ∂P
      let v := velocity P N (marks ∘ B) u
      (0 ≤ m (t+t) - 2*m t ∧ m (t+t) - 2*m t ≤ C * biasScale t) ∧
      (0 ≤ (t:ℝ)*v - m t ∧ (t:ℝ)*v - m t ≤ C * biasScale t)

end TetrominoDeposition.Cell
