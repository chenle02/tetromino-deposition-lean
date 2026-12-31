/-
Le Chen. The weak speed inequalities for a single cell and a doubled ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- Speeds per unit of physical time from the flat start. The factor
at each width is that ring's total launch rate, as in FixedSpeeds.
The line speed is taken at zero tilt for the same one-cell law. -/
def WeakSign.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Cell.Bits), MarkedClocks α P N B →
    ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      let μ := Cell.cellLaw α
      let small := (L : ℝ) * launchSpeed L μ
      let large := ((2*L : ℕ) : ℝ) * launchSpeed (2*L) μ
      let line := Cell.velocity P N (Cell.marks ∘ B) 0
      small ≤ large ∧ large ≤ line

end TetrominoDeposition.Ring
