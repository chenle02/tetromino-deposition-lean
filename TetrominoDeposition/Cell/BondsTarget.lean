/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.CellTiltTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Signed physical height difference across the edge from z to z+1.
The affine term restores the tilt removed from each incoming score. -/
def bond (X : ScoreField) (w : Window) (u : ℝ) (z : ℤ) : ℝ :=
  (X (z+1) w .output u).1 - (X z w .output u).1 + u

def bondCost (α : unitInterval) : ℝ := 384 * Real.exp 1 ^ 2 / (α : ℝ)

/-- Two flat starts, at 0 and s. Both read the original launches through
s+t. The estimate for a tilted start uses physical slope and time. -/
def CellBonds.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      let X := fun ω => scores (N ω) (marks (B ω))
      let σ := fun t => ∫ ω, |bond (X ω) (initialWindow t) 0 0| ∂P
      (∀ (s t : Time) (z : ℤ),
        (∫ ω, |bond (X ω) (initialWindow (s+t)) 0 z -
          bond (X ω) (moveWindow s (initialWindow t)) 0 z| ∂P) ≤ σ s ∧
        |σ (s+t) - σ t| ≤ σ s) ∧
      ∀ (t : Time) (z : ℤ) (u : ℝ),
        let D := fun v ω => bond (X ω) (initialWindow t) v z
        Integrable (D u) P ∧ (∫ ω, D u ω ∂P) = u ∧
        (∫ ω, |D u ω - D 0 ω| ∂P) = |u| ∧
        (∫ ω, |D u ω| ∂P) ≤ bondCost α + |u|

end TetrominoDeposition.Cell
