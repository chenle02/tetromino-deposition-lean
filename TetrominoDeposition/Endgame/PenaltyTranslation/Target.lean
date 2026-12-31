/-
Le Chen. The terminal penalty at a deterministic site follows from the interval penalty by
translation in time. Book, Chapter 15 (E:fixed-penalty) at the horizon 2t, translated by 2t −
s.
-/
module

public import TetrominoDeposition.Cell.IntervalPenalty
public import TetrominoDeposition.Endgame.LocalInputs

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Endgame

open Graphical

/-- Same clocks, bits, velocity and scale; the constants of the interval
penalty witness the terminal penalty. Every s ≤ 2t is covered, including
s below t₀. -/
def PenaltyTranslation.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : LocalData Ω) (B : ℝ → ℝ) (t₀ C c : ℝ),
    MarkedClocks α P D.N D.A → (∀ n : ℕ, D.B n = B n) → 0 < C → 0 < c →
    Cell.IntervalPenalty P D.N D.A D.v B t₀ C c → TerminalPenalty P D

end TetrominoDeposition.Endgame
