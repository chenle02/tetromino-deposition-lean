/-
Le Chen. The full-duration penalty from time zero follows from the interval penalty. Book,
Chapter 15 at the cut zero; Chapter 17.
-/
module

public import TetrominoDeposition.Cell.IntervalPenalty
public import TetrominoDeposition.Ring.ConditionalBox.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical

/-- Same clocks, velocity, scale and constants on both sides. -/
def PenaltyBridge.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Cell.Bits) (v : ℝ) (B : ℝ → ℝ) (t₀ A c : ℝ),
    Cell.IntervalPenalty P N M v B t₀ A c → Box.fullPenalty P N M v B t₀ A c

end TetrominoDeposition.Ring
