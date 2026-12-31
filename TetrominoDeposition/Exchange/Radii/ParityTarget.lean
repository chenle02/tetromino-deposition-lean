/-
Le Chen. Internal statement: events of the four strips at radii of one parity are
independent. The strips at two such radii meet at most in single times. Book, Chapter 16
(P:tt-exchange).
-/
module

public import TetrominoDeposition.Exchange.RadiiTarget
public import Mathlib.Probability.Independence.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Graphical (Counts)

/-- The radii 2^(l i) decrease strictly in i, and E i reads the pair of clocks only at the
times 2^(l i)/2 ≤ |t| ≤ 2·2^(l i). Then the events of each parity are independent. -/
def ParitySupply : Prop :=
  ∀ (α : unitInterval) (μ : Measure Clock) [IsProbabilityMeasure μ] (N : Clock → Counts)
    (B : Clock → Cell.Bits), Reads α μ N B →
    ∀ (m : ℕ) (l : Fin m → ℕ) (E : Fin m → Set (Clock × Clock)), StrictAnti l →
      (∀ i, MeasurableSet (E i)) →
      (∀ i X Y, Match.SameStrips (Variables.radius (l i)) X Y → (X ∈ E i ↔ Y ∈ E i)) →
      ∀ c : Fin 2, iIndepSet (fun i : Fin m => if i.val % 2 = c.val then E i else ∅) (μ.prod μ)

end TetrominoDeposition.Exchange.Radii
