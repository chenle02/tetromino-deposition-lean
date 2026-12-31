/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.CellTiltTarget
public import TetrominoDeposition.Cell.StreamsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Number of sites reached outwards from the output in the indicated
direction (true for right). Zero if all sites in that ray are reached,
a case excluded for good counts by the interval assertion below. -/
def outward (right : Bool) (n : Counts) (b : Bits) (s t : Time) (y : ℤ) : ℕ :=
  extent fun k => passage n (marks b) s t (if right then y+k else y-k) y ≠ ⊥

/-- At each fixed output the possible earlier sites form an interval.
The laws of the two lengths are marginal, without joint independence.
Time and tilt are in physical units. -/
def CellReach.{v} : Prop :=
  (∀ n : Counts, good n → ∀ (b : Bits) (s t : Time), s ≤ t → ∀ x y : ℤ,
    passage n (marks b) s t x y ≠ ⊥ ↔
      y - outward false n b s t y ≤ x ∧ x ≤ y + outward true n b s t y) ∧
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      (∀ (s t : Time), s ≤ t → ∀ (y : ℤ) (right : Bool),
        let R := fun ω => outward right (N ω) (B ω) s t y
        HasLaw R (poissonMeasure (fraction α * (t-s))) P ∧
        Integrable (fun ω => (R ω:ℝ)) P ∧
        (∫ ω, (R ω:ℝ) ∂P) = (α:ℝ)*((t:ℝ)-s)) ∧
      let v := velocity P N (marks ∘ B)
      (∀ u w : ℝ, |v u - v w| ≤ (α:ℝ) * |u-w|) ∧
      (∀ u : ℝ, 1 - (α:ℝ) + (α:ℝ)*|u| ≤ v u)

end TetrominoDeposition.Cell
