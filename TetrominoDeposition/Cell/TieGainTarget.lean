/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.ChangeDetectionTarget
public import TetrominoDeposition.Cell.PriceMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

/-- A single event for all separations, tilts and prices at physical
time T. Same input means a common maximizing initial site, allowing
all ties. The first two estimates use flat data. In the last one
the price can be adjusted at a strict gap for nonnegative tilt. -/
def TieGain.{v} : Prop :=
  ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
      MarkedClocks α P N B → ∀ T : Time, 2 ≤ T →
        let rate := c * (α:ℝ) / Real.log (2+(T:ℝ))^2
        let U := hinge P N B T
        let A := fun y => flatMoment P N B T y 2 / 2
        ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ C * (T:ℝ)^(-M) ∧
          ∀ y : ℤ, 1 ≤ y →
            let hit := fun u ω => sameInput (N ω) (B ω) T y u
            let X := fun u => diffScore N B T y u
            (∀ a : ℤ, rate * P.real {ω | X 0 ω = a ∧ hit 0 ω ∧ ω ∈ G} ≤
              U (y+1) 0 a - U y 0 a) ∧
            rate * P.real {ω | hit 0 ω ∧ ω ∈ G} ≤ A (y+1) - A y ∧
            ∀ u b δ : ℝ, 0 ≤ u → 0 < δ →
              δ * rate * P.real {ω | hit u ω ∧ ω ∈ G ∧
                0 < b - X u ω ∧ b - X u ω ≤ 1-δ} ≤ U (y+1) u b - U y u b

end TetrominoDeposition.Cell
