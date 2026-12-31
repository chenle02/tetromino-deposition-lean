/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.TieGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean absolute deviation of the score at the origin from its own mean. -/
def scoreMAD (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u : ℝ) :=
  let X := scoreFromZero N (marks ∘ B) .output u 0 T
  ∫ ω, |X ω - ∫ z, X z ∂P| ∂P

/-- Mean absolute difference of the two scores, each measured relative
to the initial line at its output. -/
def siteSpread (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u : ℝ) (n : ℕ) :=
  ∫ ω, |diffScore N B T n u ω| ∂P

end Competition

open Competition

/-- L:power-log at a fixed positive sticky fraction, in physical units.
Write the first inequality to the fourth power. The constants and
starting time are uniform in the tilt and the choice of clocks. -/
def SpatialLog.{v} : Prop :=
  ∀ α : unitInterval, 0 < α → ∃ c d t₀ : ℝ, 0 < c ∧ 0 < d ∧ 2 ≤ t₀ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ u : ℝ,
        let L := scoreMAD P N B T u
        let J := siteSpread P N B T u
        let ℓ := Real.log (2+(T:ℝ))
        c * (T:ℝ) ≤ L^4 * ℓ^2 ∧
        ∀ n : ℕ, 2 ≤ n → (n:ℝ)*(1+L)^2 ≤ d * (T:ℝ) →
          c * ((n:ℝ)-1) ≤ J n * (1+J n) * ℓ^2

end TetrominoDeposition.Cell
