/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.WeightedTarget
public import Mathlib.Analysis.Convex.Function

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convention after identifying the two speeds. Use the incoming score,
with the physical output fixed at site zero. -/
def velocity (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) : ℝ → ℝ :=
  lineSpeed P N B .output

/-- Mean score per unit time from the fixed site z. Only positive durations
enter the supremum. -/
def meanRatio (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) : ℝ :=
  (∫ ω, scoreFromZero N B side u z t ω ∂P) / (t : ℝ)

open scoped Topology in
/-- The two directions have a common speed. It is the least upper bound
over real durations and the limit of the normalized means. Positive
interacting mass, line only. No symmetry assumption. -/
def CommonVelocity.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < μ {g | interacting g} →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Marks), Inputs μ P N B →
      let v := velocity P N B
      lineSpeed P N B .input = v ∧
      (∀ (side : EndFixed) (u : ℝ) (z : ℤ),
        let m := meanRatio P N B side u z
        IsLUB (m '' Set.Ioi 0) (v u) ∧ Tendsto m atTop (𝓝 (v u))) ∧
      ConvexOn ℝ Set.univ v ∧
      (∀ u w : ℝ, |v u - v w| ≤ 96 * Real.exp 1 * |u-w|) ∧
      ∀ u : ℝ, 1 ≤ v u ∧ v u ≤ 96 * Real.exp 1 * (1+|u|)

end TetrominoDeposition.Cell
