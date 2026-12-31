/-
Le Chen. T:sh-order, P:sh-chord U2, unit B4. Two outputs at a common age. Statement only.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.BoxesTarget
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two outputs of the same flat profile at normalized age u+b. -/
def separation (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks)
    (b : ℝ) (i j : ℤ) (u : ℝ) (ω : Ω) : ℝ :=
  |chordScore μ N B (u+b) 0 i ω - chordScore μ N B (u+b) 0 j ω|

/-- E:sh-chord-14 with an enlarged constant as at D. Average over an independent uniform real age
on [0,H]. The cutoff for H works at every pair of integer outputs, with no upper bound on
their distance. -/
def AgeSpread (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ b : ℝ, 0 ≤ b →
    ∀ᶠ H : ℝ in atTop, ∀ i j : ℤ,
      let D := separation μ N B b i j
      let A := fun u => ∫ ω, D u ω ∂P
      (∀ u ∈ Icc 0 H, Integrable (D u) P) ∧ IntegrableOn A (Icc 0 H) volume ∧
      (∫ u in Icc 0 H, A u) / H ≤ C * scale μ P N B v T r * (1 + |(i:ℝ)-j|/r)

/-- E:sh-chord-15 as an integrable square bound, uniform in the horizon.
The paired path argument controls variance. The mean deficit is also included
in this square because the centre is the limiting speed times r. -/
def SmallFlat (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ y : ℤ,
    let Y := fun ω => (chordScore μ N B r 0 y ω - r*v)^2
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ (ε * scale μ P N B v T r)^2

/-- **B4.** The right supporting slope and a smaller one suffice for
both the spatial bound and the vanishing scaled second moment. -/
def TwoOutputs.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      IsChordSlope g 1 → (∃ p < 1, IsChordSlope g p) →
        AgeSpread μ P N B (g 0) ∧ SmallFlat μ P N B (g 0)

end TetrominoDeposition.Sh.ChordEdge
