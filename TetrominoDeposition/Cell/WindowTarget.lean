/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The rule is edge-first or the shape occupies a column strictly to
the right of the anchor. This is the event whose mass is p. -/
def interacting (g : Mark) : Prop :=
  g.2 = true ∨ ∃ j ∈ footprint g, 0 < j

/-- A missed connection includes absence of a route and also a negative
best weight. Times are deterministic and the desired weight is untilted. -/
def ConnectionBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (B : Ω → Marks) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (a : Time) (m : ℕ) (x y : ℤ),
    P.real {ω | passage (N ω) (B ω) a (a+m) x y < 0} ≤
      Real.exp (|((x-y : ℤ) : ℝ)| - d*m)

/-- Exceedance somewhere among 0,...,⌊δT⌋−1. An empty window
has no exceedance. Both scores are measured over the same time (0,T]. -/
def highWindow {Ω : Type*} (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u v δ : ℝ) (T : ℕ) : Set Ω :=
  {ω | ∃ j : ℕ, j < ⌊δ*T⌋₊ ∧ v*T < scoreFromZero N B side u j T ω}

open scoped Topology in
/-- L:speed-window. With output fixed use the incoming score I.
With input fixed use the outgoing score O. -/
def SpeedWindow.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < μ {g | interacting g} →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ConnectionBound P N B ∧
      ∀ (side : EndFixed) (u ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        Tendsto (fun T : ℕ =>
          P.real (highWindow N B side u (lineSpeed P N B side u + ε) δ T))
          atTop (𝓝 0)

end TetrominoDeposition.Cell
