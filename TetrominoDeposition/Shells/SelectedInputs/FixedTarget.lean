/-
Le Chen. `Selected.Fixed` for the physical flat score, from the early bounds at one
scale. Book, Chapter 15: the lower half of E:fixed-comparison and E:fixed-score-tails.
-/
module

public import TetrominoDeposition.Shells.Selected.Fixed
public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.FixedVarianceTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells.SelectedInputs

open Graphical (Counts)
open Variables (Scales)

/-- Hypothesis 11 of `Physical.PhysicalShells`, in its form: the centred first
absolute moment of the flat score at site zero is at least c B(t), and its
deviation from vt has a bounded exponential moment at scale B(t), for the
scale B = S.B. The inputs are the common velocity, the physical scale and
two conclusions of `Cell.CommonBounds` at that scale. -/
def PhysicalFixed.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ (v : ℝ → ℝ) (S : Scales),
    Cell.CommonVelocityOn.{u} α v → S.Physical v →
    Cell.FixedTailBounds.{u} α v S.B → Cell.TwoProfileBounds.{u} α S.B →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let w := Cell.velocity P N (Cell.marks ∘ B)
      let X := Selected.flat N B
      Selected.Fixed P S (w 0) X

end TetrominoDeposition.Shells.SelectedInputs
