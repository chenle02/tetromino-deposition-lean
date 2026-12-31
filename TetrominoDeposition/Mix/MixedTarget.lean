/-
Le Chen. The conclusion of L:mix-mixed (unit G1 of plan (c)), statement only: the mixed moment
E:mix-37 of the stationary profile, with constants common to all fractions 0 < α ≤ 1. Book,
Chapter 19 and E:mix-37.
-/
module

public import TetrominoDeposition.Gaussian.CommonTarget
public import TetrominoDeposition.Mix.DisplacementTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)

/-- **E:mix-37** for every flat limit ν, in sticky units: |E Π_k max_I (Π_i + f_i)| ≤ K b^(1-δ)
for 1 ≤ k ≤ b, every nonempty set I of sites in [-b,0] and all real offers f. The exponent δ and
the constant K are chosen before the space and the fraction. -/
def UniformMixed.{v} : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < K ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)),
      X.FlatLimit ν → Gaussian.MixedBound ν δ K

end TetrominoDeposition.Mix
