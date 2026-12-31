/-
Le Chen. The hypotheses of the dual cost at the common speed. Book, Chapter 16: κ is
even and convex.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Shells.Dual.Lemmas

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales)

universe u

/-- At the common speed v of one fraction, every physical scale S for v
satisfies `Standing`. The two hypotheses are the common speed and
`S.Physical v`; the evenness and the convexity of v are the conclusion. -/
def DualStanding : Prop :=
  ∀ (α : unitInterval) (v : ℝ → ℝ), Cell.CommonVelocityOn.{u} α v →
    ∀ S : Scales, S.Physical v → Standing S v

end TetrominoDeposition.Shells.Dual
