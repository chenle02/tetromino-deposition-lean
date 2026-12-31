/-
Le Chen. P:sh-paths, II. The physical inverse scale with strict powers. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorFlatMixedTarget
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

/-- The scale input used by M1 and the join of P:sh-mixed. For each
common square speed, a single scale works at all positive real times.
Its two-sided power estimates start at its own threshold. -/
def AnchorPhysicalScale.{u} : Prop :=
  ∀ g : ℝ → ℝ, FlatComparison.Speed.{u} g →
    ∃ S : Shells.Variables.Scales, S.Physical g

end TetrominoDeposition.Sh
