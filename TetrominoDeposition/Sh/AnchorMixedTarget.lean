/-
Le Chen. T:sh-order. P:sh-mixed for the square anchors. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorStrictTarget
public import TetrominoDeposition.Cell.GaussianTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- A stationary increment against a maximum with arbitrary real offers.
Use the given pinned zero-slope law from E3 throughout. The exponent and
constant precede every length, displacement, offered set and offer. -/
def AnchorMixed : Prop :=
  ∀ σ : Gaussian.Law, AnchorAttains.{u} 0 σ → CommonPast.{u} 0 σ →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed σ δ

end TetrominoDeposition.Sh
