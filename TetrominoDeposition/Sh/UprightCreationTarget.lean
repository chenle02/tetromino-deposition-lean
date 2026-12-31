/-
Le Chen. T:sh-order, I14e. J2 of L:sh-i14, creation of a success, for the bar. Book,
Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightMatchedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Matching

open Upright.Cuts (eta)

/-- J2 for one clock space and geometry, on the whole range of ρ, ζ and a.
The shells are those of IV.2, the first successes those of J1, and the
matching those of W1–W3 with R1 and R4. -/
def Creations : Prop :=
  ∀ (M : Swap.Space) (B : Swap.Setting) (g : ℝ → ℝ), M.Law → B.S.Physical g →
    B.Geometry → 0 < B.b₀ → B.ρ ∈ Ioo 0 (1/2) → B.ζ ∈ Ioc 0 B.ρ →
    B.a ∈ Ioc 0 (eta B.S * min (B.ρ/16) (B.ζ/8)) →
    B.ShellInput M → FirstSuccess B M → MatchingInput B M → Creation B M

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

/-- I14e. J2 from the bar's finite searches, the units of the price and
the comparison B5 of two windows. -/
def UprightCreation.{u} : Prop :=
  UprightPaths.{u} → Upright.PriceUnits → Upright.Windows.Comparison →
    Upright.Matching.Creations

end TetrominoDeposition.Sh
