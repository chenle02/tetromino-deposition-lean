/- Le Chen. J1–J3. J3 supplier for the determinant clause of P:sh-exchange. -/
module

public import TetrominoDeposition.Sh.AnchorExchangeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

/-- The two uses of B4 at Chapter 20 need the full mass estimates. X1b supplies the joint
integrals. This implication has precisely the determinant output. -/
def FromSupplier.{u} : Prop :=
  AnchorCutMass.{u} → AnchorVacancyLaws.{u} → Supplies.{u} → Determinants.{u}

end TetrominoDeposition.Sh.Swap
