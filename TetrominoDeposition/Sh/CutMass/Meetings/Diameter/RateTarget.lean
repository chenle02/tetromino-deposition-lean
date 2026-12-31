/-
Le Chen. IV.3(1). A common free exponent for R1 and J1–J3. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.AnchorExchangeTarget
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FreeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Ramp

open Shells.Variables (Scales)

universe u

/-- One positive exponent for the closed score intervals and the
simultaneous diameter of the free contenders at every layer. -/
def FreeRates : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∃ c₁ : ℝ, 0 < c₁ ∧ Swap.DiameterRate.{u} S c₁

/-- The finite score threshold and the all-layer estimate both belong
to the conclusion. Ordinary interval control is supplied by III.3 and A1. -/
def RatesFromInputs : Prop :=
  AnchorInverseScale.{u} → ConfinedGain.{u} → AnchorSlabCosts.{u} →
    Cuts.Parts.Supply.FreeMotion.{u} → FreeRates.{u}

end TetrominoDeposition.Sh.Ramp
