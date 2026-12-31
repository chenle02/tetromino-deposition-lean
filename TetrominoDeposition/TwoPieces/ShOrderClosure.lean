/- Le Chen. T:sh-order. U9 for the two flat solutions. -/
module

public import TetrominoDeposition.Sh.SquareMixedClosure
public import TetrominoDeposition.Sh.SquareOrderTarget
public import TetrominoDeposition.Sh.UprightVarianceClosure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.TwoPieces

open Sh

universe u

/-- U9 keeps the models' constants separate and works at one universe. -/
theorem shOrder_of_columns (square : SquareOrder.{u}) (bar : FlowOrder.{u} barMark) :
    ShOrder.{u} :=
  ⟨(shBridge.{u}).1 square, (shBridge.{u}).2 bar⟩

/-- Conditional assembly of T:sh-order. The square join takes its mixed
estimate from SQ2. The bar uses BAR1 and still requires I15 and I16. -/
theorem shOrder_of (v1 : AnchorSpatialMoments.{u}) (v2 : AnchorInverseScale.{u})
    (mass : AnchorCutMass.{u}) (costs : AnchorSlabCosts.{u})
    (addition : Cuts.Parts.Supply.LocalAddition.{u}) (interior : AnchorInterior.{u})
    (crossings : AnchorCrossings.{u}) (rates : SquareMatch.DiameterRates.{u})
    (copies : TwoCopy.FromCosts.{u}) (clock : SquareMatch.ClockSpace)
    (radius : SquareMatch.OneRadius.{u}) (assemble : SquareMatch.Assembly.{u})
    (join : SquareJoin.{u})
    (strict : ChordStrict.{u}) (extreme : ChordExtreme.{u})
    (tests : Upright.BarTestsFromScales.{u})
    (contacts : Upright.BarTestsFromScales.{u} → UprightContactsFromScales.{u})
    (lower : UprightLowerFromContacts.{u})
    (positions : Upright.BarTestsFromScales.{u} → UprightPositions.{u})
    (moments : Upright.BarTestsFromScales.{u} → UprightMomentsFromPositions.{u})
    (sum : UprightPriceSum.{u})
    (mix : UprightMixed.{u}) (order : UprightOrder.{u}) :
    ShOrder.{u} := by
  have mixed := squareMixed_of v1 v2 mass costs addition interior crossings rates copies
    clock radius assemble
  have v3 := anchorDurations_of anchorSpeeds v1 v2
  exact shOrder_of_columns (join v1 v2 v3 mixed)
    (uprightFlowOrder_of strict extreme tests contacts lower positions moments sum mix order)

end TetrominoDeposition.TwoPieces
