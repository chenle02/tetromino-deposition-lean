/- Le Chen. T:sh-order. Apply the bar clause of U9 after I16.
The mixed estimate and I16 are separate premises. -/
module

public import TetrominoDeposition.Sh.UprightContactsClosure
public import TetrominoDeposition.Sh.UprightOrderTarget
public import TetrominoDeposition.TwoPieces.ShBridgeProof

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- E:sh-bar-order-I16 for the height column, from its inputs. -/
theorem uprightFlowOrder_of (strict : ChordStrict.{u}) (extreme : ChordExtreme.{u})
    (tests : Upright.BarTestsFromScales.{u})
    (contacts : Upright.BarTestsFromScales.{u} → UprightContactsFromScales.{u})
    (lower : UprightLowerFromContacts.{u})
    (positions : Upright.BarTestsFromScales.{u} → UprightPositions.{u})
    (moments : Upright.BarTestsFromScales.{u} → UprightMomentsFromPositions.{u})
    (sum : UprightPriceSum.{u})
    (mix : UprightMixed.{u}) (order : UprightOrder.{u}) :
    TwoPieces.FlowOrder.{u} TwoPieces.barMark := by
  obtain ⟨tilts, spatial, inv⟩ :=
    bar1Inputs strict extreme tests contacts lower positions moments sum
  exact order tilts spatial.2.1 spatial.2.2.1 inv mix

/-- The upright half of T:sh-order for every flat solution. -/
theorem uprightVarianceOrder_of (strict : ChordStrict.{u}) (extreme : ChordExtreme.{u})
    (tests : Upright.BarTestsFromScales.{u})
    (contacts : Upright.BarTestsFromScales.{u} → UprightContactsFromScales.{u})
    (lower : UprightLowerFromContacts.{u})
    (positions : Upright.BarTestsFromScales.{u} → UprightPositions.{u})
    (moments : Upright.BarTestsFromScales.{u} → UprightMomentsFromPositions.{u})
    (sum : UprightPriceSum.{u})
    (mix : UprightMixed.{u}) (order : UprightOrder.{u}) :
    TwoPieces.VarianceOrder.{u} TwoPieces.barRule TwoPieces.barMark :=
  (TwoPieces.shBridge.{u}).2
    (uprightFlowOrder_of strict extreme tests contacts lower positions moments sum mix order)

end TetrominoDeposition.Sh
