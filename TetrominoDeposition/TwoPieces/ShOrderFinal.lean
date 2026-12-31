/- Le Chen. T:sh-order, conditional application of the square and bar estimates. -/
module

public import TetrominoDeposition.TwoPieces.ShOrderFinalTarget
public import TetrominoDeposition.TwoPieces.ShOrderClosure
public import TetrominoDeposition.Sh.AnchorInteriorFromScales
public import TetrominoDeposition.Sh.CentringProof
public import TetrominoDeposition.Sh.SquareMatch.Assembly
public import TetrominoDeposition.Sh.SquareMatch.ClockSpace
public import TetrominoDeposition.Sh.SquareMatch.OneRadius
public import TetrominoDeposition.Sh.SquareOrderClosure
public import TetrominoDeposition.Sh.TwoCopy.Proof
public import TetrominoDeposition.Sh.UprightChangesProof
public import TetrominoDeposition.Sh.UprightContactsFromScales
public import TetrominoDeposition.Sh.UprightCreationProof
public import TetrominoDeposition.Sh.UprightCrossingsProof
public import TetrominoDeposition.Sh.UprightCutCount.Closure
public import TetrominoDeposition.Sh.UprightEarly.Closure
public import TetrominoDeposition.Sh.UprightExchangeProof
public import TetrominoDeposition.Sh.UprightFirstProof
public import TetrominoDeposition.Sh.UprightLowerProof
public import TetrominoDeposition.Sh.UprightOrderClosure
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Assembly
public import TetrominoDeposition.Sh.UprightSpatial.Positions.Assembly
public import TetrominoDeposition.Sh.UprightSpatial.PriceSum.Assembly
public import TetrominoDeposition.Sh.UprightTestsProof

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.TwoPieces

open Sh

universe u

/-- Fill the 23 inputs of the two-column assembly from the eight premises. -/
theorem shOrderFromApplications : ShOrderFromApplications.{u} := by
  intro extreme secants s1 s2 s3 reconstruct matched determinant
  obtain ⟨moments, inv⟩ := s1 (chordVarianceTest chordStrict extreme) secants
  obtain ⟨costs, addition, crossings, rates⟩ := s2 moments inv
  have mass := s3 moments inv costs addition
  have contacts : Upright.BarTestsFromScales.{u} → UprightContactsFromScales.{u} :=
    fun _ => uprightContactsFromScales
  obtain ⟨tilts, spatial, barInv⟩ :=
    bar1Inputs chordStrict extreme Upright.barTestsFromScales contacts uprightLowerFromContacts
      uprightPositions_of uprightMomentsFromPositions_of uprightPriceSum
  -- The join and I15 use identical input proofs for the scale and cut data.
  have flat := spatial.2.1
  have det := determinant SquareMatch.clockSpace uprightCrossings uprightChanges
    reconstruct matched uprightFirst uprightCreation uprightExchange
    flat barInv uprightEarly uprightCutCount
  have mixed := uprightMixedBook tilts flat barInv uprightEarly uprightCutCount det
  exact shOrder_of moments inv mass costs addition (anchorInteriorFromScales moments inv)
    crossings rates TwoCopy.fromCosts SquareMatch.clockSpace SquareMatch.oneRadius
    SquareMatch.assembly squareJoin chordStrict extreme Upright.barTestsFromScales contacts
    uprightLowerFromContacts uprightPositions_of uprightMomentsFromPositions_of
    uprightPriceSum mixed uprightOrder

end TetrominoDeposition.TwoPieces
