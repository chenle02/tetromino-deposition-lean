/- Le Chen. The price identity, the price formula at every price and the increment of the excess
function of the upright bar, with no premise, and the meeting identity from one hypothesis,
`BarParentSelection`, proved in Bar/ParentProof.lean (unit 4). Every other premise of units 6, 10,
13 and 14 is given by its proof. Edge-first contact, as in T:sh-order. Book, Chapter 20
(P:sh-bar-price). -/
module

public import TetrominoDeposition.Bar.IdentityFromParts
public import TetrominoDeposition.Bar.PriceAt
public import TetrominoDeposition.Bar.RewardMeas
public import TetrominoDeposition.Bar.BaseProofMass
public import TetrominoDeposition.Bar.BaseProofSteady
public import TetrominoDeposition.Bar.InsertProof
public import TetrominoDeposition.Bar.InsertProofRoutes
public import TetrominoDeposition.Bar.PriceIntProof
public import TetrominoDeposition.Bar.PriceIntProofCut
public import TetrominoDeposition.Bar.WinnerProofMeeting

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Bar

universe u

theorem jumpSum : JumpSum := jumpSum_of_exchange passageExchange

theorem tieSum : TieSum := tieSum_of passageExchange

/-- The mean change of the base total is the integral of the density over the cuts. -/
theorem barCutIdentity : BarCutIdentity.{u} :=
  barCutIdentity_of (barDensMeas scoresMeas) insertAvoid passageExchange baseSteady

/-- The first identity of P:sh-bar-price. -/
theorem barPriceIdentity : BarPriceIdentity.{u} :=
  barPriceIdentity_of (familyPrice scoresMeas) (barDensMeas scoresMeas) priceIsDens barScoreRead
    baseMass barCutIdentity

/-- The formula of P:sh-bar-price at one fixed price, for every price. -/
theorem barPriceAt : BarPriceAt.{u} :=
  barPriceAt_of barCutIdentity (barDensMeas scoresMeas) passageExchange baseChangeValue
    barScoreRead barScoreShift barClockLaw barSquareInt

/-- The increment of the excess function that L:sh-i8 reads. -/
theorem barExcessGain : BarExcessGain.{u} := barExcessGain_of barPriceAt

/-- The second identity of P:sh-bar-price, from the statement of unit 4, proved in
Bar/ParentProof.lean. -/
theorem barMeetingIdentity_of_selection (h : BarParentSelection) : BarMeetingIdentity.{u} :=
  barMeetingIdentity_of
    (barRegular (cutScoresMeas scoresMeas) (familyPrice scoresMeas) familyMeas)
    (firstMeeting h) ringInsertion meetTest

end TetrominoDeposition.Bar
