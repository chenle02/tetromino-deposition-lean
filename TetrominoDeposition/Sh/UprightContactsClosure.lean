/- Le Chen. T:sh-order, I1–I9. Conditional application of the interfaces to the three inputs
used by the upright bar at I16. -/
module

public import TetrominoDeposition.Bar.BarIdentities
public import TetrominoDeposition.LineVariance.Closure
public import TetrominoDeposition.Sh.ChordVariance.Closure
public import TetrominoDeposition.Sh.UprightGrowth.Closure
public import TetrominoDeposition.Sh.UprightEquilibrium.Closure
public import TetrominoDeposition.Sh.UprightMeanPowerProof
public import TetrominoDeposition.Sh.UprightSmallTiltsProof
public import TetrominoDeposition.Sh.UprightScales.Assembly
public import TetrominoDeposition.Sh.UprightSecants.Assembly
public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Sh.UprightPriceSumTarget
public import TetrominoDeposition.Sh.UprightInverse.Closure
public import TetrominoDeposition.Sh.UprightFamilyProof
public import TetrominoDeposition.Sh.UprightIntegralsProof

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The one test supplier is shared by I5, I8a and I8b. I8c uses the
price integral from I12a independently of the later mass estimate. -/
theorem bar1Inputs (strict : ChordStrict.{u}) (extreme : ChordExtreme.{u})
    (tests : Upright.BarTestsFromScales.{u})
    (contacts : Upright.BarTestsFromScales.{u} → UprightContactsFromScales.{u})
    (lower : UprightLowerFromContacts.{u})
    (positions : Upright.BarTestsFromScales.{u} → UprightPositions.{u})
    (moments : Upright.BarTestsFromScales.{u} → UprightMomentsFromPositions.{u})
    (sum : UprightPriceSum.{u}) :
    Upright.Tilts.NearZero.{u} ∧ UprightSpatial.{u} ∧ UprightInverse.{u} := by
  have growth := uprightGrowth.{u}
  have stat := uprightEquilibrium growth
  have power := uprightMeanPowerFromChord growth (chordVarianceTest strict extreme)
    (LineVariance.heightVarianceOnLine.{u}).2.2.2
  have tilts := uprightNearZero growth stat power
  have env := uprightEnvelopeFromTilts growth stat power tilts
  have sec := uprightSecantsFromEnvelope growth stat power tilts env
  have contact := contacts tests growth stat power tilts env sec
  have low := lower growth stat power tilts env sec contact
  have pos := positions tests growth stat power tilts env sec contact
  obtain ⟨flat, profile⟩ :=
    moments tests growth stat power tilts env sec contact low Bar.barExcessGain pos
  have price := (uprightIntegrals.{u}).price Bar.barPriceAt (uprightFamilyLaws.{u}).priceUnits
  exact ⟨tilts, ⟨pos, flat, profile, sum flat price⟩,
    uprightInverse growth uprightEquilibrium power uprightNearZero uprightEnvelopeFromTilts
      uprightSecantsFromEnvelope (contacts tests) lower flat profile⟩

end TetrominoDeposition.Sh
