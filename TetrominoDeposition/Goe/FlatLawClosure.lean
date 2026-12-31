/- Le Chen. T:goe-flat and C:goe-variance in universe zero.
One probability law witnesses both limits.

Both implications in StepComparisonTarget conclude in universe zero. In particular,
flatLawFromShort returns FlatLawTarget.{0}, and VarianceLaw itself quantifies over S: Type.
FlatLaw.{0} allows every marked clock space in Type, including the canonical space of count and
mark records. UniverseClosure transfers both conclusions to every universe. This file claims
only universe zero. -/
module

import TetrominoDeposition.Goe.GeoTail.Point
public import TetrominoDeposition.Goe.StepComparisonTarget
import TetrominoDeposition.Goe.GeoBrownian.AllTimes
import TetrominoDeposition.Goe.GeoComposition
import TetrominoDeposition.Goe.GeoConeModulus
import TetrominoDeposition.Goe.GeoFlatLimitProof
import TetrominoDeposition.Goe.GeoJoin
import TetrominoDeposition.Goe.GeoLimitExists
import TetrominoDeposition.Goe.GeoModulusFromCone
import TetrominoDeposition.Goe.GeoOnePointProof
import TetrominoDeposition.Goe.GeoPassageProof
import TetrominoDeposition.Goe.GeoRectangles
import TetrominoDeposition.Goe.GeoRowProof
import TetrominoDeposition.Goe.GeoStripFromCone
import TetrominoDeposition.Goe.GeoStripLimit
import TetrominoDeposition.Goe.GeoTranslation
import TetrominoDeposition.Goe.GoeCdfContinuous
import TetrominoDeposition.Goe.GeometricReferenceProof
import TetrominoDeposition.Goe.StepComparisonProof
import TetrominoDeposition.Goe.StepEqualProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
namespace TetrominoDeposition.Goe
open Geo

/-- Both lattice estimates use the cone modulus and the same point tail.
The strip for limiting kernels also gives the transposed estimate. -/
private theorem evolution_of_pointTail (p : PointTail) : GeoEvolution := by
  have m := modulusFromCone crossing_geo p coneModulus
  have s := stripFromCone crossing_geo p coneModulus
  have l := limitStrip s
  exact geoEvolutionFromParts (limitExists p m) limitTranslation l
    (limitComposition passageComposition s)
    (limitAgreement passageComposition p m s)
    (limitAgreementReverse passageComposition p m s)
    (limitDrift_of_strip rowMaximum_geo s l)
    (limitMean_of_strip rowMaximum_geo s l)
    (limitPair_of_strip rowMaximum_geo s l)
    (limitFlat_of_strips s l)

/-- The same GOE law witnesses both conclusions. -/
public theorem flatLawAndVarianceZero :
    ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      IsGoeLaw ρ ∧ FlatLaw.{0} ρ ∧ VarianceLaw ρ := by
  have e := evolution_of_pointTail GeoTail.pointTail
  exact flatVarianceFromShort StepEqual.stepEqualAtOne
    (shortFromGeo e geoOnePoint continuous_goeCdf)

public theorem flatLawZero : FlatLawTarget.{0} := by
  obtain ⟨ρ,hρ,goe,flat,_⟩ := flatLawAndVarianceZero
  exact ⟨ρ,hρ,goe,flat⟩

end TetrominoDeposition.Goe
