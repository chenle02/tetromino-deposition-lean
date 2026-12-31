/-
T:goe-flat, short route (d), equation (9). See Airy1GumbelContrib/PORT-NOTES.md for the import
from Le Chen's airy1-gumbel-lean at 3ede111e.
-/
module

public import TetrominoDeposition.Goe.FlatTasepSeriesTarget
import TetrominoDeposition.Goe.Airy1GumbelContrib.FddMeasure.TasepScaling

public section

set_option autoImplicit false

namespace TetrominoDeposition.Goe

/-- The finite-set limit uses the same observation map, lower orthant and
Fredholm series as the imported theorem. A singleton gives the one-time limit. -/
theorem flatTasepSeries : FlatTasepSeries :=
  AiryFdd.tendsto_flatTasepCdf_extendedSeries

end TetrominoDeposition.Goe
