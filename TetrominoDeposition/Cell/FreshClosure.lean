module

public import TetrominoDeposition.Cell.CutIndependence
public import TetrominoDeposition.Cell.RestartLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The coloured counts have independent restrictions on disjoint
interval families and the full clock law restarts at deterministic cuts. -/
theorem freshRegions : FreshRegions := by
  intro α Ω _ P _ N B h
  exact ⟨clocks_meas h, fun _ A hd => ⟨fun i => region_meas (A i), regions_independent h hd⟩,
    fun a => ⟨through_meas a, restart_meas a, restart_independent h a, restart_law h a⟩⟩

end TetrominoDeposition.Cell
