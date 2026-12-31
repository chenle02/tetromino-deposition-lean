/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.EndpointSet
public import TetrominoDeposition.Cell.DepthMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Two finite searches, their tails and moments, and the inclusion
of actual routes for the full catalogue and for the single cell. -/
theorem twoSearches.{u} : TwoSearches.{u} := by
  refine ⟨route_bounds,?_⟩
  intro Ω _ P _ N h
  constructor
  · intro side J C s t hst z
    refine depth_law ?_ (seek_bound h side hst J C z)
    intro ω
    cases side <;> trivial
  · filter_upwards [(depth_and_good h).2,all_searches h] with ω hn hf
    have he := exactDepth_of_finite hf
    exact ⟨hn,he,fun _ _ hst _ _ => both_endpoints hn he hst⟩

end TetrominoDeposition.Cell
