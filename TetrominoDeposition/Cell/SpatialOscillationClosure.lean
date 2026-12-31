/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationWalk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

open SpatialOscillation

universe u

/-- Uniform spatial moments suffice for ordinary profiles. For the Gaussian
walk the increment law supplies these moments at every integer order. -/
theorem spatialOscillation : SpatialOscillation.{u} :=
  ⟨uniform.{u}, from_moments, walk_osc⟩

end TetrominoDeposition.Cell
