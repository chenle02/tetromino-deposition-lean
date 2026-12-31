/-
Le Chen. A2 (AffineEnds): the three clauses of EndEstimate at either end of an affine piece.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Lower2

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages Rays Rays.Ends

universe v

theorem affineEnds : AffineEnds.{v} := by
  intro hAT Ω _ X l r u ν h hp hP e he μ hL
  obtain ⟨hlim, hI, hS⟩ := hL
  have : IsProbabilityMeasure μ := hlim.1
  refine ⟨?_, upper_clause hP hI hS, lower_clause hAT hp hP he hI hS⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact mean_zero hI u ν hT

end TetrominoDeposition.Speed
