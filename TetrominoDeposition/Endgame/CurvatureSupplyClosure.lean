/-
Le Chen. Curvature on the reference space. T03, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureSupplyTarget
public import TetrominoDeposition.Endgame.EndDirectionsClosure
public import TetrominoDeposition.Endgame.CurvatureClosure

@[expose] public section

namespace TetrominoDeposition.Endgame

/-- Use both starts on the given clocks and keep the same Gaussian
law in the slope derivative and the full-gain covariance. -/
theorem curvatureSupply.{u} : CurvatureSupply.{u} := by
  intro α ha ν _ d hd walk Ω _ P _ D B clocks hv scales hB directions localBounds
  exact conditionalCurvature.{u} α ha ν d hd walk Ω P D clocks hv scales
    (endDirectionsSupply.{u} α Ω P D B clocks hB directions) localBounds

end TetrominoDeposition.Endgame
