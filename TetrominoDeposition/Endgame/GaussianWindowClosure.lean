/-
Le Chen. The stationary profile against Gaussian walks on the time window. Book, Chapter 16
(E:tt-gaussian). The book follows sections 32 and 38 of the all-sticky draft directed by James
Stephens.
-/
module

public import TetrominoDeposition.Endgame.GaussianWindowTarget
public import TetrominoDeposition.Endgame.TripleGaussianClosure
public import TetrominoDeposition.Cell.SquaresClosure
public import TetrominoDeposition.Gaussian.ReplacementClosure

@[expose] public section

namespace TetrominoDeposition.Endgame

open Gaussian

universe u

/-- The averages of squares give the spatial comparison, which the scale moves
to the time window. -/
theorem gaussianWindow : GaussianWindowSupply.{u} := by
  intro b p c hp hc hb σ _ δ D h0 h1 hP hM hV hQ
  exact tripleGaussian b p c hp hc hb σ D
    (conditionalReplacement σ δ D h0 h1 hP hM hV (squares σ δ D hP hV hQ))

end TetrominoDeposition.Endgame
