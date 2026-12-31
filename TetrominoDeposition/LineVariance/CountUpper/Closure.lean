/-
Le Chen. T:line-variance. Discharge the four inputs with the confirmed
G1, B1, B2 and B3 proofs. Export the estimates at fixed launch count.
We adapt the comparison of growth with gaps between neighbouring columns in S. Chatterjee,
Existence of stationary ballistic deposition on the infinite lattice (2023).
-/
module

public import TetrominoDeposition.LineVariance.CountUpper.Bounds
public import TetrominoDeposition.LineVariance.VariationProof
public import TetrominoDeposition.LineVariance.InsertionBounds.Closure
public import TetrominoDeposition.LineVariance.MeanSlopeProof

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance

theorem countUpperBounds : CountUpperBounds :=
  countUpperSupply reverseInsertion countVariation insertionBounds
    (meanSlopeBounds.slope insertionBounds.drift)

theorem pointwiseSlopeBound : PointwiseSlopeBound := countUpperBounds.slope

theorem excessDriftBound : ExcessDriftBound := countUpperBounds.drift

theorem reverseSquareBound : ReverseSquareBound := countUpperBounds.squares

theorem verticalCountBound : VerticalCountBound := countUpperBounds.vertical

/-- Uniform fixed-count input for the conditional variance in B5. -/
theorem countVarianceUpper : CountVarianceUpper := countUpperBounds.variance

/-- Uniform one-step bound for the variance of the conditional mean in B5. -/
theorem countMeanStep : CountMeanStep := countUpperBounds.meanStep

end TetrominoDeposition.LineVariance
