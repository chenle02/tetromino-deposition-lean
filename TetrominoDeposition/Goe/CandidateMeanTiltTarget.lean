/-
Le Chen. U7 candidate, L:goe-drift, Chapter 18. Second-order expansion of the even part of the
tilted current.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Goe.FlatTransfer

/-- CM4. The current U need not be independent of the Brownian increment Z.
At half-width √t the variance is 2D√t. The two exponential factors correspond
to drifts p and -p. The error after division by t tends to zero. -/
def EvenTiltEstimate : Prop :=
  ∀ (D : ℝ≥0) (p A : ℝ), 0 < D → 0 < A →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U Z : Ω → ℝ),
      MemLp U 2 P → (∫ w, U w ∂P) = 0 →
      (∫ w, U w ^ 2 ∂P) ≤ A * t ^ (2 / 3 : ℝ) →
      HasLaw Z (gaussianReal 0 (D * (2 * Real.sqrt t).toNNReal)) P →
      let W := fun (q : ℝ) (w : Ω) =>
        U w * Real.exp (q / D * Z w - Real.sqrt t * q ^ 2 / D)
      Integrable (W p) P ∧ Integrable (W (-p)) P ∧
      |((∫ w, W p w ∂P) + (∫ w, W (-p) w ∂P)) / 2 -
          p ^ 2 / (2 * (D : ℝ) ^ 2) * covariance U (fun w => Z w ^ 2) P| ≤
        C * t ^ (13 / 12 : ℝ)

end TetrominoDeposition.Goe.FlatTransfer
