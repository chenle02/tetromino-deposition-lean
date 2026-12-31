/-
Le Chen. Controlling the quadratic coefficient by Squares. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.SquareBalance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {l m : ℕ} {D : ℝ≥0}
  {τ r C : ℝ}

lemma common_bend (ht : 0 < τ) (hr : 0 ≤ r) (A : Profile ℝ → ℝ) (ha : ∀ X, 0 < A X)
    (c : ℝ) (hi : Integrable (squareError D l m 0) μ)
    (he : (∫ X, squareError D l m 0 X ∂μ) ≤ C * τ^4) :
    MeanBudget μ (fun X =>
      bend τ (A X) c * (r * blockMean l m X) / 2 - bend τ (A X) c * (r * D) / 2)
      ((1+C) * (r * τ)) := by
  have h := (integrable_const (1:ℝ) (μ := μ)).add (hi.div_const (τ^4))
  refine MeanBudget.of_bound (h.mul_const (r * τ)) ?_
    (Eventually.of_forall fun X => bend_deviation ht (ha X) c (blockMean l m X) r hr)
  simp only [Pi.add_apply]
  rw [integral_mul_const,integral_add (integrable_const _) (hi.div_const _),integral_div]
  simp only [integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    ((div_le_iff₀ (by positivity : 0 < τ^4)).mpr he) 1) (mul_nonneg hr ht.le)

end TetrominoDeposition.Gaussian
