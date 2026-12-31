/-
Le Chen. The integrable error allowed at a single step. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.BlockWaves
public import TetrominoDeposition.Gaussian.StepDrift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {K C h τ : ℝ}

lemma wave_budget {F L : Profile ℝ → ℝ} (hw : WaveBound μ C)
    {l d : ℕ} (hl : 1 ≤ l) (hd : 1 ≤ d) (x : ℤ) (hh : 0 < h) (ht : 0 < τ)
    (hi : Integrable L μ) (he : |∫ X, L X ∂μ| ≤ K * (h*τ))
    (hb : ∀ᵐ X ∂μ, |F X - L X| ≤
      3 * (1 + wave l x X ^ 4 + wave d 0 X ^ 4) * (h*τ)) :
    MeanBudget μ F ((K + 3*(1+C+C)) * (h*τ)) := by
  obtain ⟨hiu,hu⟩ := hw l hl x
  obtain ⟨hiv,hv⟩ := hw d hd 0
  have hj := ((integrable_const (1:ℝ) (μ := μ)).add hiu).add hiv
  refine ⟨L,_,hi,(hj.const_mul 3).mul_const (h*τ),?_,hb⟩
  simp only [Pi.add_apply]
  have hu' : Integrable (fun X => 1 + wave l x X ^ 4) μ := (integrable_const _).add hiu
  rw [integral_mul_const,integral_const_mul,integral_add hu' hiv,
    integral_add (integrable_const _) hiu,add_mul K]
  simp only [integral_const,probReal_univ,one_smul]
  exact add_le_add he (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right hu 1) hv) (by norm_num)) (mul_pos hh ht).le)

end TetrominoDeposition.Gaussian
