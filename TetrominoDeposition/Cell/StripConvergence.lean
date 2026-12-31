/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ReadContraction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

lemma sum_error_le (hi : iIndepFun wholeRow μ) (W n : ℕ) (hx : MemLp X 2 μ) :
    (∫ x, ((∑ i ∈ shifts n, stripDiff μ W X i x) - (X x - ∫ y, X y ∂μ))^2 ∂μ) ≤
      ‖(ends_mem hi W n hx).toLp _‖^2 := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (end_average_bound (ends_mem hi W n hx))
  filter_upwards [end_average hi W n (hx.integrable one_le_two)] with x he
  rw [he]

lemma strip_limit (hi : iIndepFun wholeRow μ) (h : 0 < W) (hx : MemLp X 2 μ) :
    Tendsto (fun n : ℕ => ∫ x,
        ((∑ i ∈ shifts n, stripDiff μ W X i x) - (X x - ∫ y, X y ∂μ))^2 ∂μ)
      atTop (𝓝 0) := by
  have ht := (ends_limit hi h hx).norm.pow 2
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (Eventually.of_forall fun n => sum_error_le hi W n hx)

end Chord

end TetrominoDeposition.Cell
