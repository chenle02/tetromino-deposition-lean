/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.NestedRows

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

lemma stripDiff_meas (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (W : ℕ) (hx : Measurable X) (i : ℤ) : Measurable (stripDiff μ W X i) :=
  (rowMean_meas μ _ hx).sub (rowMean_meas μ _ hx)

lemma stripDiff_sees (μ : Measure Catalogue) (W : ℕ) (X : Catalogue → ℝ) (i : ℤ) :
    seesRows (throughStrip W i) (stripDiff μ W X i) :=
  sees_sub (rowMean_sees _ _ _) (sees_mono (rowMean_sees _ _ _)
    (through_mono W (show i-1 ≤ i by omega)))

lemma stripDiff_bound (hi : iIndepFun wholeRow μ) (W : ℕ)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (i : ℤ) :
    ∀ᵐ x ∂μ, |stripDiff μ W X i x| ≤ 4*B := by
  filter_upwards [rowMean_bound hi (throughStrip W i) hb,
    rowMean_bound hi (throughStrip W (i-1)) hb] with x h₁ h₂
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma rowMean_int (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hx : Integrable X μ) : Integrable (rowMean μ S X) μ :=
  ((select_mp hi S).integrable_comp_of_integrable hx).integral_prod_left

lemma diff_int (hi : iIndepFun wholeRow μ) (W : ℕ)
    (hx : Integrable X μ) (i : ℤ) : Integrable (stripDiff μ W X i) μ :=
  (rowMean_int hi _ hx).sub (rowMean_int hi _ hx)

end Chord

end TetrominoDeposition.Cell
