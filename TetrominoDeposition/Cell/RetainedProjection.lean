/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedRows
public import TetrominoDeposition.Cell.ChildSlidePair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

/-- Difference of two nested row averages. -/
def rowBand (μ : Measure Catalogue) (A C : Set ℤ) (V : Catalogue → ℝ) :=
  rowMean μ A V - rowMean μ C V

lemma band_meas (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (A C : Set ℤ) (hv : Measurable V) :
    Measurable (rowBand μ A C V) :=
  (rowMean_meas μ A hv).sub (rowMean_meas μ C hv)

lemma band_bound (hi : iIndepFun wholeRow μ)
    (A C : Set ℤ) (hb : ∀ᵐ x ∂μ, |V x| ≤ B) :
    ∀ᵐ x ∂μ, |rowBand μ A C V x| ≤ B+B := by
  filter_upwards [rowMean_bound hi A hb,rowMean_bound hi C hb] with x ha hc
  exact (abs_sub _ _).trans (add_le_add ha hc)

lemma band_zero (hi : iIndepFun wholeRow μ) (h : C ⊆ A)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ B) :
    pairing μ (rowBand μ A C V) (rowMean μ C V) = 0 := by
  have hp := (row_mem hv hb).integrable one_le_two
  have h1 := rowMean_int hi C hp
  have h2 := rowMean_sees μ C V
  calc
    _ = pairing μ (rowMean μ C V) (rowBand μ A C V) :=
      integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = 0 := by
      rw [rowBand,pairing_sub_right (row_mem (rowMean_meas μ C hv) (rowMean_bound hi C hb))
        (row_mem (rowMean_meas μ A hv) (rowMean_bound hi A hb))
        (row_mem (rowMean_meas μ C hv) (rowMean_bound hi C hb)),
        read_product hi hv hb h1 (sees_mono h2 h),read_product hi hv hb h1 h2,sub_self]

end Chord

end TetrominoDeposition.Cell
