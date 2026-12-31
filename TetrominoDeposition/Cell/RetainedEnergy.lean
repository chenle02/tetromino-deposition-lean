/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma band_pair (hi : iIndepFun wholeRow μ) (h : C ⊆ A)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ B) :
    pairing μ (rowBand μ A C V) V =
      pairing μ (rowBand μ A C V) (rowBand μ A C V) := by
  have hu := row_mem (band_meas μ A C hv) (band_bound hi A C hb)
  have hs : seesRows A (rowBand μ A C V) :=
    sees_sub (rowMean_sees _ _ _) (sees_mono (rowMean_sees _ _ _) h)
  change _ = pairing μ (rowBand μ A C V) (rowMean μ A V - rowMean μ C V)
  rw [pairing_sub_right hu (row_mem (rowMean_meas μ A hv) (rowMean_bound hi A hb))
    (row_mem (rowMean_meas μ C hv) (rowMean_bound hi C hb)),
    band_zero hi h hv hb,sub_zero,read_product hi hv hb (hu.integrable one_le_two) hs]

lemma band_energy (hi : iIndepFun wholeRow μ) (h : C ⊆ A)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ B) :
    (∫ x, ((V - rowBand μ A C V) x)^2 ∂μ) ≤ ∫ x, V x^2 ∂μ := by
  have he := weighted_sub (μ:=μ) (integrable_const (1:ℝ)) hv hb
    (band_meas μ A C hv) (band_bound hi A C hb)
    (by simpa only [one_mul] using band_pair hi h hv hb)
  simp only [weightedSquare,one_mul] at he
  exact he.trans_le (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _))

end Chord

end TetrominoDeposition.Cell
