/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedCenter
public import TetrominoDeposition.Cell.RetainedProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma retained_cancel (hi : iIndepFun wholeRow μ)
    (hs : S ⊆ A) (hd : S ∩ C = ∅)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ B)
    (hz : (∫ x, V x ∂μ) = 0) (hg : MemLp G 2 μ) :
    pairing (μ.prod μ) (G ∘ selectRows S)
      ((V - rowBand μ A C V) ∘ Prod.fst) = 0 := by
  have hm := hv.sub (band_meas μ A C hv)
  have hu := (row_mem hv hb).integrable one_le_two
  have hr := residual_bound hi A C hb
  rw [retained_product hi S hg (row_mem hm hr),
    ← read_product hi hm hr (rowMean_int hi S (hg.integrable one_le_two)) (rowMean_sees _ _ _)]
  unfold pairing
  calc
    _ = ∫ _ : Catalogue, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [retained_center hi hs hd hu hz] with x he
      rw [he,mul_zero]
    _ = 0 := by simp

end Chord

end TetrominoDeposition.Cell
