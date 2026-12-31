/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.VisibleDiff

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

lemma strip_erase (hi : iIndepFun wholeRow μ)
    (W : ℕ) (hx : Integrable X μ) (i : ℤ) :
    ∀ᵐ x ∂μ, rowMean μ (inStrip W i)ᶜ (stripDiff μ W X i) x = 0 := by
  let S := (inStrip W i)ᶜ
  let A := throughStrip W i
  let D := throughStrip W (i-1)
  have hl : S ∩ A = D := through_cut W i
  have hr : S ∩ D = D := inter_eq_self_of_subset_right
    (earlier_rows W (show i-1 < i by omega))
  filter_upwards [rowMean_sub hi S (rowMean_int hi A hx) (rowMean_int hi D hx),
    rowMean_inter hi S A hx,rowMean_inter hi S D hx] with x he ha hd
  change rowMean μ S (rowMean μ A X - rowMean μ D X) x = 0
  rw [he,Pi.sub_apply,ha,hd,hl,hr,sub_self]

lemma strip_test (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B)
    (hy : Integrable Y μ) (he : seesRows (inStrip W i)ᶜ Y) :
    pairing μ Y (stripDiff μ W X i) = 0 := by
  rw [← read_product hi (stripDiff_meas μ W hx i) (stripDiff_bound hi W hb i) hy he]
  have hu := (row_mem hx hb).integrable one_le_two
  unfold pairing
  calc
    _ = ∫ _ : Catalogue, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [strip_erase hi W hu i] with x hz
      rw [hz,mul_zero]
    _ = 0 := by simp

end Chord

end TetrominoDeposition.Cell
