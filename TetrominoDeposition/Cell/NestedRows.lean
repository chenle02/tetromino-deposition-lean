/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ReadPair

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

lemma rowMean_inter (hi : iIndepFun wholeRow μ)
    (S T : Set ℤ) (hx : Integrable X μ) :
    rowMean μ S (rowMean μ T X) =ᵐ[μ] rowMean μ (S ∩ T) X := by
  filter_upwards [read_section hi (S ∩ T) hx] with x h
  let Z := fun y => X (takeRows (S ∩ T) x y)
  have hz : Integrable Z μ := h
  have hp := select_mp hi T
  have he := (ramp_pull hp hz.aestronglyMeasurable.aemeasurable).integral_eq
  change (∫ y, rowMean μ T X (takeRows S x y) ∂μ) = ∫ y, Z y ∂μ
  rw [← he,integral_prod _ (hp.integrable_comp_of_integrable hz)]
  simp only [rowMean,take_inter,Function.comp_apply,Z,selectRows]

lemma through_mono (W : ℕ) (h : i ≤ j) : throughStrip W i ⊆ throughStrip W j :=
  Iio_subset_Iio (mul_le_mul_of_nonneg_right (by omega : i+1 ≤ j+1)
    (by omega : (0:ℤ) ≤ W))

lemma through_left (W : ℕ) (i : ℤ) : throughStrip W (i-1) = Iio (i*(W:ℤ)) := by
  simp [throughStrip]

lemma through_cut (W : ℕ) (i : ℤ) :
    (inStrip W i)ᶜ ∩ throughStrip W i = throughStrip W (i-1) := by
  rw [through_left]
  ext z
  simp only [mem_inter_iff,mem_compl_iff,throughStrip,inStrip,mem_Ico,mem_Iio,
    add_mul,one_mul]
  omega

lemma earlier_rows (W : ℕ) (h : i < j) : throughStrip W i ⊆ (inStrip W j)ᶜ := by
  intro z hz
  have he := through_mono W (show i ≤ j-1 by omega) hz
  rw [through_left,mem_Iio] at he
  exact fun ha => he.not_ge ha.1

end Chord

end TetrominoDeposition.Cell
