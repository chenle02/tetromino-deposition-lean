/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowMeanBasic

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

lemma read_product (hi : iIndepFun wholeRow μ)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B)
    (hy : Integrable Y μ) (hs : seesRows S Y) :
    pairing μ Y (rowMean μ S X) = pairing μ Y X := by
  let Z := fun x => Y x * X x
  have hz : Integrable Z μ := hy.mul_bdd hx.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb : ∀ᵐ x ∂μ, ‖X x‖ ≤ B)
  have hp := select_mp hi S
  have he := (ramp_pull hp hz.aestronglyMeasurable.aemeasurable).integral_eq
  change (∫ x, Y x * rowMean μ S X x ∂μ) = ∫ x, Z x ∂μ
  rw [← he,integral_prod _ (hp.integrable_comp_of_integrable hz)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rowMean,Function.comp_apply,Z,selectRows,hs x,integral_const_mul]

lemma read_section (hi : iIndepFun wholeRow μ) (S : Set ℤ) (hx : Integrable X μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => X (takeRows S x y)) μ :=
  ((select_mp hi S).integrable_comp_of_integrable hx).prod_right_ae

lemma rowMean_sub (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hx : Integrable X μ) (hy : Integrable Y μ) :
    rowMean μ S (X-Y) =ᵐ[μ] rowMean μ S X - rowMean μ S Y := by
  filter_upwards [read_section hi S hx,read_section hi S hy] with x h₁ h₂
  exact integral_sub h₁ h₂

end Chord

end TetrominoDeposition.Cell
