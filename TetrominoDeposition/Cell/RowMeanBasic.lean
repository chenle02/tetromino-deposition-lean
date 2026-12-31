/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowChoices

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

lemma sees_mono (h : seesRows S X) (hst : S ⊆ T) : seesRows T X := by
  intro x y
  rw [← h (takeRows T x y) y,take_nested hst,h]

lemma sees_sub (hx : seesRows S X) (hy : seesRows S Y) : seesRows S (X-Y) := by
  intro x y
  simp only [Pi.sub_apply,hx x y,hy x y]

lemma rowMean_sees (μ : Measure Catalogue) (S : Set ℤ) (X : Catalogue → ℝ) :
    seesRows S (rowMean μ S X) := by
  intro x y
  simp only [rowMean,take_nested (Subset.refl S)]

lemma rowMean_meas (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (S : Set ℤ) (hx : Measurable X) : Measurable (rowMean μ S X) :=
  (hx.comp (select_meas S)).stronglyMeasurable.integral_prod_right'.measurable

lemma rowMean_bound (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ B) : ∀ᵐ x ∂μ, |rowMean μ S X x| ≤ B := by
  have h := (select_mp hi S).quasiMeasurePreserving.ae hb
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  have he := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun y => X (takeRows S x y)) (C:=B) (by
      simpa only [Real.norm_eq_abs,selectRows] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one,rowMean] using he

lemma row_mem (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) :
    MemLp X 2 μ := MemLp.of_bound hx.aestronglyMeasurable B
  (by simpa only [Real.norm_eq_abs] using hb)

end Chord

end TetrominoDeposition.Cell
