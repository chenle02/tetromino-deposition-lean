/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CenterEnds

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

lemma end_average_bound {Z : Catalogue × Catalogue → ℝ} (hz : MemLp Z 2 (μ.prod μ)) :
    (∫ x, (∫ y, Z (x,y) ∂μ)^2 ∂μ) ≤ ‖hz.toLp _‖^2 := by
  rw [rows_square,integral_prod _ hz.integrable_sq]
  refine integral_mono_ae (average_two hz).integrable_sq
    hz.integrable_sq.integral_prod_left ?_
  filter_upwards [section_two hz] with x hx
  have h := variance_nonneg (fun y => Z (x,y)) μ
  rw [variance_eq_sub hx] at h
  exact sub_nonneg.mp h

lemma end_average (hi : iIndepFun wholeRow μ) (W n : ℕ) (hx : Integrable X μ) :
    ∀ᵐ x ∂μ, (∫ y, endsError W n X (x,y) ∂μ) =
      (∑ i ∈ shifts n, stripDiff μ W X i x) - (X x - ∫ y, X y ∂μ) := by
  let A := throughStrip W (n:ℤ)
  let D := throughStrip W (-(n:ℤ)-1)
  filter_upwards [read_section hi A hx,read_section hi D hx] with x ha hd
  have hc : Integrable (fun _ : Catalogue => X x) μ := integrable_const _
  have he : (∑ i ∈ shifts n, stripDiff μ W X i x) =
      rowMean μ A X x - rowMean μ D X x :=
    row_telescope n (fun i => rowMean μ (throughStrip W i) X x)
  rw [he]
  change (∫ y, (X (takeRows A x y) - X (takeRows D x y)) - (X x - X y) ∂μ) = _
  rw [integral_sub (ha.sub' hd) (hc.sub' hx),integral_sub ha hd,integral_sub hc hx,
    integral_const,probReal_univ,one_smul]
  rfl

end Chord

end TetrominoDeposition.Cell
