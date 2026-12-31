/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripBessel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma strip_diagonal (hi : iIndepFun wholeRow μ)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) (i : ℤ) :
    (∫ x, stripDiff μ W X i x ^ 2 * stripDiff μ W X i x ^ 2 ∂μ) ≤
      (∫ x, stripDiff μ W X i x ^ 2 ∂μ) * (4*B)^2 :=
  weighted_le ((row_mem (stripDiff_meas μ W hx i) (stripDiff_bound hi W hb i)).integrable_sq)
    (Eventually.of_forall fun _ => sq_nonneg _) (stripDiff_meas μ W hx i)
    (stripDiff_bound hi W hb i)

omit [IsProbabilityMeasure μ] in
lemma expand_first {D : ℤ → Catalogue → ℝ} (i : ℤ) (J : Finset ℤ) (hj : i ∉ J)
    (hd : ∀ j, Integrable (fun x => D i x ^ 2 * D j x ^ 2) μ)
    (hu : Integrable (fun x => (∑ j ∈ J, D j x ^ 2)^2) μ) :
    (∫ x, (∑ j ∈ insert i J, D j x ^ 2)^2 ∂μ) =
      (∫ x, D i x ^ 2 * D i x ^ 2 ∂μ) +
      2 * (∑ j ∈ J, ∫ x, D i x ^ 2 * D j x ^ 2 ∂μ) +
      (∫ x, (∑ j ∈ J, D j x ^ 2)^2 ∂μ) := by
  let F := fun j x => D i x ^ 2 * D j x ^ 2
  have he : (fun x => (∑ j ∈ insert i J, D j x ^ 2)^2) =
      fun x => F i x + 2 * (∑ j ∈ J, F j x) + (∑ j ∈ J, D j x ^ 2)^2 := by
    funext x
    simp only [F,Finset.sum_insert hj,← Finset.mul_sum]
    ring
  have h : Integrable (fun x => 2 * ∑ j ∈ J, F j x) μ :=
    (integrable_finsetSum J (f:=F) (fun j _ => hd j)).const_mul _
  have h' : Integrable (fun x => F i x + 2 * ∑ j ∈ J, F j x) μ := (hd i).add h
  rw [he,integral_add h' hu,integral_add (show Integrable (F i) μ from hd i) h,
    integral_const_mul,integral_finsetSum _ (f:=F) (fun j _ => hd j)]

end Chord

end TetrominoDeposition.Cell
