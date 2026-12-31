/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WeightedEnergy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma strip_bessel (hi : iIndepFun wholeRow μ)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) (W : ℕ) (J : Finset ℤ) :
    (∑ i ∈ J, ∫ x, stripDiff μ W X i x ^ 2 ∂μ) ≤ ∫ x, X x ^ 2 ∂μ := by
  have h := weighted_energy (W:=W) hi (integrable_const (1:ℝ))
    (Eventually.of_forall fun _ => zero_le_one) hx hb J (fun _ _ _ _ => rfl)
  simpa only [weightedSquare,one_mul] using h

lemma strip_cross (hi : iIndepFun wholeRow μ)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ)
    (i : ℤ) (J : Finset ℤ) (hJ : ∀ j ∈ J, i < j) :
    (∑ j ∈ J, ∫ x, stripDiff μ W X i x ^ 2 * stripDiff μ W X j x ^ 2 ∂μ) ≤
      (∫ x, stripDiff μ W X i x ^ 2 ∂μ) * (2*B)^2 := by
  have hk := (row_mem (stripDiff_meas μ W hx i) (stripDiff_bound hi W hb i)).integrable_sq
  have hn : ∀ᵐ x ∂μ, 0 ≤ stripDiff μ W X i x ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  refine le_trans (weighted_energy (W:=W) hi hk hn hx hb J ?_) (weighted_le hk hn hx hb)
  intro j hj
  apply sees_mono _ (through_mono W (Int.le_sub_one_of_lt (hJ j hj)))
  intro x y
  simp only [stripDiff_sees μ W X i x y]

end Chord

end TetrominoDeposition.Cell
