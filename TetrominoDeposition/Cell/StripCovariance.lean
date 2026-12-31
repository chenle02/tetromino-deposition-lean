/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAverageLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma read_stripAverage (hi : iIndepFun wholeRow μ) (hs : StripInvariant μ W)
    (hx : Measurable X) (hu : Integrable X μ) (L : ℕ) (i : ℤ) :
    ∀ᵐ x ∂μ, rowMean μ (throughStrip W i) (stripAverage W L X) x =
      (∑ j ∈ shifts L, rowMean μ (throughStrip W (i-j)) X (byStrips W j x)) /
        ((shifts L).card:ℝ) := by
  have h := ae_all_iff.mpr fun j => read_section hi (throughStrip W i)
    ((hs j).integrable_comp_of_integrable hu)
  filter_upwards [h] with x he
  simp only [← read_by_strips hs hx i _ x]
  unfold rowMean stripAverage
  rw [integral_div,integral_finsetSum _ (f:=fun j y => X (moveRows (-(j*(W:ℤ)))
    (takeRows (throughStrip W i) x y))) (fun j _ => he j)]
  rfl

lemma diff_stripAverage (hi : iIndepFun wholeRow μ) (hs : StripInvariant μ W)
    (hx : Measurable X) (hu : Integrable X μ) (L : ℕ) (i : ℤ) :
    ∀ᵐ x ∂μ, stripDiff μ W (stripAverage W L X) i x =
      (∑ j ∈ shifts L, stripDiff μ W X (i-j) (byStrips W j x)) /
        ((shifts L).card:ℝ) := by
  filter_upwards [read_stripAverage hi hs hx hu L i,
    read_stripAverage hi hs hx hu L (i-1)] with x h₁ h₂
  simp only [stripDiff,h₁,h₂,Finset.sum_sub_distrib,sub_div,
    show ∀ j : ℤ, i-1-j = i-j-1 from fun _ => by omega]

end Chord

end TetrominoDeposition.Cell
