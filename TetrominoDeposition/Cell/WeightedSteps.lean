/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WeightedRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma weighted_project (hi : iIndepFun wholeRow μ) (hk : Integrable K μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ K x) (hs : seesRows S K)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) :
    weightedSquare μ K (rowMean μ S X) ≤ weightedSquare μ K X := by
  apply sub_nonneg.mp
  rw [← weighted_sub hk hx hb (rowMean_meas μ S hx) (rowMean_bound hi S hb)
    (weighted_read hi hk hs hx hb).symm]
  exact weighted_nonneg hn _

lemma weighted_between (hi : iIndepFun wholeRow μ) (hk : Integrable K μ)
    (hs : seesRows S K) (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B)
    (hst : S ⊆ T) :
    weightedSquare μ K (rowMean μ T X - rowMean μ S X) =
      weightedSquare μ K (rowMean μ T X) - weightedSquare μ K (rowMean μ S X) := by
  refine weighted_sub hk (rowMean_meas μ T hx) (rowMean_bound hi T hb)
    (rowMean_meas μ S hx) (rowMean_bound hi S hb) ?_
  refine Eq.trans ?_ (weighted_read hi hk hs hx hb).symm
  apply read_product hi hx hb (times_bounded hk (rowMean_meas μ S hx) (rowMean_bound hi S hb))
  apply sees_mono _ hst
  intro x y
  simp only [hs x y,rowMean_sees μ S X x y]

end Chord

end TetrominoDeposition.Cell
