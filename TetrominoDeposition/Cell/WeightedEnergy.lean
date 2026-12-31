/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WeightedSteps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma weighted_prefix (hi : iIndepFun wholeRow μ) (hk : Integrable K μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ K x) (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B)
    (J : Finset ℤ) (hJ : ∀ i ∈ J, seesRows (throughStrip W (i-1)) K)
    (hT : ∀ i ∈ J, throughStrip W i ⊆ T) :
    (∑ i ∈ J, weightedSquare μ K (stripDiff μ W X i)) ≤
      weightedSquare μ K (rowMean μ T X) := by
  induction J using Finset.induction_on_max generalizing T with
  | empty => simpa using weighted_nonneg hn (rowMean μ T X)
  | insert a J lt ih =>
    have ha := hJ a (Finset.mem_insert_self _ _)
    have h₁ := through_mono W (show a-1 ≤ a by omega)
    have h₂ := hT a (Finset.mem_insert_self _ _)
    have he := weighted_between hi hk ha hx hb h₁
    have hm := weighted_between hi hk (sees_mono ha h₁) hx hb h₂
    have hle := weighted_nonneg hn (rowMean μ T X - rowMean μ (throughStrip W a) X)
    rw [hm] at hle
    have hp := ih (T:=throughStrip W (a-1)) (fun i h => hJ i (Finset.mem_insert_of_mem h))
      (fun i h => through_mono W (Int.le_sub_one_of_lt (lt i h)))
    rw [Finset.sum_insert (fun h => (lt a h).false)]
    change weightedSquare μ K (rowMean μ (throughStrip W a) X -
      rowMean μ (throughStrip W (a-1)) X) + _ ≤ _
    rw [he]
    exact (add_le_add_right hp _).trans ((sub_add_cancel _ _).le.trans (sub_nonneg.mp hle))

lemma weighted_energy (hi : iIndepFun wholeRow μ) (hk : Integrable K μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ K x) (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B)
    (J : Finset ℤ) (hJ : ∀ i ∈ J, seesRows (throughStrip W (i-1)) K) :
    (∑ i ∈ J, weightedSquare μ K (stripDiff μ W X i)) ≤ weightedSquare μ K X := by
  have hs : seesRows univ K := by
    intro x y
    have e : takeRows univ x y = x := by
      apply Prod.ext <;> funext a <;> simp [takeRows]
    rw [e]
  exact (weighted_prefix hi hk hn hx hb J hJ (fun _ _ => subset_univ _)).trans
    (weighted_project hi hk hn hs hx hb)

end Chord

end TetrominoDeposition.Cell
