/-
Le Chen. Summing the contributions from a final group of independent anchors. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.Response

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

def contribution (P : Measure Ω) (Z : Ω → Stream L) (n j : ℕ) (φ : ColumnTest L) :=
  2 * dotMean P (centeredHeight Z n) (tested Z j φ) -
    dotMean P (tested Z j φ) (tested Z j φ)

def scaledTest (t : ℝ) (φ : ColumnTest L) : ColumnTest L := fun a x => t * φ a x

lemma CenteredTest.scale {φ : ColumnTest L} (hc : CenteredTest φ) (t : ℝ) :
    CenteredTest (scaledTest t φ) := by
  constructor
  · intro a
    simp only [scaledTest,← Finset.mul_sum,hc.1,mul_zero]
  · intro x
    simp only [scaledTest,← Finset.mul_sum,hc.2,mul_zero]

lemma contribution_bound (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n j : ℕ)
    {φ : ColumnTest L} (hc : CenteredTest φ) {b d : ℝ}
    (hs : ∀ a, (∑ x, φ a x ^ 2) ≤ b)
    (hd : d ≤ dotMean P (deletedGain Z n j) (tested Z j φ)) {t : ℝ} (ht : 0 ≤ t) :
    2*t*d - t^2*b ≤ contribution P Z n j (scaledTest t φ) := by
  let X := centeredHeight Z n
  let V := tested Z j φ
  let W := tested Z j (scaledTest t φ)
  have he : dotMean P X W = t * dotMean P X V := by
    unfold dotMean
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact mul_left_comm _ t _
  have hu : dotMean P W W ≤ t^2*b := by
    have hw : L2Columns P W := test_l2 h _ _
    have eq : (∫ _ : Ω, t^2*b ∂P) = t^2*b := by rw [integral_const,probReal_univ,one_smul]
    refine (integral_mono (integrable_dot hw hw) (integrable_const _) ?_).trans_eq eq
    intro ω
    change (∑ x, W ω x * W ω x) ≤ t^2*b
    simp only [W,tested,scaledTest,← sq,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs _) (sq_nonneg _)
  change _ ≤ 2 * dotMean P X W - dotMean P W W
  rw [he,← mul_assoc]
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (by positivity)) hu
  exact hd.trans_eq (response ha h n j hc).symm

lemma sum_contributions (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    {m n : ℕ} (hm : m ≤ n) (φ : ℕ → ColumnTest L) (hc : ∀ i < m, CenteredTest (φ i)) :
    (∑ i ∈ Finset.range m, contribution P Z n (n-1-i) (φ i)) ≤
      (L:ℝ) * ∫ ω, widthSq (height (Z ω) n) ∂P := by
  rw [← centered_norm]
  refine projection_bound (centered_columns ha h n) m (fun i => tested Z (n-1-i) (φ i))
    (fun i _ => test_l2 h _ _) ?_
  intro i hi j hj hij
  exact test_orthogonal h (by omega) _ (hc j hj)

end TetrominoDeposition.Ring
