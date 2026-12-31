/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCenter
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval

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

lemma strip_ordered (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) (h : i < j) :
    pairing μ (stripDiff μ W X i) (stripDiff μ W X j) = 0 :=
  strip_test hi hx hb (diff_int hi W ((row_mem hx hb).integrable one_le_two) i)
    (sees_mono (stripDiff_sees μ W X i) (earlier_rows W h))

lemma strip_distinct (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) (h : i ≠ j) :
    pairing μ (stripDiff μ W X i) (stripDiff μ W X j) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact strip_ordered hi hx hb W h
  refine Eq.trans ?_ (strip_ordered hi hx hb W h)
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

lemma row_telescope (n : ℕ) (u : ℤ → ℝ) :
    (∑ i ∈ shifts n, (u i-u (i-1))) = u n - u (-(n:ℤ)-1) := by
  rw [shifts,Finset.sum_Icc_eq_sum_Ico_add _ (by omega)]
  have h := Finset.sum_Ico_int_sub n (fun i => -u (i-1))
  simp only [add_sub_cancel_right,show ∀ a b : ℝ, -a - -b = b - a from fun _ _ => by ring] at h
  rw [h]
  ring

end Chord

end TetrominoDeposition.Cell
