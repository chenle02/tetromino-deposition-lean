/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripDiagonal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma finite_energy_mem (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) (J : Finset ℤ) :
    MemLp (fun x => ∑ i ∈ J, stripDiff μ W X i x ^ 2) 2 μ := by
  apply memLp_finsetSum
  intro i _
  refine row_mem ((stripDiff_meas μ W hx i).pow_const 2) (B:=(4*B)^2) ?_
  filter_upwards [stripDiff_bound hi W hb i] with x h
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

lemma finite_fourth (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) (J : Finset ℤ) :
    (∫ x, (∑ i ∈ J, stripDiff μ W X i x ^ 2)^2 ∂μ) ≤ 96*B^4 := by
  let D := stripDiff μ W X
  let e := fun i => ∫ x, D i x ^ 2 ∂μ
  have h (A : Finset ℤ) :
      (∫ x, (∑ i ∈ A, D i x ^ 2)^2 ∂μ) ≤ (∑ i ∈ A, e i) * (24*B^2) := by
    induction A using Finset.induction_on_min with
    | empty => simp
    | insert i A lt ih =>
      have hn : i ∉ A := fun h => (lt i h).false
      have hd (j : ℤ) : Integrable (fun x => D i x ^ 2 * D j x ^ 2) μ :=
        times_square (row_mem (stripDiff_meas μ W hx i) (stripDiff_bound hi W hb i)).integrable_sq
          (stripDiff_meas μ W hx j) (stripDiff_bound hi W hb j)
      rw [expand_first (D:=D) i A hn hd (finite_energy_mem hi hx hb W A).integrable_sq,
        Finset.sum_insert hn]
      refine (add_le_add (add_le_add (strip_diagonal hi hx hb W i)
        (mul_le_mul_of_nonneg_left (strip_cross hi hx hb W i A lt) (by norm_num))) ih).trans_eq ?_
      unfold e D
      ring
  have h₁ : (∫ x, X x ^ 2 ∂μ) ≤ (2*B)^2 := by
    simpa [weightedSquare] using weighted_le (integrable_const (1:ℝ))
      (Eventually.of_forall fun _ => zero_le_one) hx hb
  exact (h J).trans ((mul_le_mul_of_nonneg_right ((strip_bessel hi hx hb W J).trans h₁)
    (by positivity : (0:ℝ) ≤ 24*B^2)).trans_eq (by ring))

end Chord

end TetrominoDeposition.Cell
