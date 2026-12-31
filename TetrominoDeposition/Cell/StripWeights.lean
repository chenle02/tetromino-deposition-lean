/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripJensen

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

/-- A weight measurable before the strips to be summed can be kept inside
each integral in the square estimate. -/
def weightedSquare (μ : Measure Catalogue) (K X : Catalogue → ℝ) :=
  ∫ x, K x * X x ^ 2 ∂μ

omit [IsProbabilityMeasure μ] in
lemma times_bounded (hk : Integrable K μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ B) : Integrable (fun x => K x * X x) μ :=
  hk.mul_bdd hx.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)

omit [IsProbabilityMeasure μ] in
lemma times_square (hk : Integrable K μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ B) : Integrable (fun x => K x * X x ^ 2) μ := by
  refine times_bounded hk (hx.pow_const 2) (B:=B^2) ?_
  filter_upwards [hb] with x h
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

omit [IsProbabilityMeasure μ] in
lemma weighted_nonneg (hk : ∀ᵐ x ∂μ, 0 ≤ K x) (X : Catalogue → ℝ) :
    0 ≤ weightedSquare μ K X :=
  integral_nonneg_of_ae (hk.mono fun _ h => mul_nonneg h (sq_nonneg _))

omit [IsProbabilityMeasure μ] in
lemma weighted_le (hk : Integrable K μ) (hn : ∀ᵐ x ∂μ, 0 ≤ K x)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) :
    weightedSquare μ K X ≤ (∫ x, K x ∂μ) * B^2 := by
  rw [weightedSquare,← integral_mul_const]
  apply integral_mono_ae (times_square hk hx hb) (hk.mul_const _)
  filter_upwards [hn,hb] with x h h'
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h'.trans (le_abs_self _))) h

end Chord

end TetrominoDeposition.Cell
