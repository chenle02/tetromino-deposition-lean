/-
Le Chen. T:line-variance. Reverse second moments at one rank and their sum over all ranks.
Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.CountUpperTarget
public import TetrominoDeposition.LineVariance.ReverseInsertionProof

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance.B4

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- The centered variance of each letter is at most its second moment. -/
lemma variance_le_squares (g : ReverseInsertion) (hL : 9 ≤ L) (n : ℕ) :
    countVariance L μ n ≤ reverseSquares L μ n := by
  rw [(g L hL μ).2]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold avg
  refine integral_mono Integrable.of_finite Integrable.of_finite fun v => ?_
  dsimp only
  rw [ReverseWord.finite_variance]
  exact sub_le_self _ (sq_nonneg _)

/-- Bound one factor, keeping track of the vertical part of the gain. -/
lemma letter_square (hb : GainBounds) (hL : 9 ≤ L) (j : ℕ) (v : List (Letter L))
    (a : Letter L) :
    (insertionGain L μ j v a)^2 ≤
      (4 + 5 * countSlope L μ j / 2) * insertionGain L μ j v a -
      (5 * countSlope L μ j / 2) * verticalGain L μ j v a := by
  obtain ⟨hn, hv, hi⟩ := hb L hL μ j v a
  rw [pow_two, verticalGain]
  by_cases h : Cell.interacting a.2
  · simp only [h, ite_true, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hi h).1 hn
  · simp only [h, ite_false, add_mul, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right (hv h).1 hn

/-- Average the current letter first. The coefficient of the vertical
contribution is nonpositive, so its lower bound gives an upper estimate. -/
lemma suffix_square (hb : InsertionBounds) (hL : 9 ≤ L) (j : ℕ) (v : List (Letter L)) :
    (L : ℝ) * (∫ a, (insertionGain L μ j v a)^2 ∂letterLaw L μ) ≤
      ((4 + 5 * countSlope L μ j / 2) * L) *
        (∫ a, insertionGain L μ j v a ∂letterLaw L μ) -
      (5 * countSlope L μ j / 2) * verticalRate μ := by
  have h := integral_mono (μ := letterLaw L μ) Integrable.of_finite Integrable.of_finite
    (letter_square (μ := μ) hb.gain hL j v)
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul] at h
  have hs : 0 ≤ countSlope L μ j := integral_nonneg fun _ => abs_nonneg _
  have hv := mul_le_mul_of_nonneg_left (hb.vertical L hL μ j v)
    (show 0 ≤ 5 * countSlope L μ j / 2 by positivity)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)).trans (by linarith only [hv])

/-- After averaging the suffix, G1 fixes the total mean at count j+k. -/
lemma rank_square (g : ReverseInsertion) (hb : InsertionBounds) (hL : 9 ≤ L) (j k : ℕ) :
    (L : ℝ) * avg L μ k (fun v => ∫ a, (insertionGain L μ j v a)^2 ∂letterLaw L μ) ≤
      4 * verticalRate μ + excessDrift L μ (j + k) * (4 + 5 / 2 * countSlope L μ j) := by
  have h := integral_mono (μ := wordLaw L μ k) Integrable.of_finite Integrable.of_finite
    (fun w => suffix_square (μ := μ) hb hL j (List.ofFn w))
  rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have hm := (g L hL μ).1 j k
  unfold avg at hm
  rw [hm] at h
  refine h.trans (le_of_eq ?_)
  unfold excessDrift
  ring

lemma squares (g : ReverseInsertion) (hb : InsertionBounds) : ReverseSquareBound := by
  intro L _ hL μ _ n
  refine ⟨variance_le_squares g hL n, ?_⟩
  unfold reverseSquares
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, (4 * verticalRate μ + excessDrift L μ (n - 1) *
        (4 + 5 / 2 * countSlope L μ (n - 1 - k))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have h := rank_square (μ := μ) g hb hL (n - 1 - k) k
      rw [show n - 1 - k + k = n - 1 by omega] at h
      exact h
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_range_reflect (countSlope L μ)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end TetrominoDeposition.LineVariance.B4
