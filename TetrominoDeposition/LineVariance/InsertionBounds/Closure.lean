/-
Le Chen. T:line-variance. Last-rank contributions to the fixed-count drift and assembly of
the four estimates. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.InsertionBounds.Gain

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.LineVariance.B2

open Graphical TetrominoDeposition.Ring

open scoped Classical

variable {L : ℕ} [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] (j : ℕ)

/-- Reveal the last letter independently of the prefix, then sum its
possible anchors. The count before insertion is j. -/
lemma last_gain (L : ℕ) [NeZero L] :
    (L : ℝ) * (expectedHeight L μ (j+1) - expectedHeight L μ j) =
      ∫ g, ∑ x, insertionGain L μ j [] (x,g) ∂μ := by
  rw [← letter_sum μ (insertionGain L μ j [])]
  congr 1
  change avg L μ (j+1) (fun u => run u 0 0) - avg L μ j (fun u => run u 0 0) = _
  rw [avg_add (stream μ L) j 1]
  simp_rw [avg_one (stream μ L)]
  simp only [insertionGain, avg, List.append_nil]
  rw [integral_integral_swap (f := fun (a : Letter L) (u : Fin j → Letter L) =>
    run (List.ofFn u ++ [a]) 0 0 - run (List.ofFn u) 0 0) Integrable.of_finite]
  simp_rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure μ] in
lemma at_zero (g : Mark) (x : ZMod L) :
    insertionGain L μ j [] (x,g) = mean L μ j (fun h => launch h (x,g) 0 - h 0) :=
  gain_eq μ j [] (x,g)

/-- Reindex the last insertion by the written offsets reaching zero.
The injection uses width < L and so also covers anchors across the cut. -/
lemma anchor_sum (hL : 9 ≤ L) (g : Mark) :
    ∑ x : ZMod L, insertionGain L μ j [] (x,g) =
      ∑ i ∈ footprint g, insertionGain L μ j [] (-(i : ZMod L),g) := by
  let A := fun i : ℤ => -(i : ZMod L)
  have hinj : Set.InjOn A (footprint g : Set ℤ) := by
    intro i hi k hk e
    apply Landing.ring_separate (0 : ZMod L) (width_lt hL g) hi hk
    exact congrArg (fun z : ZMod L => 0 + z) (neg_injective e)
  rw [← Finset.sum_image (f := fun x => insertionGain L μ j [] (x,g)) hinj]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have hoff : ∀ i ∈ footprint g, x + i ≠ 0 := by
    intro i hi e
    exact hx (Finset.mem_image.mpr ⟨i,hi,(eq_neg_of_add_eq_zero_left e).symm⟩)
  rw [at_zero]
  simp only [off_foot (x,g) _ 0 hoff, sub_self, mean_const]

lemma vertical_last (hL : 9 ≤ L) {g : Mark} (hg : ¬ Cell.interacting g) :
    ∑ x : ZMod L, insertionGain L μ j [] (x,g) = ((piece g.1).card : ℝ) := by
  rw [anchor_sum μ j hL, (vertical_row g hg).1, Finset.sum_singleton,
    Int.cast_zero, neg_zero, at_zero]
  simp only [vertical_at hL hg, add_sub_cancel_left, mean_const]

lemma interacting_last (hL : 9 ≤ L) {g : Mark} (hg : Cell.interacting g) :
    (Landing.width g : ℝ) * (countSlope L μ j / 2) ≤
      ∑ x : ZMod L, insertionGain L μ j [] (x,g) ∧
    (∑ x : ZMod L, insertionGain L μ j [] (x,g)) ≤
      (Landing.width g : ℝ) * (4 + 5 * countSlope L μ j / 2) := by
  have card (r : ℝ) : (Landing.width g : ℝ) * r = ∑ _i ∈ footprint g, r := by
    rw [Finset.sum_const, nsmul_eq_mul, (sizes g).2.2.2]
  rw [anchor_sum μ j hL, card, card]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [at_zero]
    simpa only [neg_add_cancel] using rise_lower μ j hL hg hi (-(i : ZMod L))
  · refine Finset.sum_le_sum fun i _ => ?_
    exact ((gainBounds L hL μ j [] (-(i : ZMod L),g)).2.2 hg).1

lemma driftBounds : DriftBounds := by
  intro L _ hL μ _ j
  unfold excessDrift verticalRate interactionWidth
  rw [last_gain μ j L, mul_div_assoc, le_sub_iff_add_le', sub_le_iff_le_add',
    ← integral_mul_const, ← integral_mul_const,
    ← integral_add Integrable.of_finite Integrable.of_finite,
    ← integral_add Integrable.of_finite Integrable.of_finite]
  constructor
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro g
    by_cases hg : Cell.interacting g
    · simpa only [hg, ite_true, zero_add] using (interacting_last μ j hL hg).1
    · simp only [hg, ite_false, zero_mul, add_zero, vertical_last μ j hL hg, le_refl]
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro g
    by_cases hg : Cell.interacting g
    · simpa only [hg, ite_true, zero_add] using (interacting_last μ j hL hg).2
    · simp only [hg, ite_false, zero_mul, add_zero, vertical_last μ j hL hg, le_refl]

end TetrominoDeposition.LineVariance.B2

namespace TetrominoDeposition.LineVariance

/-- T:line-variance, unit B2. All four estimates for an arbitrary joint mark law. -/
theorem insertionBounds : InsertionBounds :=
  ⟨B2.jarBounds, B2.gainBounds, B2.verticalContribution, B2.driftBounds⟩

end TetrominoDeposition.LineVariance
