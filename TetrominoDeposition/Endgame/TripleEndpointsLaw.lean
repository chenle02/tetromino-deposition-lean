/-
Le Chen. Laws of the two walk endpoints, including intervals of length zero. Book, Chapter 16.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TetrominoDeposition.Endgame.TripleEndpointsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Endpoint

open Graphical

variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {D : ℝ≥0}

/-- The independent increment law also determines the empty sum. -/
lemma sum_law {Y : ℕ → Profile ℝ → ℝ} (hi : iIndepFun Y ν)
    (hy : ∀ i, HasLaw (Y i) (gaussianReal 0 D) ν) (k : ℕ) :
    HasLaw (∑ i ∈ Finset.range k, Y i) (gaussianReal 0 (k * D)) ν := by
  induction k with
  | zero =>
    refine ⟨by rw [Finset.range_zero, Finset.sum_empty]; exact aemeasurable_const, ?_⟩
    simp [gaussianReal_zero_var, Pi.zero_def, Measure.map_const]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := hi.indepFun_sum_range_succ₀ (fun i => (hy i).aemeasurable) k
    refine ⟨ih.aemeasurable.add (hy k).aemeasurable, ?_⟩
    simpa only [Nat.cast_succ, add_mul, one_mul, zero_add] using
      gaussianReal_add_gaussianReal_of_indepFun h ih (hy k)

/-- Start at any integer so the same forward sum works on both sides of zero. -/
lemma interval (hw : Gaussian.Walk ν D) (a : ℤ) (k : ℕ) :
    HasLaw (fun X : Profile ℝ => X (a + k) - X a) (gaussianReal 0 (k * D)) ν := by
  have h : Function.Injective (fun i : ℕ => a + (i : ℤ)) := by
    intro i j hij
    exact_mod_cast add_left_cancel hij
  have hsum := sum_law (hw.2.1.precomp h) (fun i => hw.2.2 (a + i)) k
  refine hsum.congr (Eventually.of_forall fun X => ?_)
  simp only [Finset.sum_apply]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using
    (Finset.sum_range_sub (fun i : ℕ => X (a + i)) k).symm

/-- The left endpoint reverses the sign of the forward increment. -/
lemma both (hw : Gaussian.Walk ν D) (k : ℕ) :
    HasLaw (fun X : Profile ℝ => X k) (gaussianReal 0 (k * D)) ν ∧
    HasLaw (fun X : Profile ℝ => X (-(k : ℤ))) (gaussianReal 0 (k * D)) ν := by
  constructor
  · apply (interval hw 0 k).congr
    filter_upwards [hw.1] with X hX
    simp [hX]
  · have h := gaussianReal_neg (interval hw (-(k : ℤ)) k)
    rw [neg_zero] at h
    apply h.congr
    filter_upwards [hw.1] with X hX
    simp [hX]

end TetrominoDeposition.Endgame.Triple.Endpoint
