/-
Le Chen. Variation of a maximum of a nonincreasing and a nondecreasing part. Book, Chapter 15
(variation between the ends).
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace TetrominoDeposition.Cell.TwoProfiles

open Finset

/-- One step of the maximum moves by at most the drop of the
nonincreasing part plus the rise of the nondecreasing part. -/
lemma abs_max_step {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    |max a' b' - max a b| ≤ (a - a') + (b' - b) := by
  rw [abs_le]
  constructor
  · have h1 : max a b ≤ max a' b' + (a - a') + (b' - b) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [le_max_right a' b']
      · rw [max_eq_left h]; linarith [le_max_left a' b']
    linarith
  · have h2 : max a' b' ≤ max a b + (a - a') + (b' - b) := by
      rcases le_total a' b' with h | h
      · rw [max_eq_right h]; linarith [le_max_right a b]
      · rw [max_eq_left h]; linarith [le_max_left a b]
    linarith

/-- The excess over the score from one start: its part from starts on the
left is nonincreasing, its part from the right is nondecreasing, both are
nonnegative. Its variation is at most the two outer end values. -/
lemma variation_max_le {A B : ℕ → ℝ} (m : ℕ)
    (hA : ∀ i < m, A (i+1) ≤ A i) (hB : ∀ i < m, B i ≤ B (i+1))
    (hAm : 0 ≤ A m) (hB0 : 0 ≤ B 0) :
    ∑ i ∈ range m, |max (A (i+1)) (B (i+1)) - max (A i) (B i)| ≤ A 0 + B m := by
  have hs : ∑ i ∈ range m, |max (A (i+1)) (B (i+1)) - max (A i) (B i)| ≤
      ∑ i ∈ range m, ((A i - A (i+1)) + (B (i+1) - B i)) :=
    sum_le_sum fun i hi => abs_max_step (hA i (mem_range.mp hi)) (hB i (mem_range.mp hi))
  have hA' : ∑ i ∈ range m, (A i - A (i+1)) = A 0 - A m := by
    rw [sum_range_sub']
  have hB' : ∑ i ∈ range m, (B (i+1) - B i) = B m - B 0 := by
    rw [sum_range_sub]
  rw [sum_add_distrib, hA', hB'] at hs
  linarith

/-- The difference of two such excesses, shifted by a constant. -/
lemma variation_sub_le {A B A' B' : ℕ → ℝ} (m : ℕ) (k : ℝ)
    (hA : ∀ i < m, A (i+1) ≤ A i) (hB : ∀ i < m, B i ≤ B (i+1))
    (hA' : ∀ i < m, A' (i+1) ≤ A' i) (hB' : ∀ i < m, B' i ≤ B' (i+1))
    (hAm : 0 ≤ A m) (hB0 : 0 ≤ B 0) (hAm' : 0 ≤ A' m) (hB0' : 0 ≤ B' 0) :
    let U := fun i => max (A i) (B i) - max (A' i) (B' i) + k
    ∑ i ∈ range m, |U (i+1) - U i| ≤ A 0 + B m + (A' 0 + B' m) := by
  intro U
  have h1 := variation_max_le m hA hB hAm hB0
  have h2 := variation_max_le m hA' hB' hAm' hB0'
  have hs : ∑ i ∈ range m, |U (i+1) - U i| ≤
      ∑ i ∈ range m, (|max (A (i+1)) (B (i+1)) - max (A i) (B i)| +
        |max (A' (i+1)) (B' (i+1)) - max (A' i) (B' i)|) := by
    refine sum_le_sum fun i _ => ?_
    have he : U (i+1) - U i = (max (A (i+1)) (B (i+1)) - max (A i) (B i)) -
        (max (A' (i+1)) (B' (i+1)) - max (A' i) (B' i)) := by
      simp only [U]; ring
    rw [he]
    exact abs_sub _ _
  rw [sum_add_distrib] at hs
  linarith

end TetrominoDeposition.Cell.TwoProfiles
