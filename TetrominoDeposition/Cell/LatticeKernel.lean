/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {y : ℤ} {t : Time} {B : Bits} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- On the negative price half-line subtract the affine part. -/
def remainderAt (a : ℤ) (x : ℝ) : ℝ :=
  max (x-a) 0 - max (-(a:ℝ)) 0 - (if a < 0 then x else 0)

lemma remainder_nonneg (a : ℤ) (x : ℝ) : 0 ≤ remainderAt a x := by
  unfold remainderAt
  split
  next ha =>
    rw [max_eq_left (show 0 ≤ -(a:ℝ) from neg_nonneg.mpr (by exact_mod_cast ha.le))]
    linarith [le_max_left (x-(a:ℝ)) 0]
  next ha =>
    rw [max_eq_right (show -(a:ℝ) ≤ 0 from neg_nonpos.mpr (by exact_mod_cast le_of_not_gt ha))]
    simpa only [sub_zero] using le_max_right (x-(a:ℝ)) 0

lemma remainder_zero (a : ℤ) : remainderAt a 0 = 0 := by
  simp [remainderAt]

lemma remainder_neg_one (a : ℤ) : remainderAt a (-1) = 0 := by
  unfold remainderAt
  split
  next ha =>
    have h : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    rw [max_eq_left (show 0 ≤ -1-(a:ℝ) by linarith),
        max_eq_left (show 0 ≤ -(a:ℝ) by linarith)]
    ring
  next ha =>
    have h : 0 ≤ (a:ℝ) := by exact_mod_cast (le_of_not_gt ha)
    rw [max_eq_right (show -1-(a:ℝ) ≤ 0 by linarith),
        max_eq_right (neg_nonpos.mpr h)]
    ring

lemma remainder_second (x a : ℤ) :
    remainderAt a (x+1) - 2*remainderAt a x + remainderAt a (x-1) =
      if a = x then 1 else 0 := by
  unfold remainderAt
  rcases lt_trichotomy a x with h|hx|h
  · have hl : (a:ℝ) ≤ (x:ℝ)-1 := by exact_mod_cast (show a ≤ x-1 by omega)
    rw [ite_eq_right h.ne,max_eq_left (show 0 ≤ (x:ℝ)+1-a by linarith),
      max_eq_left (show 0 ≤ (x:ℝ)-a by linarith),
      max_eq_left (show 0 ≤ (x:ℝ)-1-a by linarith)]
    split <;> ring
  · subst x
    rw [ite_eq_left rfl,max_eq_left (show 0 ≤ (a:ℝ)+1-a by linarith),
      max_eq_right (show (a:ℝ)-a ≤ 0 by linarith),
      max_eq_right (show (a:ℝ)-1-a ≤ 0 by linarith)]
    split <;> ring
  · have hl : (x:ℝ)+1 ≤ a := by exact_mod_cast (show x+1 ≤ a by omega)
    rw [ite_eq_right h.ne',max_eq_right (show (x:ℝ)+1-a ≤ 0 by linarith),
      max_eq_right (show (x:ℝ)-a ≤ 0 by linarith),
      max_eq_right (show (x:ℝ)-1-a ≤ 0 by linarith)]
    split <;> ring

end Competition

end TetrominoDeposition.Cell
