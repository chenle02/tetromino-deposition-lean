/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.EffectChange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma trim_residual (hb : 0 ≤ B) (x y : ℝ) :
    let r := x-trimScore B x
    r^2+2*(r*y) ≤ 2*(r*x)+(if B < |y| then y^2 else 0) := by
  intro r
  have he : r*x = r^2+B*|r| := by
    rcases le_total x (-B) with h|h
    · have e : r = x- -B := by
        unfold r trimScore
        rw [max_eq_left h,min_eq_right (by linarith)]
      rw [abs_of_nonpos (show r ≤ 0 by linarith),e]
      ring
    rcases le_total x B with h'|h'
    · have e : r = 0 := by
        simp [r,trimScore,max_eq_right h,min_eq_right h']
      simp [e]
    have e : r = x-B := by
      unfold r trimScore
      rw [max_eq_right h,min_eq_left h']
    rw [abs_of_nonneg (show 0 ≤ r by linarith),e]
    ring
  rw [he]
  split
  · linarith only [sq_nonneg (r-y),mul_nonneg hb (abs_nonneg r)]
  next h =>
    have e : r*y ≤ |r| * B := le_trans (le_abs_self (r*y)) (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (abs_nonneg r))
    linarith only [e,sq_nonneg r]

end Chord

end TetrominoDeposition.Cell
