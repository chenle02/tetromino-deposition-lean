/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.LatticeKernel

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

def AtPower (k : ℕ) (x : ℤ) : Prop :=
  HasSum (fun a : ℤ => curvature k a * remainderAt a x) ((x:ℝ)^k + x)

lemma forward_power {x : ℤ} (h : AtPower k x) (g : AtPower k (x-1)) :
    AtPower k (x+1) := by
  have hs := ((HasSum.add h h).sub g).add (hasSum_ite_eq x (curvature k x))
  unfold AtPower
  rw [show ((↑(x+1:ℤ) : ℝ)^k + ↑(x+1:ℤ)) =
    ((x:ℝ)^k+x+((x:ℝ)^k+x)-((↑(x-1:ℤ):ℝ)^k+↑(x-1:ℤ)))+curvature k x by
      unfold curvature; push_cast; ring]
  refine hs.congr_fun fun a => ?_
  simp only [Int.cast_add,Int.cast_sub,Int.cast_one]
  have he := congrArg (fun r : ℝ => curvature k a * r) (remainder_second x a)
  by_cases e : a = x
  · subst a
    simp only [ite_true] at he ⊢
    linarith
  · simp only [ite_eq_right e] at he ⊢
    linarith

lemma backward_power {x : ℤ} (h : AtPower k x) (g : AtPower k (x+1)) :
    AtPower k (x-1) := by
  have hs := ((HasSum.add h h).sub g).add (hasSum_ite_eq x (curvature k x))
  unfold AtPower
  rw [show ((↑(x-1:ℤ) : ℝ)^k + ↑(x-1:ℤ)) =
    ((x:ℝ)^k+x+((x:ℝ)^k+x)-((↑(x+1:ℤ):ℝ)^k+↑(x+1:ℤ)))+curvature k x by
      unfold curvature; push_cast; ring]
  refine hs.congr_fun fun a => ?_
  simp only [Int.cast_add,Int.cast_sub,Int.cast_one]
  have he := congrArg (fun r : ℝ => curvature k a * r) (remainder_second x a)
  by_cases e : a = x
  · subst a
    simp only [ite_true] at he ⊢
    linarith
  · simp only [ite_eq_right e] at he ⊢
    linarith

end Competition

end TetrominoDeposition.Cell
