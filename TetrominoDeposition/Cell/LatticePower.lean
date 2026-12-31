/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.LatticeStep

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

lemma lattice_power (hk : Even k) (h2 : 2 ≤ k) (x : ℤ) : AtPower k x := by
  have h0 : AtPower k 0 := by
    simp only [AtPower,Int.cast_zero,remainder_zero,mul_zero,zero_pow (by omega : k ≠ 0),
      add_zero]
    exact hasSum_zero
  have hn : AtPower k (-1) := by
    simp only [AtPower,Int.cast_neg,Int.cast_one,remainder_neg_one,mul_zero,
      hk.neg_pow,one_pow,add_neg_cancel]
    exact hasSum_zero
  suffices h : AtPower k x ∧ AtPower k (x-1) from h.1
  induction x using Int.induction_on with
  | zero => exact ⟨h0,by simpa using hn⟩
  | succ i ih => exact ⟨forward_power ih.1 ih.2,by simpa using ih.1⟩
  | pred i ih => exact ⟨ih.2,backward_power ih.2 (by simpa using ih.1)⟩

end Competition

end TetrominoDeposition.Cell
