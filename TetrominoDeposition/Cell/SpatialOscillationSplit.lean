/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

lemma inside {n : ℕ} {x y : ℤ} (X : Profile ℝ) (hl : y - n ≤ x) (hr : x ≤ y + n) :
    |X x - X y| ≤ oscillation n y X := by
  have hm : x - y ∈ radius n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hi := Finset.le_sup' (fun i => |X (y+i) - X y|) hm
  rw [show y + (x-y) = x by omega] at hi
  exact hi

lemma osc_pos (n : ℕ) (y : ℤ) (X : Profile ℝ) : 0 ≤ oscillation n y X :=
  (abs_nonneg (X y - X y)).trans (inside X (by omega) (by omega))

lemma osc_le {n m : ℕ} (h : n ≤ m) (y : ℤ) (X : Profile ℝ) :
    oscillation n y X ≤ oscillation m y X := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
  exact inside X (by omega) (by omega)

lemma osc_one (y : ℤ) (X : Profile ℝ) :
    oscillation 1 y X ≤ max |X (y+1) - X y| |X y - X (y-1)| := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl
  · rw [← sub_eq_add_neg, abs_sub_comm]
    exact le_max_right _ _
  · simpa only [add_zero, sub_self, abs_zero] using
      (abs_nonneg (X (y+1) - X y)).trans (le_max_left _ |X y - X (y-1)|)
  · exact le_max_left _ _

lemma osc_split (n : ℕ) (y : ℤ) (X : Profile ℝ) :
    oscillation (2*n) y X ≤ max
      (oscillation n (y+n) X + |X (y+n) - X y|)
      (oscillation n (y-n) X + |X y - X (y-n)|) := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
  rcases le_total 0 i with hi | hi
  · apply le_max_of_le_left
    exact (abs_sub_le _ (X (y+n)) _).trans
      (add_le_add (inside X (by omega) (by omega)) le_rfl)
  · apply le_max_of_le_right
    refine (abs_sub_le _ (X (y-n)) _).trans ?_
    rw [abs_sub_comm (X (y-n)) (X y)]
    exact add_le_add (inside X (by omega) (by omega)) le_rfl

end SpatialOscillation

end TetrominoDeposition.Cell
