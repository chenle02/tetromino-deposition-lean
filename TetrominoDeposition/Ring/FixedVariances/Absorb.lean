/-
Le Chen. Absorb the count error into the lower variance bound. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedVariances.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.FixedVariances

open Crossover

lemma absorb {A c C : ℝ} (hA : 0 < A) (hc : 0 < c) (hC : c ≤ C) :
    ∃ ε k K : ℝ, 0 < ε ∧ 0 < k ∧ k ≤ K ∧ ∀ d r X Y : ℝ, 0 < d → r ≤ ε*d →
      bounds c C X (d^2) → Y ≤ 2*X →
      c * Real.sqrt c * d / C^2 - 2*A*r ≤ Real.sqrt Y → 0 ≤ Y → bounds k K Y (d^2) := by
  have hCp := hc.trans_le hC
  let a := c * Real.sqrt c / C^2
  have ha : 0 < a := div_pos (mul_pos hc (Real.sqrt_pos.mpr hc)) (pow_pos hCp 2)
  refine ⟨a / 2 / (2*A), (a/2)^2, max ((a/2)^2) (2*C), by positivity,
    by positivity, le_max_left _ _, ?_⟩
  intro d r X Y hd hr hX hY hs hy
  have herr : 2*A*r ≤ a/2*d := by
    calc
      _ ≤ 2*A*(a/2/(2*A)*d) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hlo : a/2*d ≤ Real.sqrt Y := by
    calc
      _ ≤ a*d - 2*A*r := by linarith only [herr]
      _ = c * Real.sqrt c * d / C^2 - 2*A*r := by unfold a; ring
      _ ≤ _ := hs
  constructor
  · rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hlo 2).trans_eq (Real.sq_sqrt hy)
  · calc
      Y ≤ 2*X := hY
      _ ≤ 2*(C*d^2) := mul_le_mul_of_nonneg_left hX.2 (by norm_num)
      _ = 2*C*d^2 := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end TetrominoDeposition.Ring.FixedVariances
