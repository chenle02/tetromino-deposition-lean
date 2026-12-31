/-
Le Chen. Choosing a small crossing probability and a large restart box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ShiftBox
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

def crossCost (δ : ℝ) (N : ℕ) : ℝ :=
  4 * (4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ)

lemma crossCost_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) : 0 ≤ crossCost δ N := by
  unfold crossCost
  positivity

lemma crossCost_le {δ : ℝ} {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hδN : 1 ≤ δ*N) :
    crossCost δ N ≤ 72 * δ := by
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hN
  have h₁ : 4*((N:ℝ)+1)/(N:ℝ)^2 ≤ 8*δ := by
    rw [div_le_iff₀ (pow_pos hp _)]
    linarith only [hN, mul_le_mul_of_nonneg_right hδN hp.le]
  have h₂ : 4/(N:ℝ) ≤ 4*δ := by
    rw [div_le_iff₀ hp]
    linarith only [hδN]
  unfold crossCost
  linarith only [h₁, h₂]

/-- First fix the quantile level from the series bound, then enlarge N. -/
lemma crossBudget {C : ℝ} (hC : 0 < C) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∃ N : ℕ, 10 ≤ N ∧ 9*δ < 1 ∧ 65/δ ≤ N ∧
      crossCost δ N * Real.exp 7 * C ≤ 1 := by
  let A := Real.exp 7 * C
  have hA : 0 < A := mul_pos (Real.exp_pos _) hC
  let δ := (72 * (1+A))⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have he : δ * (72 * (1+A)) = 1 := inv_mul_cancel₀ (by positivity)
  have hd : 9*δ < 1 := by linarith only [he, hδ, mul_pos hδ hA]
  obtain ⟨N, hn⟩ := exists_nat_ge (max 10 (65/δ))
  have hx : 10 ≤ (N:ℝ) := (le_max_left _ _).trans hn
  have hy : 65/δ ≤ (N:ℝ) := (le_max_right _ _).trans hn
  have hz : 1 ≤ δ*N := by linarith only [(div_le_iff₀ hδ).mp hy]
  refine ⟨δ, ⟨hδ, by linarith only [hd, hδ]⟩, N, by exact_mod_cast hx, hd, hy, ?_⟩
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_right (crossCost_le (by linarith only [hx]) hz) hA.le).trans
  linarith only [he, hδ]

end TetrominoDeposition.Ages.Diagram
