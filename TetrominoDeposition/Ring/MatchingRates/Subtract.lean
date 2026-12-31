/-
Le Chen. The count contribution at the matching scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.MatchingRates.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.MatchingRates

open Crossover

variable {l T A γ c C σ₂ : ℝ}

/-- The count costs at most half the lower factor after dividing by l. -/
lemma count_small (hl : 0 < l) (hT : 0 < T) (hc : 0 < c) (hA : 0 < A)
    (hv : 1 ≤ l * γ ∧ l * γ ≤ A)
    (he : Real.sqrt T / l ≤ Real.sqrt (c/2) / A) :
    γ^2 ≤ c/2 * (1 / T) := by
  have hg := nonneg_of_mul_nonneg_right (zero_le_one.trans hv.1) hl
  have h : γ * Real.sqrt T ≤ Real.sqrt (c/2) := calc
    _ = Real.sqrt T / l * (l * γ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hl.ne', mul_comm]
    _ ≤ Real.sqrt T / l * A := mul_le_mul_of_nonneg_left hv.2 (by positivity)
    _ ≤ _ := (le_div_iff₀ hA).mp he
  have hs := pow_le_pow_left₀ (mul_nonneg hg (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt (by positivity)] at hs
  rw [← mul_div_assoc, mul_one]
  exact (le_div_iff₀ hT).mpr hs

/-- Keep one pair of factors for the two clocks. -/
lemma subtract (hl : 0 < l) (hT : 0 < T) (hc : 0 < c)
    (hp : bounds c C (l * (σ₂ + γ^2)) (l / T))
    (hg : γ^2 ≤ c/2 * (1 / T)) :
    bounds (c/2) C (l * (σ₂ + γ^2)) (l / T) ∧ bounds (c/2) C σ₂ (1 / T) := by
  have eq (a : ℝ) : a * (l / T) = l * (a * (1 / T)) := by ring
  obtain ⟨lo, hi⟩ := hp
  refine ⟨⟨(mul_le_mul_of_nonneg_right (half_le_self hc.le) (div_pos hl hT).le).trans lo, hi⟩,
    ?_, ?_⟩
  · rw [eq, mul_le_mul_iff_right₀ hl] at lo
    linarith only [lo, hg]
  · rw [eq, mul_le_mul_iff_right₀ hl] at hi
    exact (le_add_of_nonneg_right (sq_nonneg γ)).trans hi

end TetrominoDeposition.Ring.MatchingRates
