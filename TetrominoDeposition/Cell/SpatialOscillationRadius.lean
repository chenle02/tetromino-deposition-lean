/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationDyadic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Profile ℝ} {K : ℕ → ℝ} {p : ℕ}

variable (h : SpatialMoments P X K) (hp : 4 ≤ p)
include h hp

lemma radius_cost (n : ℕ) (hn : 1 ≤ n) (y : ℤ) :
    Cost P (fun ω => oscillation n y (X ω)^p)
      (budget K p * Real.sqrt 2 ^ p * Real.sqrt n ^ p) := by
  let k := (Nat.log 2 n).succ
  have hlo : n ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hhi : 2^k ≤ 2*n := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  refine (dyadic_cost h hp k y).of_le ((osc_ae h n y).pow_const p)
    (fun ω => pow_nonneg (osc_pos _ _ _) _)
    (fun ω => pow_le_pow_left₀ (osc_pos _ _ _) (osc_le hlo _ _) _) ?_
  rw [mul_assoc, ← mul_pow, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (budget_pos K p).le
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact_mod_cast hhi

end SpatialOscillation

end TetrominoDeposition.Cell
