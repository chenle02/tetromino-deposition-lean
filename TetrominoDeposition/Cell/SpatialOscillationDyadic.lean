/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationBudget
public import TetrominoDeposition.Cell.SpatialOscillationSplit
public import TetrominoDeposition.Cell.SpatialOscillationReader
public import TetrominoDeposition.Cell.SpatialOscillationCost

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

lemma unit_cost (y : ℤ) :
    Cost P (fun ω => oscillation 1 y (X ω)^p) (budget K p * Real.sqrt (↑(1:ℕ)) ^ p) := by
  have ha := step_cost h hp y (m := 1) le_rfl
  have hb := step_cost h hp (y-1) (m := 1) le_rfl
  simp only [Nat.cast_one, sub_add_cancel, Real.sqrt_one, one_pow, mul_one] at ha hb ⊢
  refine (ha.add hb).of_le ((osc_ae h 1 y).pow_const p)
    (fun ω => pow_nonneg (osc_pos _ _ _) _) ?_ (budget_base K p)
  exact fun ω => max_power (osc_pos _ _ _) (abs_nonneg _) (abs_nonneg _) (osc_one y (X ω))

lemma double_cost {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ z, Cost P (fun ω => oscillation n z (X ω)^p) (budget K p * Real.sqrt n ^ p))
    (y : ℤ) :
    Cost P (fun ω => oscillation (2*n) y (X ω)^p)
      (budget K p * Real.sqrt (↑(2*n:ℕ)) ^ p) := by
  have ha := step_cost h hp y hn
  have hb := step_cost h hp (y-n) hn
  rw [sub_add_cancel] at hb
  have u := (ih (y+n)).scale (by positivity : (0:ℝ) ≤ (9/8:ℝ)^p)
  have v := (ih (y-n)).scale (by positivity : (0:ℝ) ≤ (9/8:ℝ)^p)
  have hc : (0:ℝ) ≤ 9^p := by positivity
  refine ((u.add (ha.scale hc)).add (v.add (hb.scale hc))).of_le
    ((osc_ae h (2*n) y).pow_const p) (fun ω => pow_nonneg (osc_pos _ _ _) _) ?_
    (budget_step K hp n)
  intro ω
  refine (max_power (osc_pos _ _ _) (add_nonneg (osc_pos _ _ _) (abs_nonneg _))
    (add_nonneg (osc_pos _ _ _) (abs_nonneg _)) (osc_split n y (X ω))).trans ?_
  exact add_le_add (sum_power (osc_pos _ _ _) (abs_nonneg _))
    (sum_power (osc_pos _ _ _) (abs_nonneg _))

lemma dyadic_cost (k : ℕ) (y : ℤ) :
    Cost P (fun ω => oscillation (2^k) y (X ω)^p)
      (budget K p * Real.sqrt (↑(2^k:ℕ)) ^ p) := by
  induction k generalizing y with
  | zero => simpa only [pow_zero] using unit_cost h hp y
  | succ k ih =>
    rw [pow_succ']
    exact double_cost h hp (by exact Nat.one_le_two_pow) ih y

end SpatialOscillation

end TetrominoDeposition.Cell
