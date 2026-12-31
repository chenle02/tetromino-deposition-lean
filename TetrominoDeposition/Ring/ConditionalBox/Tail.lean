/-
Le Chen. Exponential cost of all spatial and temporal cells at a level. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Cover
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

lemma log_parameter {u D : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ D) : 1 ≤ u + Real.log (2+D) :=
  hu.trans (le_add_of_nonneg_right (Real.log_nonneg (by linarith)))

lemma test_parameter {U H : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) (j : ℕ) :
    1 ≤ H * (U + (j:ℝ)) :=
  one_le_mul_of_one_le_of_one_le hH (hU.trans (le_add_of_nonneg_right (by positivity)))

private lemma exp_decay {D u c H : ℝ} (hd : 1 ≤ D) (hu : 1 ≤ u)
    (hc : 8 ≤ c*H) (j : ℕ) :
    Real.exp (-(c * (H * (u + Real.log (2+D) + (j:ℝ))))) ≤
      Real.exp (-u) * (2+D)⁻¹ * (1 / (8:ℝ))^j := by
  have hU := log_parameter hu hd
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  have hx := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ u + Real.log (2+D) + (j:ℝ) by positivity)
  have h8 : (1/(8:ℝ)) = Real.exp (-Real.log 8) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hD : (2+D)⁻¹ = Real.exp (-Real.log (2+D)) := by
    rw [Real.exp_neg,Real.exp_log (by positivity)]
  rw [h8,hD,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hU,hx,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) j),
    Nat.cast_nonneg (α:=ℝ) j]

lemma level_charge {D u A c H : ℝ} (hd : 1 ≤ D) (hu : 1 ≤ u) (hA : 0 < A)
    (hc : 8 ≤ c*H) (j : ℕ) :
    (2:ℝ)^j * ((binCount D j : ℝ) *
      (A * Real.exp (-(c * (H * (u + Real.log (2+D) + (j:ℝ))))))) ≤
    2*A * Real.exp (-u) * (1 / (2:ℝ))^j := by
  have hD : 0 < 2 + D := by positivity
  calc
    _ ≤ (2:ℝ)^j * (2*(2+D)*2^j * (A *
        (Real.exp (-u) * (2+D)⁻¹ * (1 / (8:ℝ))^j))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (binCount_le hd j)
        (mul_le_mul_of_nonneg_left (exp_decay hd hu hc j) hA.le)
        (by positivity) (by positivity)) (by positivity)
    _ = 2*A * Real.exp (-u) * ((2+D)*(2+D)⁻¹) *
        ((2 * 2 * (1/8) : ℝ)^j) := by rw [mul_pow,mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hD.ne', mul_one]; norm_num

lemma charge_sum {A : ℝ} (hA : 0 < A) (u : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), 2*A * Real.exp (-u) * (1 / (2:ℝ))^j) ≤
      4*A * Real.exp (-u) := by
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le (k+1))
    (show 0 ≤ 2*A*Real.exp (-u) by positivity)).trans_eq (by ring)

end TetrominoDeposition.Ring.Box
