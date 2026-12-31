/-
Le Chen. T:position, proved from Clause 1 of T:mix-order, with the exponent 1/2 + 1/6 as the
witness. This is not the book's route.
-/
module

public import TetrominoDeposition.FixedLine.PositionTarget
import TetrominoDeposition.Mix.MixOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.FixedLine

universe u

/-- For a ≤ 1 and t ≥ 1 the age function of the variance is at least 2^(-1/3) t^(2/3). -/
lemma age_power {a t : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ht : 1 ≤ t) :
    (2 : ℝ) ^ (-(1 / 3) : ℝ) * t ^ (1 / 2 + 1 / 6 : ℝ) ≤ t * (1 + a * t) ^ (-(1 / 3) : ℝ) := by
  have t0 : 0 < t := by linarith
  have p : 0 < 1 + a * t := by positivity
  have q : 1 + a * t ≤ 2 * t := by nlinarith
  have e : t ^ (1 / 2 + 1 / 6 : ℝ) = t * t ^ (-(1 / 3) : ℝ) := by
    rw [show (1 / 2 + 1 / 6 : ℝ) = 1 + -(1 / 3) by norm_num, Real.rpow_add t0, Real.rpow_one]
  calc (2 : ℝ) ^ (-(1 / 3) : ℝ) * t ^ (1 / 2 + 1 / 6 : ℝ) = t * (2 * t) ^ (-(1 / 3) : ℝ) := by
        rw [e, Real.mul_rpow two_pos.le t0.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p q (by norm_num)) t0.le

/-- **T:position**, at every universe. -/
theorem positionPower : PositionTarget.{u} := by
  obtain ⟨models, c, C, s₀, h₀, hc, -, -, -, one, -⟩ := Mix.mixOrder.{u}
  intro α hα
  refine ⟨(models α).1, fun S _ P _ N B hm => ((models α).2.2.1 S P N B hm).1,
    c * 2 ^ (-(1 / 3) : ℝ), 1 / 6, 1, by positivity, by norm_num, one_pos, ?_⟩
  intro S _ P _ N B hm H hH t ht X
  obtain ⟨m, lo, -⟩ := one α S P N B hm H hH t
  refine ⟨m, le_trans ?_ lo⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (age_power hα.le α.2.2 ht) hc.le

end TetrominoDeposition.FixedLine
