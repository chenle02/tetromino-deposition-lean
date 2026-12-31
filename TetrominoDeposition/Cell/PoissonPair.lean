module

public import TetrominoDeposition.Cell.HitLaw
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

instance pairLaw_probability (α : unitInterval) (r : Time) :
    IsProbabilityMeasure (pairLaw α r) := by unfold pairLaw; infer_instance

lemma fraction_le (α : unitInterval) : fraction α ≤ 1 := α.property.2

/-- A split count has product mass even for r = 0 or a zero fraction.
Only factorials appear as denominators. -/
lemma split_mass (α : unitInterval) (r : Time) (k l : ℕ) :
    poissonMeasure r {k+l} * binomial (k+l) α {k} = pairLaw α r {(k,l)} := by
  rw [pairLaw, ← singleton_prod_singleton, Measure.prod_prod]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simp only [ENNReal.toReal_mul, ← measureReal_def, poissonMeasure_real_singleton,
    binomial_real_singleton, NNReal.coe_mul, NNReal.coe_sub (fraction_le α),
    NNReal.coe_one, Nat.add_sub_cancel_left]
  have hc : (((k+l).choose k : ℕ) : ℝ) * k.factorial * l.factorial =
      ((k+l).factorial : ℝ) := by
    exact_mod_cast (show (k+l).choose k * k.factorial * l.factorial = (k+l).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l))
  have he : Real.exp (-(r : ℝ)) = Real.exp (-(α.val * (r : ℝ))) *
      Real.exp (-((1 - α.val) * (r : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp (n : ℕ) : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [he, pow_add, mul_pow, mul_pow]
  rw [show (fraction α : ℝ) = α.val by rfl]
  field_simp
  rw [← hc]
  ring

end TetrominoDeposition.Cell
