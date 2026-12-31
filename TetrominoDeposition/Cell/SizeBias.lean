module

public import TetrominoDeposition.Cell.InsertTarget
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

lemma size_mass (r : Time) (k : ℕ) :
    (↑(k+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {k+1} = (r : ℝ≥0∞) * poissonMeasure r {k} := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    ← measureReal_def, poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  field_simp

/-- Weighting by the number of choices shifts the Poisson count by one.
This also covers an unbounded nonnegative test and a zero rate. -/
lemma size_shift (r : Time) (f : ℕ → ℝ≥0∞) :
    (∫⁻ n, n * f n ∂poissonMeasure r) =
      (r : ℝ≥0∞) * ∫⁻ n, f (n+1) ∂poissonMeasure r := by
  simp only [lintegral_countable']
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero,zero_mul,zero_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_right_comm, size_mass]
  ac_rfl

end TetrominoDeposition.Cell
