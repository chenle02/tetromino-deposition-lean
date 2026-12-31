/-
Le Chen. Rate change, the one-variable facts: tilting a Poisson law by (1 + lam)^c e^(−lam r)
multiplies its rate by 1 + lam, and the sum of two independent Poisson variables read as an
iterated integral. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RateChangeTarget
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Nat

namespace TetrominoDeposition.Cell.Extra

open Graphical

/-- The factor of the density carried by one cell: n boxes cover the cell,
the cell has weighted length r, and c launches fall in it. -/
def weight (lam r : Time) (n c : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (lam : ℝ)) ^ (n * c) * Real.exp (-((lam : ℝ) * (n * r))))

lemma weight_zero (lam r : Time) (c : ℕ) : weight lam r 0 c = 1 := by
  simp [weight]

/-- One cell, pointwise: the tilted Poisson weight is the Poisson weight at
the new rate. The cell is covered at most once, or it is empty. -/
lemma tilt_point (lam r : Time) (n : ℕ) (h : n ≤ 1 ∨ r = 0) (c : ℕ) :
    weight lam r n c * poissonMeasure r {c} = poissonMeasure (r + lam * (n * r)) {c} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton, weight,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have key : ((1 + (lam : ℝ)) ^ n) ^ c * (r : ℝ) ^ c = ((r : ℝ) + lam * (n * r)) ^ c := by
    rcases h with h | h
    · rw [← mul_pow]
      congr 1
      (interval_cases n <;> simp); ring
    · subst h
      cases c <;> simp
  push_cast
  rw [pow_mul, ← key, show -((r : ℝ) + lam * (n * r)) = -((lam : ℝ) * (n * r)) + -r by ring,
    Real.exp_add]
  ring

lemma tilt (lam r : Time) (n : ℕ) (h : n ≤ 1 ∨ r = 0) (A : Set ℕ) :
    ∫⁻ c, weight lam r n c * A.indicator 1 c ∂(poissonMeasure r) =
      poissonMeasure (r + lam * (n * r)) A := by
  rw [lintegral_countable', ← Measure.tsum_indicator_apply_singleton _ A .of_discrete]
  refine tsum_congr fun c => ?_
  by_cases hc : c ∈ A
  · simp [hc, tilt_point lam r n h c]
  · simp [hc]

/-- The law of a sum of two independent Poisson variables, as an iterated
integral. -/
lemma poisson_add (r r' : Time) (A : Set ℕ) :
    ∫⁻ w, poissonMeasure r' {v | w + v ∈ A} ∂(poissonMeasure r) = poissonMeasure (r + r') A := by
  rw [← poissonMeasure_conv_poissonMeasure, Measure.conv,
    Measure.map_apply (by fun_prop) .of_discrete, Measure.prod_apply .of_discrete]
  rfl

end TetrominoDeposition.Cell.Extra
