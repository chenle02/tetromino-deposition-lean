/-
Le Chen. T:rate-classification, the fixed-count variance rate. Book, Chapter 7. Statement
only.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjectionTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

/-- The coefficient in E:rate-classification, before division by L². -/
def rateCoefficient (m : ℕ) (a : ℝ) : ℝ :=
  Real.exp (-20 * tau) * tau ^ (m - 1) * a ^ m / (312 * (m.factorial : ℝ))

/-- T:rate-classification. Exceptional support allows either contact rule
on the given rectangle and arbitrary mixtures of the two rules. -/
def RateClassification.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ],
    Admissible L μ → 0 < interactionMass μ →
      ∃ σ₂ : ℝ, 0 ≤ σ₂ ∧ HasVarianceRate.{u} L μ σ₂ ∧
        (σ₂ = 0 ↔ ExceptionalJar L μ) ∧
        (¬ ExceptionalJar L μ →
          1 / (L : ℝ) ^ 2 *
            (if L ≤ 9 then rateCoefficient 146 (LineVariance.leastMass μ)
             else rateCoefficient 44 (interactionMass μ / 38)) ≤ σ₂)

end TetrominoDeposition.FiniteRing
