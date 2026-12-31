/-
Le Chen. T:line-variance, the theorem on the line for every jar, and its three conclusions.
Book, Chapter 1. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.LineModelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical

/-- The height at the origin has a finite second moment, so the variance below is the true one. (The
real `variance` of Mathlib is zero when the second moment is infinite.) -/
def FiniteSecondMoment.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      MemLp (fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ)) 2 P

/-- (a) The logarithmic lower bound, E:line-variance. -/
def LogarithmicLower.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      Real.log (1 + t) / 146 ≤ lineVariance P N B t

/-- (b) The linear upper bound, E:line-variance. -/
def LinearUpper.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      lineVariance P N B t ≤ 240000 * (t : ℝ)

/-- (c) The lower bound for every jar, E:every-jar. The constant comes before the mark law. -/
def EveryJarLower.{u} : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      c * √(leastMass μ) *
        ((t : ℝ) / (√(1 + t) * Real.log (2 + t) ^ ((logPower μ : ℝ) / 2))) ≤ lineVariance P N B t

/-- T:line-variance, with the finite second moment stated first. -/
def HeightVarianceOnLine.{u} : Prop :=
  FiniteSecondMoment.{u} ∧ LogarithmicLower.{u} ∧ LinearUpper.{u} ∧ EveryJarLower.{u}

end TetrominoDeposition.LineVariance
