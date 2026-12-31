/-
Le Chen. The units of the proof of T:power-velocity, as statements. They are not clauses of
the book. Each can be proved without the others. The closing theorem reads them by name. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocityTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.PowerVelocity

universe u

/-- Unit 1. The gap estimate at every positive fraction, on every band [-R,R] with R ≤ R₀. The
constants are chosen before the fraction. The clause c ≤ R C keeps the step h at most R. -/
def PositiveGap : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ∈ Ioc 0 R₀, ∀ θ ∈ Ioo (0:ℝ) (1/4),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ c ≤ R * C ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → AgeGapAt.{u} α R θ c C

/-- Unit 3. One band for the speeds at all fractions, zero included. -/
def CommonBand : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (α : unitInterval) (g : ℝ → ℝ), ScoreSpeed.{u} α g → StrictBand g R₀

/-- Unit 4a. The measure exists on every strict band. -/
def MeasureExists : Prop :=
  ∀ (g : ℝ → ℝ) (R : ℝ), 0 < R → StrictBand g R → ∃ μ, VelocityMeasure g R μ

/-- Unit 4b. The set of velocities of S is no longer than the mass of S. S need not be
measurable. -/
def ImageBound : Prop :=
  ∀ (g : ℝ → ℝ) (R : ℝ) (μ : Measure ℝ), 0 < R → StrictBand g R → VelocityMeasure g R μ →
    ∀ S ⊆ Icc (-R) R, volume (deriv g '' S) ≤ μ S

/-- Unit 4c. The covering: if the gap with step r is at most b at each point of S, then S has
mass at most 20 R b / r². -/
def CoverBound : Prop :=
  ∀ (g : ℝ → ℝ) (R : ℝ) (μ : Measure ℝ), 0 < R → StrictBand g R → VelocityMeasure g R μ →
    ∀ S ⊆ Icc (-R) R, ∀ r b : ℝ, 0 < r → r ≤ R → 0 ≤ b →
      (∀ v ∈ S, (g (v + r) + g (v - r)) / 2 - g v ≤ b) →
        μ S ≤ ENNReal.ofReal (20 * R * b / r ^ 2)

/-- Unit 5a. The moments of the score exist at every fraction. The square of the mean absolute
deviation is at most the variance, which grows at most linearly on a band. -/
def SpreadSupply : Prop :=
  (∀ α : unitInterval, ∃ D V, ScoreSpread.{u} α D V) ∧
  ∃ U : ℝ, 0 < U ∧ ∀ (α : unitInterval) (D V : ℝ≥0 → ℝ → ℝ), ScoreSpread.{u} α D V →
    (∀ s v, 0 ≤ D s v ∧ D s v ^ 2 ≤ V s v) ∧
    ∀ v : ℝ, |v| ≤ U → ∃ K : ℝ, ∀ s : ℝ≥0, 1 ≤ s → V s v ≤ K * s

end TetrominoDeposition.Mix.PowerVelocity
