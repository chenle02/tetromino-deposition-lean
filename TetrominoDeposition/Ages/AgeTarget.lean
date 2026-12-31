/-
Le Chen. Conditional age and horizon statements for the fixed-fraction line. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.ScoreInput
public import TetrominoDeposition.Ages.Stationary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

universe v

/-- Uniform over realizations of the same positive fraction. -/
def AtFraction (α : unitInterval)
    (P : ∀ {Ω : Type v} [MeasurableSpace Ω], Diagram Ω → Prop) : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω), X.α = α → P X

def TestInput (α : unitInterval) (a : ℝ) : Prop :=
  LineInput.{v} ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    AtFraction.{v} α fun X => X.KernelInput ∧ X.Quantiles a ∧ X.ScoreBounds a c C

def AgeInput (α : unitInterval) (a γ : ℝ) : Prop :=
  TestInput.{v} α a ∧ ∃ C J : ℝ, 0 < C ∧ 0 < J ∧
    AtFraction.{v} α fun X => X.NoiseInput J ∧ X.SpeedInput a γ C ∧ X.GradientInput a C

def FlatInput (α : unitInterval) : Prop :=
  ∃ c t₀ : ℝ, 0 < c ∧ 1 ≤ t₀ ∧
    AtFraction.{v} α fun X => X.StationaryInput ∧ X.InitialGrowth c t₀

/-- Conditional test at arbitrary duration, increment and allowance. -/
def ConditionalPathTest : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ a ∈ Ioc (0 : ℝ) (1/4),
    TestInput.{v} α a →
    ∃ η A c C : ℝ, η ∈ Ioo (0 : ℝ) 1 ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧
      AtFraction.{v} α fun X => X.PathTest a η A c C

def AllHorizons (α : unitInterval) (a cap : ℝ) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) (1/4), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    AtFraction.{v} α fun X => X.Horizons a θ cap c C

def FlatResults (α : unitInterval) (a γ cap : ℝ) : Prop :=
  ∃ ζ A ξ q P c C : ℝ, 0 < ζ ∧ 1 < A ∧ 0 < ξ ∧ 1 < q ∧ 1 ≤ P ∧ 0 < c ∧ 0 < C ∧
    AtFraction.{v} α fun X =>
      X.FlatRatios cap ζ A c C ∧ X.StationaryBounds cap c C ∧
      X.SpeedGap cap ξ q c C ∧ X.PhysicalBounds a γ C ∧ X.Secants P c

/-- Conditional age and horizon estimates for a fixed positive fraction.
The cap is chosen before the exponent. Only the last group uses a flat
stationary limit and initial growth. No inverse-scale comparison is assumed. -/
def ConditionalAges : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ a ∈ Ioc (0 : ℝ) (1/4),
  ∀ γ : ℝ, 0 < γ → AgeInput.{v} α a γ →
    ∃ cap ∈ Ioo (0 : ℝ) a, AllHorizons.{v} α a cap ∧
      (FlatInput.{v} α → FlatResults.{v} α a γ cap)

end TetrominoDeposition.Ages
