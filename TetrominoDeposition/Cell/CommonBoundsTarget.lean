/-
Le Chen. The bounds before the strict drop, on one velocity, one scale and one
stationary law. Book, Chapter 15 (E:fixed-ratios of T:fixed-comparison) and Chapter 16
(E:tt-scales, E:tt-first-ratios).
-/
module

public import TetrominoDeposition.Cell.FixedTailsSupplyTarget
public import TetrominoDeposition.Cell.TwoProfilesTarget
public import TetrominoDeposition.Cell.PhysicalScaleRatioTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- The conclusion of `PhysicalScaleLowerRatio` for one scale: the lower
power ratio of E:fixed-ratios. It has no upper cap on the power a. -/
def LowerRatio (B : ℝ → ℝ) : Prop :=
  ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
    ∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t / s) ^ a ≤ B t / B s

/-- B14a. At one positive fraction, for one common velocity v, one inverse
scale B of v and one stationary law σ with mean current v(0), the five
early outputs hold together. The last one is proved here and is not assumed
in the others. The strict drop is not used. -/
def CommonBounds : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FlatSpatialMoments.{u} α → CenteredScores.{u} α →
  PhysicalAllowance.{u} α → FixedMeetLower.{u} α →
  ∀ v B : ℝ → ℝ, CommonVelocityOn.{u} α v → PhysicalScaleProps v B →
  ∀ σ : Measure (Profile ℝ), StationaryRoughness.{u} α (v 0) σ →
    FixedTests.{u} α B ∧ FixedTailBounds.{u} α v B ∧ TwoProfileBounds.{u} α B ∧
    ScaleShortfallInput.{u} α v B ∧ LowerRatio B

end TetrominoDeposition.Cell
