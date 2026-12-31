/-
Le Chen. Fixed inverse scale and common speed at fixed positive fraction. Book, Chapters 15
and 16.
-/
module

public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- v is the velocity on every marked space at fraction α in universe u. -/
def CommonVelocityOn (α : unitInterval) (v : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    velocity P N (marks ∘ M) = v

/-- The speed gain κ(x) = v x - v 0 is strictly positive for every x > 0.
Named input, to be supplied later from strict convexity of the speed near zero. -/
def StrictSpeedGain (v : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < kappa v x

/-- Elementary properties of the inverse scale B for the velocity v:
positivity, continuity and monotonicity on (0, ∞), divergence, the inverse
equation at every positive time, and the upper square-root ratio at all ages. -/
def PhysicalScaleProps (v B : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < B t) ∧
  ContinuousOn B (Ioi 0) ∧
  MonotoneOn B (Ioi 0) ∧
  Tendsto B atTop atTop ∧
  (∀ t, 0 < t → t * kappa v (1 / B t) = B t) ∧
  (∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))

/-- For every positive fraction and every common velocity with strict speed
gain away from zero, an inverse scale with the elementary properties exists.
The later stages add the lower power ratio, the strict late ratio and assemble
Scales.Physical v without using them in this early stage. -/
def PhysicalScale : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ v : ℝ → ℝ,
    CommonVelocityOn.{u} α v → StrictSpeedGain v →
    ∃ B : ℝ → ℝ, PhysicalScaleProps v B

end TetrominoDeposition.Cell
