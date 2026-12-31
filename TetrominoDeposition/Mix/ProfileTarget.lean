/-
Le Chen. Statements only: L:mix-profile, with constants common to all
fractions 0 < α ≤ 1. The upper bounds are kept apart from the lower ones, since L:mix-a7 and
L:mix-comparison use the upper bounds and must not use the gain for sets of prices. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SetGainTarget
public import TetrominoDeposition.Mix.SpatialMomentsTarget
public import TetrominoDeposition.Mix.EarlyMomentsTarget
public import TetrominoDeposition.Cell.GaussianTarget
public import TetrominoDeposition.Ages.Stationary

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)

/-- E:mix-9, upper bound for f = G_r at every sticky age r ≥ 0: the q-th moment of the largest
increment from a deterministic site y within the distance m is at most O q m^(q/2). -/
def UniformFlatOscillation.{v} : Prop :=
  ∃ O : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : ℝ), 0 ≤ r →
    ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
      let osc := fun ω => Gaussian.oscillation m y (fun i => X.score 0 r 0 i ω)
      Integrable (fun ω => osc ω ^ q) X.law ∧ ∫ ω, osc ω ^ q ∂X.law ≤ O q * (m:ℝ) ^ ((q:ℝ) / 2)

/-- E:mix-9, upper bound for f = Π, with the invariance of Π and the mean gain. The profile is in
sticky units and pinned at zero. Its law ν is any flat limit; `Diagram.Invariant` contains the
centred stationary increments, the invariance after evolution on fresh clocks and pinning, and
the mean r g of the unpinned height, from which the S drift is removed. -/
def UniformProfileUpper.{v} : Prop :=
  ∃ O : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)),
    X.FlatLimit ν → X.Invariant ν ∧
      ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
        Integrable (fun P => Gaussian.oscillation m y P ^ q) ν ∧
        ∫ P, Gaussian.oscillation m y P ^ q ∂ν ≤ O q * (m:ℝ) ^ ((q:ℝ) / 2)

/-- The first assertion of L:mix-profile: half of the second moment of the increment X_m grows by
at least ξ/2 from m to m + 1, as long as m (1 + D)² ≤ a T, where D is the first absolute moment
of the flat score at the origin. -/
def UniformEnergyGain.{v} : Prop :=
  ∃ a ξ : ℝ, 0 < a ∧ 0 < ξ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), 2 ≤ T → ∀ m : ℕ, 1 ≤ m →
      (m:ℝ) * (1 + X.fluct T 0) ^ 2 ≤ a * T →
      Integrable (fun ω => priceGap X T m ω ^ 2) X.law ∧
      Integrable (fun ω => priceGap X T (m+1) ω ^ 2) X.law ∧
      ξ / 2 ≤ (∫ ω, priceGap X T (m+1) ω ^ 2 ∂X.law) / 2 - (∫ ω, priceGap X T m ω ^ 2 ∂X.law) / 2

/-- E:mix-9, lower bound: E |Π(m)| ≥ h √m at every distance m ≥ 1, the first bond included. -/
def UniformProfileLower.{v} : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)),
    X.FlatLimit ν → ∀ m : ℕ, 1 ≤ m →
      Integrable (fun P => |P m|) ν ∧ h * Real.sqrt m ≤ ∫ P, |P m| ∂ν

/-- The upper half of L:mix-profile, from the moments of the spatial increments alone. -/
def ProfileUpperSupply.{v} : Prop :=
  UniformSpatialMoments.{v} → UniformEarlyMoments.{v} →
    UniformFlatOscillation.{v} ∧ UniformProfileUpper.{v}

/-- The lower half of L:mix-profile. It alone uses the gain of L:mix-n-g02. -/
def ProfileLowerSupply.{v} : Prop :=
  UniformSetGain.{v} → UniformSpatialMoments.{v} →
    UniformEnergyGain.{v} ∧ UniformProfileLower.{v}

end TetrominoDeposition.Mix
