/-
Le Chen. The stationary profile as the input of the Gaussian comparison. Book, Chapter 16
(E:tt-osc).
-/
module

public import TetrominoDeposition.Cell.TwoProfilesTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical Cell Endgame

universe u

/-- E:tt-osc for flat data at every age from one. The constant precedes the
clock space, the age, the radius and the center. -/
def FlatOscillation (α : unitInterval) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        Moment P (fun ω => oscillation n y
          (fun i => scoreFromZero N (marks ∘ M) .output 0 i t ω)) q C (Real.sqrt n)

/-- G01. The stationary law σ of F16 satisfies `ProfileInput` and has all
moments of the oscillation. The same oscillation bound for flat data follows
from F01, and for a walk it needs no input. -/
def ProfileSupply : Prop :=
  (∀ (α : unitInterval) (v₀ : ℝ) (σ : Law), StationaryRoughness.{u} α v₀ σ →
    ProfileInput σ ∧ Oscillation σ) ∧
  (∀ α : unitInterval, FlatSpatialMoments.{u} α → FlatOscillation.{u} α) ∧
  (∀ (D : ℝ≥0) (ν : Law) [IsProbabilityMeasure ν], Walk ν D → Oscillation ν)

end TetrominoDeposition.Gaussian
