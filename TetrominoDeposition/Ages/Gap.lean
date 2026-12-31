/-
Le Chen. Flat horizon ratios, power gap, physical derivative bounds and separated slopes.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Scales
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Across distinct horizons only for the flat start and θ = 1/8.
Exact monotonicity of the slope requires a sufficiently large ratio. -/
def FlatRatios (cap ζ A c C : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ T : ℝ, t ≤ T →
    let R := T/t
    let B := X.envelope 0 (1/8)
    let h := X.slope 0 (1/8) cap
    let w := X.width 0 (1/8) cap
    R^((1:ℝ)/8) ≤ B T/B t ∧ B T/B t ≤ C * R^(1-ζ) ∧
    c * R^((1:ℝ)/8) ≤ w T/w t ∧ w T/w t ≤ C*R ∧
    h T ≤ C*h t ∧ (A ≤ R → h T ≤ h t)

def SpeedGap (cap ξ q c C : ℝ) : Prop :=
  (∀ t : ℝ, 1 ≤ t → X.slope 0 (1/8) cap t ≤ C * t^(-ξ)) ∧
  ∀ b : ℝ, |b| ≤ cap → c * |b|^q ≤ X.speed b - X.speed 0

/-- The physical speed gap and the derivative estimates on the band.
The derivative bound compares any two physical slopes in that band. -/
def PhysicalBounds (a γ C : ℝ) : Prop :=
  (∀ u : ℝ, X.physicalGap u = X.d * (X.speed (X.d*u) - X.speed 0)) ∧
  ∀ u : ℝ, |X.d*u| ≤ a →
    let D := C * (X.α : ℝ)^(1+γ/2)
    HasDerivAt X.physicalGap ((X.α : ℝ) * deriv X.speed (X.d*u)) u ∧
    |deriv X.physicalGap u| ≤ D * |u|^γ ∧
    0 ≤ X.physicalGap u ∧ X.physicalGap u ≤ D * |u|^(1+γ) ∧
    ∀ v : ℝ, |X.d*v| ≤ a →
      |deriv X.physicalGap u - deriv X.physicalGap v| ≤ D * |u-v|^γ

/-- One infinite sequence for each b. Both the constant and exponent
are chosen before b, and before the later choice of the box parameter. -/
def Secants (P c : ℝ) : Prop :=
  ∀ b ∈ Ioc (0 : ℝ) 1, ∃ u β : ℕ → ℝ, ∀ j : ℕ,
    let x := u (j+1)
    let y := β j
    let z := u j
    let K := X.physicalGap
    let left := (K y-K x)/(y-x)
    let right := (K z-K y)/(z-y)
    0 < x ∧ x < y ∧ y < z ∧ z ≤ b/2 ∧
    c * b^P * (2:ℝ)^(-P*j) ≤ min (y-x) (z-y) * (right-left)

end Diagram

end TetrominoDeposition.Ages
