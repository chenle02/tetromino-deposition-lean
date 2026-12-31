/-
Le Chen. T:sh-order, I16a. The stationary profile of the upright bar, its Gaussian walk
and the oscillation of the three fields. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.TwoSlabsTarget
public import TetrominoDeposition.Sh.UprightMixedTarget
public import TetrominoDeposition.Sh.UprightSpatialMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Endgame

universe u

/-- P, a pinned law of I3 at tilt zero. -/
def UprightProfile (σ : Gaussian.Law) : Prop :=
  Upright.Equilibrium.Attains.{u} 0 σ ∧ Upright.Tilts.CommonPast.{u} 0 σ

/-- The flat scores F_t oscillate by at most order √n within n sites of any center, in every norm.
The constant comes before the clock space, the age, the radius and the center. -/
def UprightFlatOscillation : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        Moment P (fun ω => Gaussian.oscillation n y fun i => Upright.field N t 0 i ω) q C √(n : ℝ)

/-- **I16a**. From the moments of I8 and the mixed moment I15. The variance D is that of one step
of the walk, and V(l)/l - D is at most of order l^(-δ) with the exponent of the mixed moment. -/
def UprightWalk : Prop :=
  (Upright.FlatMoments.{u} → UprightFlatOscillation.{u}) ∧
  (Upright.Spatial.ProfileMoments.{u} → UprightMixed.{u} →
    ∀ σ : Gaussian.Law, UprightProfile.{u} σ →
      IsProbabilityMeasure σ ∧ Gaussian.ProfileInput σ ∧ Oscillation σ ∧
      SlabInvariant.{u} (3/4) σ ∧
      ∃ (δ : ℝ) (D : ℝ≥0), 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed σ δ ∧ Gaussian.StepVariance σ δ D ∧
        ∃ ν : Gaussian.Law, IsProbabilityMeasure ν ∧ Gaussian.Walk ν D ∧ Oscillation ν)

end TetrominoDeposition.Sh
