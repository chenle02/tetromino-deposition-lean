/-
Le Chen. T:sh-order, I9. The inverse scale of the upright bar, L:sh-i9: the scale, the
two tails, the signed paths, the gradient bound and the comparison of scales. Book, Chapter
20, proof. Statement only.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Sh.UprightSpatialMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Speed

universe u

/-- The gain of g is positive away from zero, and t κ(1/B) = B has a solution with the elementary
properties of B(t). -/
def Solvable (g : ℝ → ℝ) : Prop :=
  Cell.StrictSpeedGain g ∧ ∃ B : ℝ → ℝ, Cell.PhysicalScaleProps g B

/-- E|∇P_t(0) - ∇F_t(0)| ≤ C/B(t) for each pinned law of I3 at tilt zero. The profile is
independent of the clocks, and both fields evolve on the same clocks without repinning. -/
def Gradient (B : ℝ → ℝ) : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ 1 ≤ t₀ ∧
    ∀ ν : Measure (Profile ℝ), Equilibrium.Attains.{u} 0 ν → Tilts.CommonPast.{u} 0 ν →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
          let D := fun z : Profile ℝ × Ω =>
            |grad (run (3/4) (N z.2) full 0 z.1 t) 0 - Equilibrium.bond N t 0 0 z.2|
          Integrable D (ν.prod P) ∧ ∫ z, D z ∂ν.prod P ≤ C / B t

/-- √Var F_t(0) = √Var H_t^0(0) / 4 for the integer height of column zero, at every age. -/
def HeightVariance : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time,
      MemLp (height N t) 2 P ∧ √(variance (field N t 0 0) P) = √(variance (height N t) P) / 4

end TetrominoDeposition.Sh.Upright.Inverse

namespace TetrominoDeposition.Sh

/-- The conclusion of L:sh-i9, for the speed g of the bar. The bounds hold for every solution B of
the equation, so a consumer may use its own. -/
def UprightInverse.{u} : Prop :=
  ∃ g : ℝ → ℝ, Upright.Speed.{u} g ∧ Upright.Inverse.Solvable g ∧
    Upright.Inverse.HeightVariance.{u} ∧
    ∀ B : ℝ → ℝ, Cell.PhysicalScaleProps g B →
      Upright.FixedTails.{u} (g 0) B ∧ Upright.Steering.{u} (g 0) B ∧
        Upright.Inverse.Gradient.{u} B ∧ Upright.Preliminary.{u} B

/-- **I9a**, the scale and the two tails, from I1 to I6 and the moments of I8. -/
def UprightTails.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → UprightContactMoments.{u} → UprightLower.{u} →
      Upright.FlatMoments.{u} → Upright.Spatial.ProfileMoments.{u} →
        ∀ g : ℝ → ℝ, Upright.Speed.{u} g → Upright.Inverse.Solvable g ∧
          ∀ B : ℝ → ℝ, Cell.PhysicalScaleProps g B → Upright.FixedTails.{u} (g 0) B

/-- **I9b**, the two signed choices on the clocks of the slab, from I1 to I4, the flat moments and
the tails. -/
def UprightSignedPaths.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → Upright.FlatMoments.{u} →
      ∀ g B : ℝ → ℝ, Upright.Speed.{u} g → Cell.PhysicalScaleProps g B →
        Upright.FixedTails.{u} (g 0) B → Upright.Steering.{u} (g 0) B

/-- **I9c**, the gradient bound and the comparison with the deviations, from I1 to I3, the moments
of I8, the tails and the signed paths. -/
def UprightComparison.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    Upright.FlatMoments.{u} → Upright.Spatial.ProfileMoments.{u} →
      Upright.Inverse.HeightVariance.{u} ∧
      ∀ g B : ℝ → ℝ, Upright.Speed.{u} g → Cell.PhysicalScaleProps g B →
        Upright.FixedTails.{u} (g 0) B → Upright.Steering.{u} (g 0) B →
          Upright.Inverse.Gradient.{u} B ∧ Upright.Preliminary.{u} B

end TetrominoDeposition.Sh
