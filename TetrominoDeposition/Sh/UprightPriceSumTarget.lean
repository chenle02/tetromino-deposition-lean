/-
Le Chen. T:sh-order, I8. The moments of the upright bar from the positions, and the sum
of the price integrals over successive sites, L:sh-i8. Book, Chapter 20, proof. Statement
only.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsTarget
public import TetrominoDeposition.Sh.UprightSpatialMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Upright.Spatial

open Graphical

universe u

/-- The sum of x_j(A) over 1 ≤ j ≤ m - 1 is at most C m. The list A in [-m,0] and its real offers
f are the same for all j, and the singleton j has offer zero. -/
def PriceSum : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ H : Time, 0 < H → ∀ m : ℕ, 1 ≤ m →
      ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
        ∑ j ∈ Finset.Icc (1 : ℤ) (m - 1), xj P N H A hA f j ≤ C * m

end TetrominoDeposition.Sh.Upright.Spatial

namespace TetrominoDeposition.Sh

/-- The conclusion of L:sh-i8. The flat moments are in the form that I10b takes. -/
def UprightSpatial.{u} : Prop :=
  Upright.Spatial.Positions.{u} ∧ Upright.FlatMoments.{u} ∧ Upright.Spatial.ProfileMoments.{u} ∧
    Upright.Spatial.PriceSum.{u}

/-- **I8b**, the flat and stationary moments, from I1 to I6, the positions and the fixed-price
formula of I7. -/
def UprightMomentsFromPositions.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → UprightContactMoments.{u} → UprightLower.{u} →
      Bar.BarExcessGain.{u} → Upright.Spatial.Positions.{u} →
        Upright.FlatMoments.{u} ∧ Upright.Spatial.ProfileMoments.{u}

/-- **I8c**, the sum of the prices, from the flat moments and the price integral of I12a. -/
def UprightPriceSum.{u} : Prop :=
  Upright.FlatMoments.{u} → Upright.IntegratedPrice.{u} → Upright.Spatial.PriceSum.{u}

end TetrominoDeposition.Sh
