/-
Le Chen. T:sh-order, I15b. The mixed moment of the upright bar, P:sh-bar-order,
E:sh-bar-order-I15. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.UprightSmallTiltsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical (Counts Clocks Profile Time)
open Shells.Variables (Scales)
open Upright (FlatMoments)
open Upright.Equilibrium (Attains bond)
open Upright.Tilts (CommonPast)
open Upright.FlatSubtraction (Estimate)

universe u

/-- The third bound of L:sh-i9, at bond zero only. The initial profile
has law ν independently of the clocks. The two runs share those clocks.
CommonPast at q = 1 supplies integrability of the difference. -/
def Upright.BondComparison (B : ℝ → ℝ) (ν : Gaussian.Law) : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
      let D := fun z : Profile ℝ × Ω =>
        bond N t 0 0 z.2 - Speed.grad (run (3/4) (N z.2) full 0 z.1 t) 0
      (∫ z, |D z| ∂ν.prod P) ≤ C / B t

/-- E:sh-bar-order-I15 for the supplied I2–I3 law. I16 uses the
very same law for ProfileInput and the Gaussian step variance. -/
def UprightMixed : Prop :=
  ∀ ν : Gaussian.Law, Attains.{u} 0 ν → CommonPast.{u} 0 ν →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed ν δ

/-- The first field gives the book exponent on a law with the I9 bound.
The second accepts the existential I15a output and just one I9 witness.
It must give the mixed estimate for every pinned I2–I3 law at zero. -/
structure UprightMixedTransfer : Prop where
  rate : FlatMoments.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    ∀ ζ a σx : ℝ, ζ ∈ Ioo (0 : ℝ) (1/2) → 0 < a → 0 < σx →
    Estimate.{u} S g ζ a σx →
    ∀ ν : Gaussian.Law, Attains.{u} 0 ν → CommonPast.{u} 0 ν →
      Upright.BondComparison.{u} S.B ν →
      let δ := min σx (min (a / 2) (min (1 / 2) (S.a * ζ / 3)))
      0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed ν δ
  mixed : FlatMoments.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    ∀ ζ a : ℝ, ζ ∈ Ioo (0 : ℝ) (1/2) → 0 < a →
    (∃ σx : ℝ, 0 < σx ∧ Estimate.{u} S g ζ a σx) →
    (∃ ν₀ : Gaussian.Law, Attains.{u} 0 ν₀ ∧ CommonPast.{u} 0 ν₀ ∧
      Upright.BondComparison.{u} S.B ν₀) → UprightMixed.{u}

end TetrominoDeposition.Sh
