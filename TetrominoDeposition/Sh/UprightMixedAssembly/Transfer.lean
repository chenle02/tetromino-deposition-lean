/-
Le Chen. T:sh-order, P:sh-bar-order, E:sh-bar-order-I15, Chapter 20. Match the I12 and I14
inputs of I15a with the law and the physical scale for I15b.
-/
module

public import TetrominoDeposition.Sh.UprightMixedAssembly.Cuts
public import TetrominoDeposition.Sh.UprightFlatMixedProof
public import TetrominoDeposition.Sh.UprightMixedProof
public import TetrominoDeposition.Bar.BarIdentities

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Shells.Variables (Scales)
open Upright (FlatMoments)
open Upright.Cuts (eta MassBound)
open Upright.FlatSubtraction (Determinant)
open Upright.MixedAssembly (cuts zeroWitness)

universe u

/-- Entry for an I14 producer which has already used B4. Preserve
that exact mass estimate and the parameters of the full determinant. -/
theorem uprightMixedAt (z : Upright.Tilts.NearZero.{u}) (flat : FlatMoments.{u})
    (S : Scales) (g : ℝ → ℝ) (ph : S.Physical g) (grad : Upright.Inverse.Gradient.{u} S.B)
    (P₅ : ℝ) (mass : MassBound.{u} S 4 (1/4) P₅)
    (ζ a : ℝ) (hz : ζ ∈ Set.Ioo (0:ℝ) (1/2)) (ha : 0 < a)
    (had : a ≤ eta S / 4) (hl : a ≤ eta S * ζ / 8)
    (det : Determinant.{u} S ζ a) : UprightMixed.{u} := by
  have units := (uprightFamilyLaws.{u}).priceUnits
  have integrals := uprightIntegrals.{u}
  have estimate := uprightFlatMixed flat (integrals.price Bar.barPriceAt units)
    (integrals.mass Bar.barPriceAt units) integrals.meeting S g ph P₅ mass ζ a hz ha had hl det
  exact uprightMixedTransfer.mixed flat S g ph ζ a hz ha estimate (zeroWitness z grad)

/-- I15 on a supplied scale. The four scale estimates are the four
projections of I9 transported by I10b. B4 is derived from I12b. -/
theorem uprightMixed (z : Upright.Tilts.NearZero.{u}) (flat : FlatMoments.{u})
    (early : UprightEarly.{u}) (sharp : UprightCutCount.{u})
    (S : Scales) (g : ℝ → ℝ) (speed : Upright.Speed.{u} g) (ph : S.Physical g)
    (tails : Upright.FixedTails.{u} (g 0) S.B) (steer : Upright.Steering.{u} (g 0) S.B)
    (grad : Upright.Inverse.Gradient.{u} S.B) (prelim : Upright.Preliminary.{u} S.B)
    (ζ a : ℝ) (hz : ζ ∈ Set.Ioo (0:ℝ) (1/2)) (ha : 0 < a)
    (had : a ≤ eta S / 4) (hl : a ≤ eta S * ζ / 8)
    (det : Determinant.{u} S ζ a) : UprightMixed.{u} := by
  let x := cuts flat early sharp speed ph tails steer prelim
  exact uprightMixedAt z flat S g ph grad x.P₅ x.mass ζ a hz ha had hl det

end TetrominoDeposition.Sh
