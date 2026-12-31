/-
Le Chen. T:sh-order, I14. The join of L:sh-i14, from W1–W3 and J1–J3 to the determinant
which I15 takes. Book, Chapter 20; the clocks. Statements only.
-/
module

public import TetrominoDeposition.Sh.UprightMixedClosure
public import TetrominoDeposition.Sh.UprightCreationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

/-- One space of the clocks of two copies, with the swaps and fillings at
every horizon. No payment occurs, so the square and the bar share it. -/
def Upright.Matching.ClockSpace : Prop := ∃ M : Swap.Space, M.Law

open Upright (FlatMoments)
open Upright.FlatSubtraction (Determinant)
open Upright.MixedAssembly (scales exchangeData)

/-- The join of I14. The scale, ζ = ρ and the gap a are those of
uprightMixedBook. The bounds B4 and R1–R4 at these parameters are
theorems about exchangeData, so they are not premises. -/
def UprightDeterminant.{u} : Prop :=
  Upright.Matching.ClockSpace → UprightCrossings.{u} →
  UprightChanges.{u} → UprightReconstruct.{u} → UprightMatched.{u} →
  UprightFirst.{u} → UprightCreation.{u} → UprightExchange.{u} →
    ∀ (flat : FlatMoments.{u}) (inv : UprightInverse.{u}) (early : UprightEarly.{u})
      (sharp : UprightCutCount.{u}),
      let x := exchangeData flat inv early sharp
      Determinant.{u} (scales flat inv).S x.rho x.gap

end TetrominoDeposition.Sh
