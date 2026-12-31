/- Le Chen. T:sh-order. Square matching and exchange, W1–W3 and J1–J3. -/
module

public import TetrominoDeposition.Sh.AnchorCount
public import TetrominoDeposition.Sh.AnchorShellsProof
public import TetrominoDeposition.Sh.PositiveCuts.Closure
public import TetrominoDeposition.Sh.Refill.Closure
public import TetrominoDeposition.Sh.Swap.First
public import TetrominoDeposition.Sh.Swap.MassProofClosure
public import TetrominoDeposition.Sh.TwoCopy.FromCostsTarget
public import TetrominoDeposition.Sh.VacancyLaws.Closure
public import TetrominoDeposition.Sh.VacancyWindowsClosure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- J1 and J3 give the exact implication with B4 and X1b explicit. -/
theorem exchangeFromMatching (mass : AnchorCutMass.{u}) (laws : AnchorVacancyLaws.{u}) :
    ExchangeFromMatching.{u} :=
  fun supplies => ⟨Swap.firstStops, Swap.fromSupplier mass laws supplies⟩

/-- W-C uses the clock space and the one-radius assertion after the inputs. -/
theorem squareMatchFromParts (clock : SquareMatch.ClockSpace)
    (radius : SquareMatch.OneRadius.{u}) (assemble : SquareMatch.Assembly.{u}) :
    SquareMatch.FromInputs.{u} :=
  fun inputs => assemble inputs clock radius

/-- The ordinary and two-copy shells use the same slab bounds. Both
the positive cuts and the refill use the given mass and vacancy laws. -/
theorem squareMatchInputs (laws : AnchorVacancyLaws.{u})
    (mass : AnchorCutMass.{u}) (costs : AnchorSlabCosts.{u})
    (addition : Cuts.Parts.Supply.LocalAddition.{u}) (interior : AnchorInterior.{u})
    (crossings : AnchorCrossings.{u}) (rates : SquareMatch.DiameterRates.{u})
    (copies : TwoCopy.FromCosts.{u}) : SquareMatch.Inputs.{u} := by
  have shells := anchorShells costs
  exact {
    laws := laws
    locality := anchorVacancyWindows
    mass := mass
    positive := anchorPositiveCuts mass laws shells
    refill := anchorRefill laws mass shells (anchorCount addition) interior
    crossings := crossings
    diameter := rates
    shells := copies costs
  }

/-- W1–W3 supply J3 on exactly the B4 and X1b inputs used by matching. -/
theorem anchorExchange_of_matching (inputs : SquareMatch.Inputs.{u})
    (matching : SquareMatch.FromInputs.{u}) : AnchorExchange.{u} :=
  exchangeFromMatching inputs.mass inputs.laws (matching inputs)

end TetrominoDeposition.Sh
