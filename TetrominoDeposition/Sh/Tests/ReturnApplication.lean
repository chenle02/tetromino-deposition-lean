/-
Le Chen. Apply Q6f and Q6g in the assembly with the rate upper bound Q6e and Q0, Q1,
Q3, Q5 as arguments.
-/
module

public import TetrominoDeposition.Sh.Tests.ReturnProof
public import TetrominoDeposition.Sh.Tests.ConnectionProof
public import TetrominoDeposition.Sh.Tests.TestsProof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open AnchorTest

universe u

theorem anchorTestsFromE (e : UpperFromSegment.{u}) (h₀ : AnchorLayer.{u})
    (h₁ : AnchorGrowth.{u}) (h₃ : AnchorStrict.{u}) (h₅ : AnchorSecants.{u}) : AnchorTests.{u} :=
  anchorTestsFromEFG e returnFromRate connectionsFromSegment h₀ h₁ h₃ h₅

end TetrominoDeposition.Sh
