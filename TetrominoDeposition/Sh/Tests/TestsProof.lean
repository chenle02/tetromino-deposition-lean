/-
Le Chen. Apply the assembly to Q6a–d and the confirmed S0 and U2 path theorems. Q6e–g
remain arguments.
-/
module

public import TetrominoDeposition.Sh.Tests.Assembly
public import TetrominoDeposition.Sh.Tests.RateBase
public import TetrominoDeposition.Sh.Tests.AgeComparison
public import TetrominoDeposition.Sh.Tests.SegmentProof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open AnchorTest

universe u

/-- The first two clauses on the common input package. -/
theorem AnchorTest.spatialSegment (h : TestInputs.{u}) :
    AnchorSpatial.{u} ∧ AnchorSegment.{u} := by
  have sp := spatialFromTwoAge h (twoAge h)
  exact ⟨sp,segmentFromSpatial h sp⟩

/-- with the three remaining Q6 implications and four earlier units. -/
theorem anchorTestsFromEFG (e : UpperFromSegment.{u}) (f : ReturnFromRate.{u})
    (g : ConnectionsFromSegment.{u}) (h₀ : AnchorLayer.{u}) (h₁ : AnchorGrowth.{u})
    (h₃ : AnchorStrict.{u}) (h₅ : AnchorSecants.{u}) : AnchorTests.{u} :=
  fromParts twoAge spatialFromTwoAge segmentFromSpatial rateBase e f g
    h₀ h₁ h₃ h₅ anchorPaths pathLayer

end TetrominoDeposition.Sh
