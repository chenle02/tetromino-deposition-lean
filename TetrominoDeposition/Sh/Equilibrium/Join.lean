/-
Le Chen. T:sh-order. The join of the parts: E2 of P:sh-equilibrium from E1. Book,
Chapter 20, proof. The parts are A and B (contraction and moments), C (the laws) and D1, D2,
D3 (the affine rays).
-/
module

public import TetrominoDeposition.Sh.AnchorRayPaths
public import TetrominoDeposition.Sh.AnchorRayTails
public import TetrominoDeposition.Sh.Equilibrium.Closure
public import TetrominoDeposition.Sh.Equilibrium.Parts
public import TetrominoDeposition.Sh.RayExclude.Closure

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The interface of part D, from E1. -/
theorem anchorRayInterface (growth : AnchorGrowth.{u}) : AnchorRayInterface.{u} :=
  fun Ω _ P _ N h l r b ν η w =>
    have t := anchorRayTails growth Ω P N h l r b ν η w
    ⟨t, anchorRayPaths growth Ω P N h l r b ν η w t⟩

/-- Every nontrivial affine interval of the speed lies in an affine ray. -/
theorem anchorSpeedRays (growth : AnchorGrowth.{u}) : AnchorSpeedRays.{u} :=
  anchorRayExclusion growth (anchorRayInterface growth)

/-- **E2 of P:sh-equilibrium, from E1.** -/
theorem anchorEquilibrium (growth : AnchorGrowth.{u}) : AnchorEquilibrium.{u} :=
  ⟨anchorAttained_of_rays (anchorSpeedRays growth), anchorContraction, anchorBondMoment⟩

end TetrominoDeposition.Sh
