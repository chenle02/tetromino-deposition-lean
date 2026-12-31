/- Le Chen. I2, L:sh-i2. Assembly following Sh/Equilibrium/Join. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Tails
public import TetrominoDeposition.Sh.UprightEquilibrium.Paths
public import TetrominoDeposition.Sh.UprightEquilibrium.RayExclude.Closure

@[expose] public section

namespace TetrominoDeposition.Sh

universe u
open Upright.Equilibrium

theorem uprightEquilibrium : UprightEquilibrium.{u} := by
  intro h
  have d := data h
  apply stationary d.2.1
  apply barRayExclusion d
  intro Ω _ P _ N hc l r b ν η w
  have t := barRayTails d Ω P N hc l r b ν η w
  exact ⟨t, barRayPaths d Ω P N hc l r b ν η w t⟩

end TetrominoDeposition.Sh
