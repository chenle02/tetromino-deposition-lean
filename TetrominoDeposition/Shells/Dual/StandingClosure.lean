/-
Le Chen. Proof of H05b, `DualStanding`. One realization of the clocks gives
v as a velocity, which is even and convex.
-/
module

public import TetrominoDeposition.Shells.Dual.StandingTarget
import TetrominoDeposition.Cell.EvenVelocity
import TetrominoDeposition.Cell.Bits

public section

namespace TetrominoDeposition.Shells.Dual

theorem dualStanding.{u} : DualStanding.{u} := by
  intro α v hv S hS
  obtain ⟨Ω, _, P, _, N, B, h⟩ := Cell.bits_exist.{u} α
  have e := hv Ω P N B h
  subst e
  exact ⟨hS, Cell.cell_even h, Cell.cell_convex h⟩

end TetrominoDeposition.Shells.Dual
