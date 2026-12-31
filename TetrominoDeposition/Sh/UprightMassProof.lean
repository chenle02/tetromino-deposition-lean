/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofLate
public import TetrominoDeposition.Sh.UprightMassProofFamily

@[expose] public section

namespace TetrominoDeposition.Sh

open Upright.Cuts

/-- The mass estimates and the normalized family interface use book
units, including the arbitrary cap in the truncation estimate. -/
theorem uprightMass.{u} : UprightMass.{u} := by
  refine ⟨?_, Mass.family⟩
  intro paths U meet strict cap S g phys common rd tails sharp ear C₀ c₀ C₅ P₅ hC hc _ hP grad
  exact ⟨Mass.total U cap rd tails sharp hC hc hP grad,
    Mass.early U cap rd tails ear hC hc grad,
    Mass.truncate U cap tails hC hc hP grad,
    Mass.late paths U meet strict cap phys common rd tails sharp hC hc hP grad⟩

end TetrominoDeposition.Sh
