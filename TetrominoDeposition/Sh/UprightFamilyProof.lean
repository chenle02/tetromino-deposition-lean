/-
Le Chen. T:sh-order, BAR3 normalized family. P:sh-bar-price and P:sh-bar-exchange.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyProofIntegrals
public import TetrominoDeposition.Sh.UprightFamilyProofLaws

@[expose] public section

namespace TetrominoDeposition.Sh

theorem uprightFamilyLaws.{u} : UprightFamily.{u} :=
  ⟨Upright.FamilyProof.allowed, Upright.FamilyProof.priceUnits, Upright.FamilyProof.laws⟩

end TetrominoDeposition.Sh
