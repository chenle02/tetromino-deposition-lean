/-
Le Chen. L:mix-exchange for all fractions, `UniformRadiiSupply`, from
the final step and its two parts. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Realize.Assembly
public import TetrominoDeposition.Mix.Realize.ListProof
public import TetrominoDeposition.Mix.Realize.ChoiceProof

@[expose] public section

namespace TetrominoDeposition.Mix

/-- L:mix-exchange for all fractions, with constants chosen before the fraction. -/
theorem radiiSupply : UniformRadiiSupply :=
  Realize.radii_of_parts Realize.ageListSupply Realize.ageChoiceSupply

end TetrominoDeposition.Mix
