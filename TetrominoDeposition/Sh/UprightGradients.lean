/-
Le Chen. I12c. Both faces, all positive cuts and the normalized family. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Probability
public import TetrominoDeposition.Sh.Gradients.Family

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Sh

open Upright.Cuts

universe u

theorem uprightGradients : UprightGradients.{u} where
  simultaneous U s pc ps _ _ hs ho hz := Gradient.gradients U s pc ps hs ho hz
  family := Gradient.family

end TetrominoDeposition.Sh
