/-
Le Chen. T:sh-order, I10f. Repeated weighted barriers for all four endpoint choices.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatProofLarge

@[expose] public section

namespace TetrominoDeposition.Sh

/-- P:sh-bar-count IV.1, L:tt-repeat in book units. The restriction
to a smaller cone uses the deterministic dual on the same scales. -/
theorem uprightRepeat.{u} : UprightRepeat.{u} :=
  fun paths S g h hv _ hc => Upright.Repetition.repeated paths S g h hv hc

end TetrominoDeposition.Sh
