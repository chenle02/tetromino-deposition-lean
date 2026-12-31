/-
Le Chen. T:rc-powers, T:rc-powers. Statement only. Book, Chapters 1 and 17.
-/
module

public import TetrominoDeposition.Ring.Crossover.Target

@[expose] public section

namespace TetrominoDeposition.Ring

/-- T:rc-powers. For each fixed 0 < α ≤ 1 the two speed gaps have order 1/L and the matching time
has order L^(3/2). The stationary expected squared width has order L. From the flat start both
clocks obey the two rows of `Crossover.table`, including both bounds at equality. The column
and mean share each limiting variance rate, per launch or per unit of Poisson time. The book
label names the original proposition at the same universe. -/
def RcPowers.{u} : Prop := Crossover.{u}

end TetrominoDeposition.Ring
