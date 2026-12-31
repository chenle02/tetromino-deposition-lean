/-
Le Chen. `WindowPay` without hypotheses: the six shared lemmas and `window_pay`. Book, Chapter
14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.WindowLaw
public import TetrominoDeposition.Mix.CrossSwap
public import TetrominoDeposition.Mix.MixSwap
public import TetrominoDeposition.Mix.BoxAtom

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- **One window**: the statement `WindowPay` of `Mix/PaySumTarget`. -/
theorem windowPay : WindowPay.{v} :=
  window_pay start_cut first_unique mix_swap cross_swap core_swap box_atom

end TetrominoDeposition.Mix
