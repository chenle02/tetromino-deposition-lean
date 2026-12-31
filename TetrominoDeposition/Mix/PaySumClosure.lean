/-
Le Chen. `PaySum` without hypotheses: the gain at each price for all fractions. Book, Chapter
14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.PayClosure
public import TetrominoDeposition.Mix.HalfClosure
public import TetrominoDeposition.Mix.WindowClosure

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- **pay_sum**: the gain in one window gives the gain at each price. -/
theorem pay_sum (h : WindowPay.{v}) : PaySum.{v} := pay_sum_of share_half h

/-- The statement `PaySum` of `Mix/PaySumTarget`. -/
theorem paySum : PaySum.{v} := pay_sum windowPay

end TetrominoDeposition.Mix
