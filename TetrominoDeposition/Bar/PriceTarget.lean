/-
Le Chen. Three statements on the price of a cut for the upright bar (stay 4, move 3).
Statements only; nothing is proved here. The one-cell versions are `shift_second`,
`shift_fourth` and `priceInt_le_ind` in Exchange/PriceTable/CappedLe.lean. Those do not hold for the
bar's rewards; the changes are the `+ move` below. Book, Chapter
20. The book does not print these three: they are steps of the Lean proof that the price
integral of P:sh-bar-price is finite.
-/
module

public import TetrominoDeposition.Bar.PriceDefs

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Graphical Cell Exchange.PriceSample

/-- Launch at `z`, whose offer `a + move` loses at `z + 1`: the score `w` there survives
the launch and the shift. One-cell version: `a < w`. -/
def ShiftSecond : Prop :=
  ∀ (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ) (a w : ℝ),
    F z = a → F (z+1) = w → a + move < w → lab (z+1) = some false →
      (w : WithBot ℝ) ≤ shiftArr (launchArr stay move z F) (launchLab move z F lab) (z+1)

/-- Launch at `z + 1`, whose offer `w + move` loses at `z`: the score `a` there survives
the launch and is shifted to `z - 1`. One-cell version: `w < a`. -/
def ShiftFourth : Prop :=
  ∀ (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ) (a w : ℝ),
    F z = a → F (z+1) = w → w + move < a → lab z = some true →
      (a : WithBot ℝ) ≤
        shiftArr (launchArr stay move (z+1) F) (launchLab move (z+1) F lab) (z-1)

/-- On the prices of the cut the integrand is at most `4 T` and vanishes outside `[-T, T]`,
where `T` is `priceSpan move`: the size of the scores at the cut plus `move`. -/
def PriceIntLeInd : Prop :=
  ∀ (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Exchange.Cut) (bp : ℝ),
    good n → bp ∈ priceSet move n (barMarks b) r hor l o →
      priceInt stay move n (barMarks b) r hor l o bp ≤
        (Icc (-priceSpan move n (barMarks b) r hor l o)
          (priceSpan move n (barMarks b) r hor l o)).indicator
          (fun _ => 4 * priceSpan move n (barMarks b) r hor l o) bp

end TetrominoDeposition.Bar
