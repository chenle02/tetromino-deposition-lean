/-
Le Chen. T:sh-order. From the variance of `flow raise` at site zero to the `VarianceOrder`
of TwoPieces/ShOrderTarget.lean, for the square and the upright bar. Book, Chapter 20 for the
square. Statement only.
-/
module

public import TetrominoDeposition.TwoPieces.ShOrderTarget
public import TetrominoDeposition.Sh.ColumnOrderTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.TwoPieces

open Graphical

universe u

/-- The flat column at zero of the piece g has variance of order t^(2/3) at every real age from
some age on. The constants come before the clock space. -/
def FlowOrder (g : Mark) : Prop :=
  ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ t →
        Sh.OrderAt P (fun ω => ((flow raise (N ω) (fun _ => g) 0 0 t 0 : ℕ) : ℝ)) c C t

/-- P:sh-order for the square (W10) gives the square's half of `ShOrder`. -/
def SquareBridge : Prop :=
  Sh.SquareOrder.{u} → VarianceOrder.{u} squareRule squareMark

/-- The same for the bar, from the order of its flat column. -/
def BarBridge : Prop :=
  FlowOrder.{u} barMark → VarianceOrder.{u} barRule barMark

/-- **The bridge of U9.** -/
def ShBridge : Prop := SquareBridge.{u} ∧ BarBridge.{u}

end TetrominoDeposition.TwoPieces
