/-
Le Chen. First statement. Equality of the truncated weights from two windows. Book,
Chapter 16 (L:tt-windows). Statement only.
-/
module

public import TetrominoDeposition.Exchange.WindowsDefs

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange

open Shells

/-- L:tt-windows. The entry constants are separate for the two classes and the
exit constant is common. A missing value is missing in both systems. -/
def WindowsSupply : Prop :=
  ∀ (s s' : System), s.Admissible → s'.Admissible →
    ∀ (L : ℝ) (V : WindowPair), 0 < L →
      0 < V.u → V.u ≤ s.cut.1 → V.u ≤ s'.cut.1 →
      0 < V.w → V.w ≤ s.rest → V.w ≤ s'.rest →
      V.Catches s L → V.Catches s' L →
      (∀ (t : ℝ) (i : ℤ) (e : Bool), -V.u ≤ t → t < V.w → (t,i) ∈ V.region →
        (Launch s.axis t (i,e) ↔ Launch s'.axis t (i,e))) →
      (∀ J : Bool, ∃ a : ℝ, ∀ i ∈ V.first,
        s'.arrival V.u J i = s.arrival V.u J i + (a : WithBot ℝ)) →
      (∃ h : ℝ, ∀ i ∈ V.second, s'.exit V.w i = s.exit V.w i + (h : WithBot ℝ)) →
      s'.capped L = s.capped L ∧ s'.meeting = s.meeting

end TetrominoDeposition.Exchange
