/-
Le Chen. T:sh-order, I10i V.2. A missed interval tested at panel fronts. Book, Chapter
20. Adapts Shells.Selected.Miss.
-/
module

public import TetrominoDeposition.Sh.UprightMeetingsTarget
public import TetrominoDeposition.Shells.Selected.Miss

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (slab)
open Shells.Selected (front)

universe u

def Miss {m : ℕ} (v T a r : ℝ) (n : ℕ) (w d : ℝ) (site : Fin m → ℤ) (offer : Fin m → ℝ)
    (right : Bool) (X : AxisZ) : Prop :=
  ∃ q p : History, Chosen T site offer right X q ∧ slab a (n*r) X p ∧ p.Apart q none ∧
    cost v p ≤ d ∧ ∀ i : Fin n, |(p.site (front a r i) : ℝ) - q.site (front a r i)| ≤ w

def MissBound (S : Scales) (v : ℝ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ r : ℝ in atTop,
    ∀ n : ℕ, 0 < n → ∀ T a : ℝ, 0 < T → 0 ≤ a → a+n*r ≤ T →
    ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (offer : Fin m → ℝ) (right : Bool),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      (P.prod P).real {ω | Miss v T a r n (d*S.W r) (c*n*S.B r) site offer right
        (Prod.map f f ω)} ≤ Real.exp (-c*n)

end TetrominoDeposition.Sh.Upright.Trace.Meet
