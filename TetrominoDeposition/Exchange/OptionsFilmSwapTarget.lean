/-
Le Chen. X08, for unit M2. The exchange of clocks in a box, lifted to films. Book, Chapter 16.
A lemma of the proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsFill
public import TetrominoDeposition.Exchange.FilmShift

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Cell.Chord (Film frames flags)

/-- The two axes read from four films. -/
def axes (w : (Film × Film) × (Film × Film)) : AxisZ × AxisZ :=
  Prod.map (Prod.map half half) (Prod.map half half) w

/-- `swapBox` keeps regular axes regular only for almost every pair, so `lift_axis` does
not apply as it stands. Null sets of films pull back along the lift. -/
def FilmSwapSupply : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags → ∀ (lo hi : ℝ) (F : Set ℤ),
      let M := (ρ.prod ρ).prod (ρ.prod ρ)
      ∃ Φ : (Film × Film) × (Film × Film) → (Film × Film) × (Film × Film),
        MeasurePreserving Φ M M ∧ ∀ᵐ w ∂M, axes (Φ w) = swapBox lo hi F (axes w)

end TetrominoDeposition.Exchange
