/-
Le Chen. A return with a gain, and a gain or a loss of prescribed size in a box. Book,
Chapter 16 (L:tt-return, P:tt-force).
-/
module

public import TetrominoDeposition.Shells.RepeatTarget
public import TetrominoDeposition.Shells.Interior.InteriorLine
public import TetrominoDeposition.Cell.ShortfallTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales)

/-- A path of duration t from the site y back to y with cost at most -r. -/
def Returns (v a t r : ℝ) (y : ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a t X p ∧ p.start = y ∧ p.finish = y ∧ p.cost v ≤ -r

/-- L:tt-return. The lower probability and the threshold on t are uniform in
the time a and the site y. -/
def ReturnGain (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ),
      ∃ E : Set AxisZ, Reads (Returns v a t (H*S.B t) y) E ∧ p ≤ μ.real E

/-- H11. The estimates assumed are the cost comparison P:tt-cost (H08), the
penalty of one bin E:tt-bin, the repeated certificates L:tt-repeat (H10) and the
moment inputs of L:tt-shortfall, all for the same clocks, velocity and scale. -/
def GainSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let R := P.prod P
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Interior.Costs R f S v → Diameter.Bins R f S (v 0) →
        Repeated R f S (v 0) → Cell.ShortfallInputs.{u} α S.B →
          ReturnGain (R.map f) S (v 0) ∧ Diameter.ConfinedGain (R.map f) S (v 0) ∧
            Interior.Force R f S (v 0)

end TetrominoDeposition.Shells
