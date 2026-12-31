/-
Le Chen. A2 and the two inputs to A3. Book, Chapter 20. The bin and moment conventions
follow Shells.Free.Estimate.
-/
module

public import TetrominoDeposition.Sh.CutMass.InputsTarget
public import TetrominoDeposition.Sh.AnchorCrossings.PartsTarget
public import TetrominoDeposition.Shells.Free.Estimate

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

universe u

/-- Maximum after exponentiating the centred square score. The inserted
zero covers the empty family. Both endpoint layers vary in the closed slab. -/
def Moment (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (X : AxisZ) (w : ℝ) : Prop :=
  IsGreatest (insert 0 ((fun p : History => Real.exp (rate * (gain v p / S.B s))) ''
    {p | Free.Between S a s z i j X p})) w

/-- P:sh-count (A2). A single rate, spatial decay and bound for every
large duration, time translate, bin origin and ordered pair of bins.
The clock law and speed are those of the IV.1(1) input to A3. -/
def FreeTimes : Prop := Crossing.Parts.ForLaw.{u} fun g S μ =>
  ∃ rate c C : ℝ, 0 < rate ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
    ∀ a : ℝ, ∀ z i j : ℤ, ∃ Z : AxisZ → ℝ,
      Measurable Z ∧ (Diameter.Region.mk a (a+s) univ).Local Z ∧
      (∀ X, 0 ≤ Z X) ∧
      (∀ X, RegularAxis X → FiniteSearch X → Moment S (g 0) rate a s z i j X (Z X)) ∧
      Integrable Z μ ∧ (∫ X, Z X ∂μ) ≤ C * Real.exp (-c * |(i:ℝ)-j|)

/-- L:sh-a3. The gain and free-time estimates are the only premises.
The addition, its density and the shared-decision estimate remain in the conclusion. -/
def FromInputs : Prop :=
  Crossing.Parts.ConfinedReturn.{u} → FreeTimes.{u} → LocalAddition.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
